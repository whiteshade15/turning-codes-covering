/-
Combinatorial core of three steps of PROOF.md. Lean 4.20.0, no Mathlib, no sorry, no extra axiom.
`o a b c = true` stands for "(a,b,c) turns right". Only the listed properties of orientation, and the hypotheses
written in each theorem, are assumed.
NOT checked here: that points of the plane satisfy them, the counting, Ramsey and Erdos theorems, the final assembly.
-/
namespace TurningCodes
variable {α : Type}

/-- orientation on pairwise distinct points: swapping the first two or the last two arguments changes the sign -/
structure Orient (α : Type) where
  o : α → α → α → Bool
  swap12 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → o b a c = !(o a b c)
  swap23 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → o a c b = !(o a b c)
  /-- transitivity around t inside an open half-plane bounded by the line ts -/
  trans : ∀ t s p q r, t ≠ s → o s t p = false → o s t q = false → o s t r = false →
    o p t q = true → o q t r = true → p ≠ r → p ≠ t → r ≠ t → o p t r = true

/-- (4.2) -/
theorem no_uncovered (O : Orient α) (r1 b0 r2 q : α)
    (hr2 : ∀ z, z ≠ b0 → z ≠ r1 → z ≠ r2 → O.o r1 b0 z = true → O.o b0 r2 z = false)
    (hq : ∀ z, z ≠ b0 → z ≠ r2 → z ≠ q → O.o b0 r2 z = false → O.o r2 q z = true)
    (hne : r2 ≠ q) (z : α) (h1 : z ≠ b0) (h2 : z ≠ r1) (h3 : z ≠ r2) (h4 : z ≠ q)
    (hr : O.o r1 b0 z = true) : O.o q r2 z = false := by
  have h := hq z h1 h3 h4 (hr2 z h1 h2 h3 hr)
  have e := O.swap12 r2 q z hne (Ne.symm h4) (Ne.symm h3)
  rw [e, h]; rfl

/-- (M1): if a1,a2,a3 turn around b, then for every x one of them is right of x -> b -/
theorem some_vertex_right (O : Orient α) (b a1 a2 a3 x : α)
    (h12 : O.o a1 b a2 = true) (h23 : O.o a2 b a3 = true) (h31 : O.o a3 b a1 = true)
    (hb1 : a1 ≠ b) (hb3 : a3 ≠ b) (h13 : a1 ≠ a3) (hx : b ≠ x) :
    O.o x b a1 = true ∨ O.o x b a2 = true ∨ O.o x b a3 = true := by
  cases e1 : O.o x b a1 with
  | true => exact Or.inl rfl
  | false =>
    cases e2 : O.o x b a2 with
    | true => exact Or.inr (Or.inl rfl)
    | false =>
      cases e3 : O.o x b a3 with
      | true => exact Or.inr (Or.inr rfl)
      | false =>
        exfalso
        have h := O.trans b x a1 a2 a3 hx e1 e2 e3 h12 h23 h13 hb1 hb3
        -- o a1 b a3 = true and o a3 b a1 = true contradict antisymmetry
        have s1 := O.swap12 a1 b a3 hb1 (Ne.symm hb3) h13
        have s2 := O.swap23 b a1 a3 (Ne.symm hb1) h13 (Ne.symm hb3)
        have s3 := O.swap12 b a3 a1 (Ne.symm hb3) (Ne.symm h13) (Ne.symm hb1)
        rw [h] at s1; rw [s1] at s2; rw [s2] at s3; rw [s3] at h31
        exact absurd h31 (by decide)

/-- (2.4), core: `ab i z` = "z is above in state i"; states 0..T-1, path p 0, ..., p T.
`keep`: with empty swept and back wedges, a point other than the three involved keeps its status;
`pass`: the old tail p i is above in state i+1 ; `hit`: the new point p (i+2) was below in state i. -/
theorem window (ab : Nat → α → Prop) (p : Nat → α) (T : Nat)
    (keep : ∀ i, i + 1 < T → ∀ z, z ≠ p i → z ≠ p (i+1) → z ≠ p (i+2) → (ab i z ↔ ab (i+1) z))
    (pass : ∀ i, i + 1 < T → ab (i+1) (p i))
    (hit : ∀ i, i + 1 < T → ¬ ab i (p (i+2)))
    (line : ∀ i, i < T → ¬ ab i (p i) ∧ ¬ ab i (p (i+1)))
    (cons : ∀ i, i < T → p i ≠ p (i+1)) (skip : ∀ i, i + 1 < T → p i ≠ p (i+2)) :
    (∀ i j, i < j → j ≤ T → p i ≠ p j) ∧
    (∀ z, ab 0 z → ∀ j, j ≤ T → 0 < T → z ≠ p j) ∧
    (∀ z, (∀ j, j ≤ T → z ≠ p j) → ∀ i, i < T → (ab 0 z ↔ ab i z)) := by
  -- above stays above
  have up : ∀ i, i + 1 < T → ∀ z, ab i z → ab (i+1) z := by
    intro i hi z hz
    by_cases h0 : z = p i
    · exact absurd (h0 ▸ hz) (line i (by omega)).1
    by_cases h1 : z = p (i+1)
    · exact absurd (h1 ▸ hz) (line i (by omega)).2
    by_cases h2 : z = p (i+2)
    · exact absurd (h2 ▸ hz) (hit i hi)
    exact (keep i hi z h0 h1 h2).1 hz
  have ups : ∀ d i, i + d < T → ∀ z, ab i z → ab (i+d) z := by
    intro d
    induction d with
    | zero => intro i _ z hz; exact hz
    | succ d ih => intro i hi z hz; exact up (i+d) (by omega) z (ih i (by omega) z hz)
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij hj e
    by_cases h1 : j = i + 1
    · subst h1; exact cons i (by omega) e
    by_cases h2 : j = i + 2
    · subst h2; exact skip i (by omega) e
    -- j ≥ i+3 : p i is above in state j-2, but p j is below there
    have a := ups (j - 2 - (i+1)) (i+1) (by omega) (p i) (pass i (by omega))
    have e1 : i + 1 + (j - 2 - (i+1)) = j - 2 := by omega
    rw [e1] at a
    have b := hit (j-2) (by omega)
    have e2 : j - 2 + 2 = j := by omega
    rw [e2] at b
    exact b (e ▸ a)
  · intro z hz j hj hT e
    by_cases h0 : j = 0
    · subst h0; exact (line 0 hT).1 (e ▸ hz)
    by_cases h1 : j = 1
    · subst h1; exact (line 0 hT).2 (e ▸ hz)
    have a := ups (j-2) 0 (by omega) z hz
    have b := hit (j-2) (by omega)
    have e1 : 0 + (j-2) = j - 2 := by omega
    have e2 : j - 2 + 2 = j := by omega
    rw [e1] at a; rw [e2] at b
    exact b (e ▸ a)
  · intro z hz i
    induction i with
    | zero => intro _; exact Iff.rfl
    | succ i ih =>
      intro hi
      exact (ih (by omega)).trans
        (keep i hi z (hz i (by omega)) (hz (i+1) (by omega)) (hz (i+2) (by omega)))

#print axioms no_uncovered
#print axioms some_vertex_right
#print axioms window
end TurningCodes

/- Referee: concrete planar models satisfying ALL hypotheses of the three theorems of ../lean/Core.lean (so they are not vacuous).
   Compile Core.lean to Core.olean (lean -o), then run with LEAN_PATH pointing to its folder. -/
import Core
open TurningCodes
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 400000
def X : Fin 7 → Int := fun i => [6,1,11,17,16,15,13].getD i.val 0
def Y : Fin 7 → Int := fun i => [13,15,18,6,13,11,11].getD i.val 0
def det (a b c : Fin 7) : Int := (X b - X a) * (Y c - Y a) - (Y b - Y a) * (X c - X a)
/-- strict right turn, false on repeated points -/
def oS (a b c : Fin 7) : Bool := decide (det a b c < 0)

def model : Orient (Fin 7) where
  o := oS
  swap12 := by decide +kernel
  swap23 := by decide +kernel
  trans := by decide +kernel

-- (4.2): b0 = 0, r1 = 3, r2 = 6, q = 1, applied to the point z = 2
example : model.o 1 6 2 = false :=
  no_uncovered model 3 0 6 1 (by decide +kernel) (by decide +kernel) (by decide) 2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

-- (M1): b = 0, triangle 1,3,2, every tail x
example : ∀ x, (0 : Fin 7) ≠ x → model.o x 0 1 = true ∨ model.o x 0 3 = true ∨ model.o x 0 2 = true := fun x hx =>
  some_vertex_right model 0 1 3 2 x (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) hx

-- (2.4): points (i-4, (i-4)^2), i = 0..8; states 0->3, 3->8, 8->4, 4->7, first letter L (below = left, above = right)
def detC (a b c : Fin 9) : Int :=
  let f (i : Fin 9) : Int := (i.val : Int) - 4
  (f b - f a) * (f c * f c - f a * f a) - (f b * f b - f a * f a) * (f c - f a)
def pth : Nat → Fin 9 := fun i => [0,3,8,4,7].getD i 0
def abv (i : Nat) (z : Fin 9) : Prop := if i % 2 = 0 then detC (pth i) (pth (i+1)) z < 0 else detC (pth i) (pth (i+1)) z > 0
instance (i z) : Decidable (abv i z) := by unfold abv; infer_instance
def wmodel :=
  window abv pth 4
    (fun i hi => (by decide +kernel : ∀ i : Fin 3, ∀ z, z ≠ pth i → z ≠ pth (i.val+1) → z ≠ pth (i.val+2) → (abv i z ↔ abv (i.val+1) z)) ⟨i, by omega⟩)
    (fun i hi => (by decide +kernel : ∀ i : Fin 3, abv (i.val+1) (pth i)) ⟨i, by omega⟩)
    (fun i hi => (by decide +kernel : ∀ i : Fin 3, ¬ abv i (pth (i.val+2))) ⟨i, by omega⟩)
    (fun i hi => (by decide +kernel : ∀ i : Fin 4, ¬ abv i (pth i) ∧ ¬ abv i (pth (i.val+1))) ⟨i, by omega⟩)
    (fun i hi => (by decide +kernel : ∀ i : Fin 4, pth i ≠ pth (i.val+1)) ⟨i, by omega⟩)
    (fun i hi => (by decide +kernel : ∀ i : Fin 3, pth i ≠ pth (i.val+2)) ⟨i, by omega⟩)
-- X is not empty in this model
example : ∃ z, abv 0 z := ⟨1, by decide +kernel⟩
#print axioms model
#print axioms wmodel

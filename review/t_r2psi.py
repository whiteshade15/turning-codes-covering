from geo import *
def side(S,a,b,t): return left(S,a,b) if t=='L' else right(S,a,b)
def psi(S,st):
    a,b,t=st; c=rot(S,b,a,ccw=(t=='R')); return None if c is None else (b,c,F[t])

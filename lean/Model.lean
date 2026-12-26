import Double
namespace Ladder
open Theta
/- Physical top and bottom edges, ordered from left to right. The matching
equation at a vertex counts its left, right and vertical incidences. -/
def row (m : B) (top : Bool) (z : Nat) :=
  if (z%2=0) = (top=true) then m.y z else m.x z
def leftIn (m : B) (top : Bool) (z : Nat) :=
  if z=0 then (if top then m.a.p else m.a.c) else row m top (z-1)
def rightIn (n : Nat) (m : B) (top : Bool) (z : Nat) :=
  if z=n then (if (n%2=0) = (top=true) then m.a.d else m.a.q) else row m top z
def Vertices (n : Nat) (m : B) :=
  ∀ z, z≤n → ∀ t, leftIn m t z+rightIn n m t z+m.v z=1
theorem vertexEquations {n : Nat} (hn : 0<n) (m : B) :
    Vertices n m ↔ Fit n m := by
  constructor
  · intro f
    refine ⟨?_,?_,?_⟩
    · have a := f 0 (by omega) true
      have b := f 0 (by omega) false
      simp [leftIn,rightIn,row,show 0≠n by omega] at a b
      exact ⟨a,b⟩
    · intro i hi
      have a := f (i+1) (by omega) true
      have b := f (i+1) (by omega) false
      simp [leftIn,rightIn,row,show i+1≠n by omega] at a b
      grind
    have a := f n (by omega) true
    have b := f n (by omega) false
    simp [leftIn,rightIn,row,show n≠0 by omega] at a b
    grind
  intro f z hz t
  by_cases b : z=0
  · subst z
    cases t <;> simp [leftIn,rightIn,row,show 0≠n by omega]
    · exact f.1.2
    exact f.1.1
  by_cases c : z=n
  · subst z
    have := f.2.2
    cases t <;> simp [leftIn,rightIn,row,b] <;> grind
  have := f.2.1 (z-1) (by omega)
  rw [show z-1+1=z by omega] at this
  cases t <;> simp [leftIn,rightIn,row,b,c] <;> grind

theorem thetaVertices {i j k : Nat} (hi : 0<i) (hj : 0<j) (hk : 0<k) (a : Tri) :
    PM3 i j k a ↔ Vertices i a.u ∧ Vertices j a.v ∧ Vertices k a.w ∧
    a.u.a.c=a.v.a.d ∧ a.v.a.c=a.w.a.d ∧ a.w.a.c=a.u.a.d ∧
    a.u.a.p+a.v.a.p+a.w.a.p=1 ∧ a.u.a.q+a.v.a.q+a.w.a.q=1 := by
  rw [vertexEquations hi,vertexEquations hj,vertexEquations hk]
  rfl
theorem doubleVertices {i j : Nat} (hi : 0<i) (hj : 0<j) (a : Duo) :
    PM2 i j a ↔ Vertices i a.u ∧ Vertices j a.v ∧
    a.u.a.p=a.v.a.p ∧ a.u.a.c=a.v.a.q ∧ a.u.a.d=a.v.a.d ∧ a.u.a.q=a.v.a.c := by
  rw [vertexEquations hi,vertexEquations hj]
  rfl

/- The two lower-bound examples for f and af are the SAME matching.
The values below thus also give max_M(f(M)+af(M)). -/
def ExactAt {X : Type} (z : Nat) (cost : X → Nat) (test : X → Prop) :=
  (∃ t, test t ∧ cost t ≤ z) ∧ ∀ t, test t → z≤cost t
theorem thetaJoint (p q r : Nat) (hp : 2≤p) (hq : 2≤q) (hr : 2≤r) :
    let i := 2*p
    let j := 2*q
    let k := 2*r
    let a := path i j k
    PM3 i j k a ∧ ExactAt (p+q+r) (cost3 i j k) (Fix i j k false a) ∧
       ExactAt (2*(p+q+r)) (cost3 i j k) (Fix i j k true a) := by
  have f := pathPM (i:=2*p) (j:=2*q) (k:=2*r) (by omega) (by omega) (by omega)
  exact ⟨f,⟨(theta_F _ _ _ hp hq hr).1 _ f,fun _ => fLow hp hq hr⟩,
    (theta_Af _ _ _ hp hq hr).1 _ f,fun _ => antiLow hp hq hr⟩

theorem doubleJoint (p q : Nat) (hp : 3≤p) (hq : 3≤q) :
    let i := 2*p-1
    let j := 2*q-1
    let a : Duo := ⟨basic i 0 0,basic j 0 0⟩
    PM2 i j a ∧ ExactAt (p+q) (cost2 i j) (FixD i j false a) ∧
       ExactAt (2*(p+q)-1) (cost2 i j) (FixD i j true a) := by
  have f := (evenAt hp hq false).1
  exact ⟨f,⟨(double_specific _ _ hp hq false).1 _ f,(evenAt hp hq false).2⟩,
    (double_specific _ _ hp hq true).1 _ f,(evenAt hp hq true).2⟩
end Ladder

import Faces
namespace Ladder
open Theta Mode
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
variable {n i j k p q r : Nat} {m l s : B}

/- At p=2 replace the four remaining columns by two horizontal
pairs. The two long faces charged here then both alternate. -/
def start (p : Nat) : B := if p=2 then
  ⟨⟨1,1,0,0⟩,fun z => z%2,fun z => z%2,fun _ => 0⟩ else basic (2*p) 1 0
def finish (p : Nat) : B := if p=2 then
  ⟨⟨0,0,1,1⟩,fun z => 1-z%2,fun z => 1-z%2,fun _ => 0⟩ else basic (2*p) 0 1
def first (p : Nat) : Sel := if p=2 then
  ⟨fun z => z%2,1,1⟩ else ⟨fun z => if z=0 then 0 else 1,0,0⟩
def last (p : Nat) : Sel := if p=2 then
  ⟨fun z => 1-z%2,1,1⟩ else ⟨fun z => if z+1=2*p then 0 else 1,0,0⟩

theorem leftSpec (hp : 2≤p) : Fit (2*p) (start p) ∧ (start p).a=⟨1,1,0,0⟩ ∧
    (start p).v 0=0 ∧ Legal (2*p) (start p) (first p) ∧
    score (2*p) (first p) = 2*p-1+small p := by
  by_cases h : p=2
  · subst p
    refine ⟨?_,rfl,rfl,?_,rfl⟩ <;> simp [Fit,Legal,start,first] <;> grind
  simp only [start,first,small,h,ite_false]
  refine ⟨baseFit (by omega) (by decide) (by decide),rfl,rfl,?_,?_⟩
  · simp [Legal,basic]; grind
  have e := firstSum (fun z => if z=0 then 0 else 1) (2*p-1)
  rw [show 2*p-1+1=2*p by omega] at e
  simp [score,e,constant]
theorem rightSpec (hp : 2≤p) : Fit (2*p) (finish p) ∧ (finish p).a=⟨0,0,1,1⟩ ∧
    (finish p).v (2*p)=0 ∧ Legal (2*p) (finish p) (last p) ∧
    score (2*p) (last p)=2*p-1+small p := by
  by_cases h : p=2
  · subst p
    refine ⟨?_,rfl,rfl,?_,rfl⟩ <;> simp [Fit,Legal,finish,last] <;> grind
  simp only [finish,last,small,h,ite_false]
  refine ⟨baseFit (by omega) (by decide) (by decide),rfl,?_,?_,?_⟩
  · simp [basic,show 2*p≠0 by omega]
  · simp [Legal,basic]; grind
  have e := step (2*p-1) (fun z => if z+1=2*p then 0 else 1)
  have w : num (2*p-1) (fun z => if z+1=2*p then 0 else 1) =
      num (2*p-1) (fun _ => 1) := by apply numEq; intro i hi; split <;> omega
  rw [show 2*p-1+1=2*p by omega,w] at e
  simp [score,e,constant]

theorem frTry (hp : 2≤p) (hq : 2≤q) (hr : 2≤r) :
    Ach (2*p) (2*q) (2*r) false (2*(p+q+r)-2+small p+small q) := by
  obtain ⟨v,a,b,c,d⟩ := leftSpec hp
  obtain ⟨u,A,B',C,D⟩ := rightSpec hq
  refine ⟨⟨start p,finish q,basic (2*r) 0 0⟩,first p,last q,full,
    ⟨⟨v,u,baseFit (by omega) (by decide) (by decide),?_⟩,
     ⟨c,?_,?_⟩,⟨C,?_,?_⟩,⟨fullLegal _,by simp [full],by simp [full]⟩,by simp⟩,?_⟩
  all_goals simp [ED,Pole,a,b,A,B',basic,d,D,fullSize] <;> omega

theorem turnAch {v : Nat} (h : Ach i j k false v) : Ach j k i false v := by
  obtain ⟨a,s,t,u,⟨f,x,y,z,_⟩,rfl⟩ := h
  exact ⟨rot a,t,u,s,⟨turn f,y,z,x,by simp⟩,by omega⟩
theorem theta_Fr (p q r : Nat) (hp : 2≤p) (hq : 2≤q) (hr : 2≤r) :
    Peak (Ach (2*p) (2*q) (2*r) false) (fries p q r) := by
  refine ⟨?_,fun _ h => upperFr hp hq hr h⟩
  have a := frTry hp hq hr
  have b := turnAch (turnAch (frTry hq hr hp))
  have c := turnAch (frTry hr hp hq)
  have h : fries p q r = 2*(p+q+r)-2+small p+small q ∨
       fries p q r = 2*(q+r+p)-2+small q+small r ∨
       fries p q r = 2*(r+p+q)-2+small r+small p := by
    unfold fries small; split <;> split <;> split <;> omega
  rcases h with h|h|h
  · rw [h]; exact a
  · rw [h]; exact b
  · rw [h]; exact c
end Ladder

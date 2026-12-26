import Three
namespace Ladder
open Theta Mode
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

structure Duo where
  u : B
  v : B
def Join (a b : Port) := a.p=b.p ∧ a.c=b.q ∧ a.d=b.d ∧ a.q=b.c
def PM2 (i j : Nat) (m : Duo) := Fit i m.u ∧ Fit j m.v ∧ Join m.u.a m.v.a
def Ext2 (s m l : B) := Ext s m l ∧ K s.a.d m.a.d l.a.d
def Keep2 (i j : Nat) (s m l : Duo) := Keep i s.u m.u l.u ∧
  Keep j s.v m.v l.v ∧ Ext2 s.u m.u l.u
def Same2 (i j : Nat) (m l : Duo) := Same i m.u l.u ∧ Same j m.v l.v
def Complete2 (i j : Nat) (s : Duo) :=
  ∀ m l, PM2 i j m → PM2 i j l → Keep2 i j s m l → Same2 i j m l
def cost2 (i j : Nat) (s : Duo) :=
  slots i s.u + slots j s.v + outside s.u + s.u.a.d

variable {i j : Nat} {m l : B} {s : Duo}

def Move (a b : Port) :=
  (Valid a o ∨ Valid a x ∨ Valid a y) ∧
  (Valid b o ∨ Valid b x ∨ Valid b y) ∧
  (Valid a y → Valid b y) ∧ (Valid a o → ¬ Valid b x) ∧
  (Valid a o → Valid b o → b.q≤a.q)

theorem movement (hi : 5≤i) (ei : i%2=1) (f : Fit i m) (g : Fit i l)
    (r : Keep i cross m l) : Move m.a l.a := by
  refine ⟨valid (by omega) f,valid (by omega) g,?_,?_,?_⟩
  · intro a
    have h0 := (r.1 0 (by omega)).2 (by simp [cross])
    have h1 := (r.1 1 (by omega)).2 (by simp [cross])
    have := gapEq f 0 (by omega)
    have := gapEq f 1 (by omega)
    have := gapEq g 0 (by omega)
    have := g.2.1 0 (by omega)
    have := valid (by omega) g
    simp only [Valid,Nat.zero_add] at *
    omega
  · intro a b
    have h0 := (r.1 0 (by omega)).2 (by simp [cross])
    have h1 := (r.1 1 (by omega)).2 (by simp [cross])
    have hv := r.2 1 (by omega) (by simp [cross])
    have := gapEq g 0 (by omega)
    have := gapEq g 1 (by omega)
    have := gapEq f 0 (by omega)
    have := g.2.1 0 (by omega)
    have := f.2.1 0 (by omega)
    simp only [Valid,Nat.zero_add] at *
    omega
  · intro a b
    have hr := (r.1 (i-1) (by omega)).2 (by simp [cross])
    have hv := r.2 i (by omega) (by simp [cross,ei])
    have := f.2.2
    have := g.2.2
    omega

theorem joinRecovery {a b c d : Port} (m : Move a c) (l : Move b d)
    (h : Join a b) (g : Join c d) (k : a.p=1 → c.p=1) : a=c ∧ b=d := by
  rcases a with ⟨_,_,_,_⟩
  rcases b with ⟨_,_,_,_⟩
  rcases c with ⟨_,_,_,_⟩
  rcases d with ⟨_,_,_,_⟩
  simp only [Move,Join,Valid,Port.mk.injEq] at *
  grind

/-- With fixed ports, unmarked X-rails are recovered from Y-rails.
An extra Y in the new matching would destroy a marked odd rung. -/
theorem innerD (hi : 5≤i) (f : Fit i m) (g : Fit i l)
    (r : Keep i cross m l) (eq : m.a=l.a) : Same i m l := by
  have gaps : ∀ z, z<i → m.x z=l.x z ∧ m.y z=l.y z := by
    intro z hz
    have u := gapEq f z hz
    have v := gapEq g z hz
    have a := (r.1 z hz).2 (by simp [cross])
    rw [eq] at u
    by_cases b : z%2=1
    · have t := r.2 z (by omega) (by simp [cross,b])
      have hf := f.2.1 (z-1) (by omega)
      have hg := g.2.1 (z-1) (by omega)
      rw [show z-1+1=z by omega] at hf hg
      have h := (r.1 (z-1) (by omega)).2 (by simp [cross])
      have w := gapEq f (z-1) (by omega)
      have q := gapEq g (z-1) (by omega)
      rw [eq] at w
      omega
    · have b' : (z+1)%2=1 := by omega
      have t := r.2 (z+1) (by omega) (by simp [cross,b'])
      by_cases last : z+1=i
      · have w := f.2.2
        have q := g.2.2
        rw [←last,Nat.add_sub_cancel,eq] at w
        rw [←last,Nat.add_sub_cancel] at q
        omega
      · have w := f.2.1 z (by omega)
        have q := g.2.1 z (by omega)
        have h := (r.1 (z+1) (by omega)).2 (by simp [cross])
        have e := gapEq f (z+1) (by omega)
        have y := gapEq g (z+1) (by omega)
        rw [eq] at e
        omega
  refine ⟨eq,gaps,?_⟩
  intro z hz
  cases z with
  | zero =>
    have hm := f.1
    have hl := g.1
    rw [eq] at hm
    have := gaps 0 (by omega)
    omega
  | succ z =>
    by_cases e : z+1=i
    · have hm := f.2.2
      have hl := g.2.2
      rw [eq,←e,Nat.add_sub_cancel] at hm
      rw [←e,Nat.add_sub_cancel] at hl
      have := gaps z (by omega)
      omega
    · have := f.2.1 z (by omega)
      have := g.2.1 z (by omega)
      have := gaps z (by omega)
      have := gaps (z+1) (by omega)
      omega

theorem upper2 (hi : 5≤i) (hj : 5≤j) (ei : i%2=1) (ej : j%2=1) :
    Complete2 i j ⟨cross,cross⟩ := by
  intro a b f g r
  obtain ⟨e,d⟩ := joinRecovery (movement hi ei f.1 g.1 r.1)
    (movement hj ej f.2.1 g.2.1 r.2.1) f.2.2 g.2.2 (r.2.2.1.1 (by decide))
  exact ⟨innerD hi f.1 g.1 r.1 e,innerD hj f.2.1 g.2.1 r.2.1 d⟩

theorem lower2 (p q : Nat) (hp : 2≤p) (hq : 2≤q) (h : Complete2 (2*p+1) (2*q+1) s) :
    3*(p+q)+5 ≤ cost2 (2*p+1) (2*q+1) s := by
  let i := 2*p+1
  let j := 2*q+1
  let a := basic i 0 0
  let b := basic j 0 0
  have fa : Fit i a := baseFit (by omega) (by decide) (by decide)
  have fb : Fit j b := baseFit (by omega) (by decide) (by decide)
  have f : PM2 i j ⟨a,b⟩ := ⟨fa,fb,rfl,rfl,rfl,rfl⟩
  have r : Sq i s.u := by
    apply sqForce
    intro t ht
    have g : PM2 i j ⟨flip t,b⟩ := ⟨flipFit ht,fb,rfl,rfl,rfl,rfl⟩
    constructor
    · intro k
      exact (diffFlip t ht).1 (h _ _ g f ⟨k,unchanged _ _ _,unchangedE s.u a,fun _ x => x⟩).1
    · intro k
      exact (diffFlip t ht).2 (h _ _ f g ⟨k,unchanged _ _ _,unchangedE s.u a,fun _ x => x⟩).1
  have t : Sq j s.v := by
    apply sqForce
    intro u hu
    have g : PM2 i j ⟨a,flip u⟩ := ⟨fa,flipFit hu,rfl,rfl,rfl,rfl⟩
    constructor
    · intro k
      exact (diffFlip u hu).1 (h _ _ g f ⟨unchanged _ _ _,k,unchangedE s.u a,fun _ x => x⟩).2
    · intro k
      exact (diffFlip u hu).2 (h _ _ f g ⟨unchanged _ _ _,k,unchangedE s.u a,fun _ x => x⟩).2
  have z : 0 < outside s.u + s.u.a.d := by
    apply Classical.byContradiction
    intro no
    have g : PM2 i j ⟨basic i 1 1,basic j 1 1⟩ :=
      ⟨baseFit (by omega) (by decide) (by decide),baseFit (by omega) (by decide) (by decide),rfl,rfl,rfl,rfl⟩
    have z := (h _ _ g f (by
      unfold outside at no
      simp [Keep2,Keep,Ext2,Ext,basic,K,a,b]
      grind)).1.1
    simp [a,basic] at z
  have := sqD p _ r
  have := sqD q _ t
  unfold cost2
  omega

theorem double_cf (p q : Nat) (hp : 3≤p) (hq : 3≤q) :
    let i := 2*p-1
    let j := 2*q-1
    (∃ s, Complete2 i j s ∧ cost2 i j s=3*(p+q)-1) ∧
    ∀ s, Complete2 i j s → 3*(p+q)-1 ≤ cost2 i j s := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p≠0)
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q≠0)
  rw [show 2*p.succ-1=2*p+1 by omega,show 2*q.succ-1=2*q+1 by omega]
  dsimp only
  refine ⟨⟨_,upper2 (by omega) (by omega) (by omega) (by omega),?_⟩,?_⟩
  · simp only [cost2,sizeD]
    simp [outside,cross]
    omega
  · intro s h
    have := lower2 p q (by omega) (by omega) h
    omega
end Ladder

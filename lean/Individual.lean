import Facial
namespace Ladder
open Theta Mode
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
variable {n i j k p q r : Nat} {m l s : B}

/- Positive multiplicities may be projected to support, and marks that
are irrelevant for the fixed matching can simply be dropped. -/
def Fix (i j k : Nat) (anti : Bool) (a t : Tri) :=
  ∀ b, PM3 i j k b → (if anti then Keep3 i j k t b a else Keep3 i j k t a b) →
    Same3 i j k a b
def Maximum (i j k : Nat) (anti : Bool) (z : Nat) :=
  (∀ a, PM3 i j k a → ∃ t, Fix i j k anti a t ∧ cost3 i j k t ≤ z) ∧
  (∃ a, PM3 i j k a ∧ ∀ t, Fix i j k anti a t → z ≤ cost3 i j k t)
theorem turn {a : Tri} (f : PM3 i j k a) : PM3 j k i (rot a) := by
  obtain ⟨u,v,w,x,y,z,h,g⟩ := f
  exact ⟨v,w,u,y,z,x,by dsimp [rot]; omega,by dsimp [rot]; omega⟩
theorem turnK {a b t : Tri} (f : Keep3 i j k t a b) : Keep3 j k i (rot t) (rot a) (rot b) := by
  obtain ⟨u,v,w,x,y,z⟩ := f
  exact ⟨v,w,u,y,z,x⟩
theorem turnF {a t : Tri} {d : Bool} (h : Fix i j k d a t) : Fix j k i d (rot a) (rot t) := by
  intro b hb r
  obtain ⟨u,v,w⟩ := h _ (turn (turn hb)) (by cases d <;> exact turnK (turnK r))
  exact ⟨v,w,u⟩
def onePair (n u v z : Nat) : B :=
  ⟨⟨u,u,v,v⟩,(flip z).x,(flip z).y,fun i => if i=z ∨ i=z+1 then 0 else (basic n u v).v i⟩
theorem fitsOne {u v z : Nat} (hu : u≤1) (hv : v≤1) (hz : u≤z) (ht : z+v<n) :
    Fit n (onePair n u v z) := by
  simp [Fit,onePair,flip,basic]
  grind

def Needed (d : Bool) (s : B) (z : Nat) :=
  if d then 0<s.x z+s.y z else 0<s.v z+s.v (z+1)
theorem need {a t : Tri} {u v z : Nat} {d : Bool} (f : PM3 i j k a)
    (b : a.u=basic i u v) (h : Fix i j k d a t)
    (hu : u≤1) (hv : v≤1) (hz : u≤z) (ht : z+v<i) : Needed d t.u z := by
  let q : Tri := ⟨onePair i u v z,a.v,a.w⟩
  rw [PM3,b] at f
  have g : PM3 i j k q := ⟨fitsOne hu hv hz ht,f.2⟩
  apply Classical.byContradiction
  intro miss
  have hh : Keep i t.u (onePair i u v z) a.u ∧ d=true ∨
            Keep i t.u a.u (onePair i u v z) ∧ d=false := by
    rw [b]
    cases d <;> simp [Needed,Keep,onePair,flip,basic] at miss ⊢ <;> grind
  have ll := h q g (by
    dsimp [q]
    rw [show a = (⟨basic i u v,a.v,a.w⟩ : Tri) from by cases a; simp_all]
    rcases hh with ⟨w,rfl⟩|⟨w,rfl⟩ <;> rw [b] at w <;>
     exact ⟨w,unchanged _ _ _,unchanged _ _ _,unchangedE _ (basic i u v),unchangedE _ _,unchangedE _ _⟩)
  have e := (ll.1.2.1 z (by omega)).1
  simp [q,b,onePair,flip,basic] at e

theorem pairSum (p : Nat) (f : Nat → Nat) (z : Nat) :
    num (2*p+z) f = num z f + num p (fun i => f (2*i+z)+f (2*i+z+1)) := by
  induction p with
  | zero => simp [num]
  | succ p ih =>
    rw [show 2*(p+1)+z=2*p+z+1+1 by omega,step (2*p+z+1),step (2*p+z),ih,step p]
    omega
theorem firstSum (f : Nat → Nat) (n : Nat) :
    num (n+1) f = f 0 + num n (fun i => f (i+1)) := by
  induction n with
  | zero => simp [num]
  | succ n ih => rw [step (n+1),ih,step n]; omega
theorem atleast (f : Nat → Nat) (h : ∀ z, z<n → 0<f z) : n ≤ num n f := by
  simpa [constant] using mono (n:=n) (f:=fun _ => 1) (g:=f) h
theorem fLocal {u v : Nat} (a : u+v≤1)
    (h : ∀ z, u≤z → z+v<2*p → Needed false s z) : p≤slots (2*p) s := by
  have e := atleast (n:=p) (fun i => s.v (2*i+u)+s.v (2*i+u+1))
    fun i hi => h _ (by omega) (by omega)
  have := pairSum p s.v u
  unfold slots
  by_cases b : u=0
  · subst u; simp only [Nat.add_zero] at this e; rw [step (2*p)]; omega
  · rw [show u=1 by omega] at this e; omega

theorem fLow {t : Tri} (hp : 2≤p) (hq : 2≤q) (hr : 2≤r)
    (h : Fix (2*p) (2*q) (2*r) false (path (2*p) (2*q) (2*r)) t) :
    p+q+r ≤ cost3 (2*p) (2*q) (2*r) t := by
  have f := pathPM (i:=2*p) (j:=2*q) (k:=2*r) (by omega) (by omega) (by omega)
  have a := fLocal (p:=p) (s:=t.u) (u:=1) (v:=0) (by decide)
    (fun _ => need f rfl h (by decide) (by decide))
  have b := fLocal (p:=q) (s:=t.v) (u:=0) (v:=1) (by decide)
    (fun _ => need (turn f) rfl (turnF h) (by decide) (by decide))
  have c := fLocal (p:=r) (s:=t.w) (u:=0) (v:=0) (by decide)
    (fun _ => need (turn (turn f)) rfl (turnF (turnF h)) (by decide) (by decide))
  unfold cost3; omega


theorem antiLow {t : Tri} (hp : 2≤p) (hq : 2≤q) (hr : 2≤r)
    (h : Fix (2*p) (2*q) (2*r) true (path (2*p) (2*q) (2*r)) t) :
    2*(p+q+r) ≤ cost3 (2*p) (2*q) (2*r) t := by
  have f := pathPM (i:=2*p) (j:=2*q) (k:=2*r) (by omega) (by omega) (by omega)
  have a := atleast (n:=2*p-1) (fun z => toll t.u (z+1)) fun z hz =>
    need (z:=z+1) f (u:=1) (v:=0) rfl h (by decide) (by decide) (by omega) (by omega)
  have b := atleast (n:=2*q-1) (toll t.v) fun z hz =>
    need (z:=z) (turn f) (u:=0) (v:=1) rfl (turnF h) (by decide) (by decide) (by omega) (by omega)
  have c := atleast (n:=2*r) (toll t.w) fun z hz =>
    need (z:=z) (turn (turn f)) (u:=0) (v:=0) rfl (turnF (turnF h)) (by decide) (by decide) (by omega) (by omega)
  have A := firstSum (toll t.u) (2*p-1)
  have B' := step (2*q-1) (toll t.v)
  rw [show 2*p-1+1=2*p by omega] at A
  rw [show 2*q-1+1=2*q by omega] at B'
  have H : 0<t.v.a.p+t.v.a.c+t.w.a.q+t.u.v 0+t.v.v (2*q) := by
    apply Classical.byContradiction
    intro no
    let m : Tri := ⟨basic (2*p) 0 0,basic (2*q) 1 0,basic (2*r) 0 1⟩
    have g : PM3 (2*p) (2*q) (2*r) m := ⟨baseFit (by omega) (by decide) (by decide),
      baseFit (by omega) (by decide) (by decide),baseFit (by omega) (by decide) (by decide),rfl,rfl,rfl,rfl,rfl⟩
    have e := (h m g (by
      simp [m,path,Keep3,Keep,Ext,K,basic]
      grind)).1.1
    simp [path,basic,m] at e
  have G : 0<t.w.a.p+t.w.a.c+t.u.a.q+toll t.u 0+toll t.v (2*q-1) := by
    apply Classical.byContradiction
    intro no
    let m : Tri := ⟨onePair (2*p) 0 1 0, onePair (2*q) 0 0 (2*q-1), basic (2*r) 1 0⟩
    have g : PM3 (2*p) (2*q) (2*r) m := ⟨fitsOne (by decide) (by decide) (by omega) (by omega),
      fitsOne (by decide) (by decide) (by omega) (by omega),baseFit (by omega) (by decide) (by decide),
      rfl,rfl,rfl,rfl,rfl⟩
    have e := (h m g (by
      unfold toll at no
      simp [m,path,Keep3,Keep,Ext,K,onePair,basic,flip]
      grind)).1.1
    simp [path,basic,m,onePair] at e
  have := atMost t.u.v (n:=2*p+1) (i:=0) (by omega)
  have := atMost t.v.v (n:=2*q+1) (i:=2*q) (by omega)
  unfold toll at *
  unfold cost3 slots outside
  omega
end Ladder

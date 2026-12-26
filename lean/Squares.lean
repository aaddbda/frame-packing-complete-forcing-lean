import Bags
namespace Ladder
open Theta
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

def railBand (n : Nat) : B :=
  ⟨ZeroP, fun i => if i<n then 1 else 0, fun i => if i<n then 1 else 0, fun _ => 0⟩
def rungBand (a p : Nat) : B :=
  ⟨ZeroP,fun _ => 0,fun _ => 0,fun i => if a≤i ∧ i<a+2*p then 1 else 0⟩
def Square (n : Nat) (b : B) :=
  ∃ i, i<n ∧ (b=minus (flip i) (basic n 0 0) ∨ b=minus (basic n 0 0) (flip i))
abbrev Local (n : Nat) := Bag blank plus (Square n)

theorem rails (n r : Nat) (h : r≤n) : Local n r (railBand r) := by
  induction r with
  | zero =>
    have e : railBand 0=blank := by simp [railBand,blank]
    rw [e]
    exact .empty
  | succ r ih =>
    have e : railBand (r+1) = plus (railBand r) (minus (flip r) (basic n 0 0)) := by
      apply Bext
      · rfl
      all_goals intro i; simp [railBand,plus,minus,flip,basic]; grind
    rw [e]
    exact .pair (ih (by omega)) (.leaf ⟨r,h,Or.inl rfl⟩)

theorem verts (n a p : Nat) (h : a+2*p≤n+1) : Local n p (rungBand a p) := by
  induction p with
  | zero =>
    have e : rungBand a 0 = blank := by
      apply Bext
      · rfl
      · exact fun _ => rfl
      · exact fun _ => rfl
      intro i
      simp [rungBand,blank]
    rw [e]; exact .empty
  | succ p ih =>
    let r := a+2*p
    have hr : r<n := by dsimp [r]; omega
    have e : rungBand a (p+1) = plus (rungBand a p)
        (minus (basic n 0 0) (flip r)) := by
      apply Bext
      · rfl
      all_goals intro i; simp [rungBand,plus,minus,flip,basic,r] <;> grind
    -- A band of 2p columns is p disjoint rung frames.
    rw [e]
    exact .pair (ih (by omega)) (.leaf ⟨r,hr,Or.inr rfl⟩)

def band (n a p : Nat) := plus (railBand n) (rungBand a p)
theorem bands (n a p : Nat) (h : a+2*p≤n+1) : Local n (n+p) (band n a p) :=
  .pair (rails n n (by omega)) (verts n a p h)

theorem fromSquare {n : Nat} (hn : 0<n) {r : B} (h : Square n r) :
    ∃ a b, Fit n a ∧ Fit n b ∧ a.a=ZeroP ∧ b.a=ZeroP ∧ ¬Same n a b ∧ r=minus a b := by
  obtain ⟨i,hi,t|t⟩ := h
  · exact ⟨_,_,flipFit hi,baseFit hn (by decide) (by decide),rfl,rfl,(diffFlip i hi).1,t⟩
  · exact ⟨_,_,baseFit hn (by decide) (by decide),flipFit hi,rfl,rfl,(diffFlip i hi).2,t⟩

theorem liftTwo {i j a b : Nat} (hi : 0<i) (hj : 0<j)
    {s t : B} (hs : Local i a s) (ht : Local j b t) :
    Bag zero2 join2 (Row2 i j) (a+b) ⟨s,t⟩ := by
  let R := Bag zero2 join2 (Row2 i j)
  have l : R a ⟨s,blank⟩ := by
    apply hs.lift (fun z => (⟨z,blank⟩ : Duo)) rfl (fun _ _ => rfl)
    intro z hz
    obtain ⟨m,n,f,g,p,q,d,rfl⟩ := fromSquare hi hz
    let w := basic j 0 0
    have v : Fit j w := baseFit hj (by decide) (by decide)
    refine ⟨⟨m,w⟩,⟨n,w⟩,⟨f,v,?_⟩,⟨g,v,?_⟩,fun k => d k.1,?_⟩
    · change Join m.a w.a; rw [p]; exact ⟨rfl,rfl,rfl,rfl⟩
    · change Join n.a w.a; rw [q]; exact ⟨rfl,rfl,rfl,rfl⟩
    · simp [diff2]
  have r : R b ⟨blank,t⟩ := by
    apply ht.lift (fun z => (⟨blank,z⟩ : Duo)) rfl (fun _ _ => rfl)
    intro z hz
    obtain ⟨m,n,f,g,p,q,d,rfl⟩ := fromSquare hj hz
    let w := basic i 0 0
    have v : Fit i w := baseFit hi (by decide) (by decide)
    refine ⟨⟨w,m⟩,⟨w,n⟩,⟨v,f,?_⟩,⟨v,g,?_⟩,fun k => d k.2,?_⟩
    · change Join w.a m.a; rw [p]; exact ⟨rfl,rfl,rfl,rfl⟩
    · change Join w.a n.a; rw [q]; exact ⟨rfl,rfl,rfl,rfl⟩
    · simp [diff2]
  simpa [join2] using Bag.pair l r

theorem pmrot {i j k : Nat} {s : Tri} (h : PM3 i j k s) :
    PM3 j k i (rot s) := by
  obtain ⟨u,v,w,uv,vw,wu,x,y⟩ := h
  exact ⟨v,w,u,vw,wu,uv,by dsimp [rot]; omega,by dsimp [rot]; omega⟩

theorem rotrow {i j k : Nat} {s : Tri} (h : Row3 i j k s) :
    Row3 j k i (rot s) := by
  obtain ⟨m,n,f,g,d,rfl⟩ := h
  exact ⟨_,_,pmrot f,pmrot g,fun ⟨x,y,z⟩ => d ⟨z,x,y⟩,rfl⟩

theorem liftOne {i j k a : Nat} (hi : 0<i) (hj : 0<j) (hk : 0<k)
    {s : B} (hs : Local i a s) :
    Bag zero3 join3 (Row3 i j k) a ⟨s,blank,blank⟩ := by
  apply hs.lift (fun z => (⟨z,blank,blank⟩ : Tri)) rfl (fun _ _ => rfl)
  intro z hz
  obtain ⟨m,n,f,g,p,q,d,rfl⟩ := fromSquare hi hz
  let v := basic j 1 0
  let w := basic k 0 1
  have hv : Fit j v := baseFit hj (by decide) (by decide)
  have hw : Fit k w := baseFit hk (by decide) (by decide)
  have aux : ∀ x : B, Fit i x → x.a=ZeroP → PM3 i j k ⟨x,v,w⟩ := by
    intro x h e
    refine ⟨h,hv,hw,?_,rfl,?_,?_⟩ <;> simp [ED,Pole,e,ZeroP,v,w,basic]
  refine ⟨_,_,aux m f p,aux n g q,fun k => d k.1,?_⟩
  simp [diff3]

theorem liftThree {i j k a b c : Nat} (hi : 0<i) (hj : 0<j) (hk : 0<k)
    {s t u : B} (hs : Local i a s) (ht : Local j b t) (hu : Local k c u) :
    Bag zero3 join3 (Row3 i j k) (a+b+c) ⟨s,t,u⟩ := by
  have q {i j k a : Nat} {s : Tri} (h : Bag zero3 join3 (Row3 i j k) a s) :
      Bag zero3 join3 (Row3 j k i) a (rot s) :=
    h.lift rot rfl (fun _ _ => rfl) (fun _ => rotrow)
  simpa [join3,rot] using Bag.pair (Bag.pair (liftOne hi hj hk hs)
    (q (q (liftOne hj hk hi ht)))) (q (liftOne hk hi hj hu))
end Ladder

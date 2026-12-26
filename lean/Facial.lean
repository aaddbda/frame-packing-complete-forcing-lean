import Packing
namespace Ladder
open Theta
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
/- Long faces. X edges are bottom at even gaps; thus on the top,
even gaps are Y edges. A frame hits the alternating rail parity
or uses one of the external edges with the same phase. -/
def see (n : Nat) (s : B) (top even : Bool) :=
  ∃ i, i<n ∧ i%2=(if even then 0 else 1) ∧ 0<(if top=even then s.y i else s.x i)
def long3 (n j : Nat) (u prev next : B) :=
  (see n u true true ∨ 0 < prev.a.p + prev.a.c) ∧
  (see n u true false ∨ 0 < u.a.p + prev.v 0) ∧
  (see n u false true ∨ 0 < u.a.q + next.v j) ∧
  (see n u false false ∨ 0 < next.a.q + u.a.c)
def Face3 (i j k : Nat) (s : Tri) :=
  Sq i s.u ∧ Sq j s.v ∧ Sq k s.w ∧ long3 i j s.u s.w s.v ∧ long3 j k s.v s.u s.w ∧ long3 k i s.w s.v s.u
def Face2 (i j : Nat) (s : Duo) :=
  Sq i s.u ∧ Sq j s.v ∧
  (see i s.u true true ∨ 0<s.v.v 0) ∧ (see i s.u true false ∨ 0<s.u.a.p+s.u.a.q) ∧
  (see i s.u false true ∨ 0<s.v.v j) ∧ (see i s.u false false ∨ 0<s.u.a.c+s.u.a.d) ∧
  (see j s.v true true ∨ 0<s.u.v 0) ∧ (see j s.v true false ∨ 0<s.u.a.p+s.u.a.c) ∧
  (see j s.v false true ∨ 0<s.u.v i) ∧ (see j s.v false false ∨ 0<s.u.a.q+s.u.a.d)

theorem seeAll {n : Nat} (h : 4≤n) (x y : Bool) : see n (mark n false) x y := by
  cases x <;> cases y
  · exact ⟨3,by omega,by decide,by simp [mark]⟩
  · exact ⟨0,by omega,by decide,by simp [mark]⟩
  · exact ⟨1,by omega,by decide,by simp [mark]⟩
  · exact ⟨2,by omega,by decide,by simp [mark]⟩
theorem sqAll (n : Nat) : Sq n (mark n false) := by
  intro i hi
  simp [mark]
  grind
theorem seeLong {n : Nat} (h : 4≤n) (j : Nat) (a b : B) :
    long3 n j (mark n false) a b :=
  ⟨Or.inl (seeAll h _ _),Or.inl (seeAll h _ _),Or.inl (seeAll h _ _),Or.inl (seeAll h _ _)⟩

theorem theta_face (p q r : Nat) (hp : 2≤p) (hq : 2≤q) (hr : 2≤r) :
    let i := 2*p
    let j := 2*q
    let k := 2*r
    (∃ s, Face3 i j k s ∧ cost3 i j k s=3*(p+q+r)) ∧
    (∀ s, Face3 i j k s → 3*(p+q+r) ≤ cost3 i j k s) := by
  dsimp only
  refine ⟨⟨⟨mark _ false,mark _ false,mark _ false⟩,
    ⟨sqAll _,sqAll _,sqAll _,seeLong (by omega) _ _ _,seeLong (by omega) _ _ _,seeLong (by omega) _ _ _⟩,?_⟩,?_⟩
  · simp only [cost3,sizeT]
    simp [outside,mark,ZeroP]
    omega
  · intro s h
    have := sqT _ _ h.1
    have := sqT _ _ h.2.1
    have := sqT _ _ h.2.2.1
    unfold cost3
    omega

theorem oddSize (p : Nat) : slots (2*p-1) (mark (2*p-1) false) = 2*p-1 + (2*p-1+1)/2 := by
  have q : ∀ n, slots n (mark n false)=n + num (n+1) (fun i => if i%2=1 then 1 else 0) := by
    intro n
    have f : (fun i : Nat => (if i<2 then 1 else 0)+(if i<2 then 0 else 1)) = fun _ => 1 := by
      funext i; grind
    simp [slots,mark,f,constant]
  rw [q]
  cases p with
  | zero => rfl
  | succ p =>
    rw [show 2*p.succ-1+1=2*p.succ by omega]
    have := oddCount p.succ false
    simpa using this

theorem double_face (p q : Nat) (hp : 3≤p) (hq : 3≤q) :
    let i := 2*p-1
    let j := 2*q-1
    (∃ s, Face2 i j s ∧ cost2 i j s=3*(p+q)-2) ∧
    (∀ s, Face2 i j s → 3*(p+q)-2 ≤ cost2 i j s) := by
  dsimp only
  refine ⟨⟨⟨mark (2*p-1) false,mark (2*q-1) false⟩,?_,?_⟩,?_⟩
  · refine ⟨sqAll _,sqAll _,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> left <;> apply seeAll <;> omega
  · simp only [cost2,oddSize]
    simp [mark,ZeroP,outside]
    omega
  · intro s h
    have a := sqD (p-1) s.u (by rw [show 2*(p-1)+1=2*p-1 by omega]; exact h.1)
    have b := sqD (q-1) s.v (by rw [show 2*(q-1)+1=2*q-1 by omega]; exact h.2.1)
    rw [show 2*(p-1)+1=2*p-1 by omega] at a
    rw [show 2*(q-1)+1=2*q-1 by omega] at b
    unfold cost2
    omega
end Ladder

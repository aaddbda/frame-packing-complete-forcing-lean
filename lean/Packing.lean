import Squares
namespace Ladder
open Theta
set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false

def allInside : B := ⟨ZeroP,fun _ => 1,fun _ => 1,fun _ => 1⟩
def half : Tri := ⟨allInside,allInside,allInside⟩
theorem halfCover {i j k : Nat} (hi : 4≤i) (hj : 4≤j) (hk : 4≤k) :
    Covers3 i j k 2 half := by
  rintro _ ⟨m,l,f,g,d,rfl⟩
  have h := twoInside hi hj hk f g d
  simpa [val3,half,diff3,value,allInside,ve,ZeroP,loss,slots] using h

theorem halfSize (p q r : Nat) : cost3 (2*p) (2*q) (2*r) half=6*(p+q+r)+3 := by
  simp [cost3,half,allInside,outside,ZeroP,slots,constant]
  omega

def extra (i j k : Nat) :=
  diff3 (path i j k) (rot (rot (path j k i)))
theorem extraRow {i j k : Nat} (hi : 0<i) (hj : 0<j) (hk : 0<k) :
    Row3 i j k (extra i j k) := by
  refine ⟨_,_,pathPM hi hj hk,pmrot (pmrot (pathPM hj hk hi)),?_,rfl⟩
  intro bad
  have := bad.1.1
  simp [path,rot,basic] at this

theorem packThree (p q r : Nat) (hp : 2≤p) (hq : 2≤q) (hr : 2≤r) :
    Pack3 (2*p) (2*q) (2*r) 1 (3*(p+q+r)+1) := by
  have h := liftThree (by omega) (by omega) (by omega)
      (bands (2*p) 0 p (by omega)) (bands (2*q) 1 q (by omega)) (bands (2*r) 0 r (by omega))
  rw [show 3*(p+q+r)+1=(2*p+p)+(2*q+q)+(2*r+r)+1 by omega]
  refine ⟨_,.pair h (.leaf (extraRow (by omega) (by omega) (by omega))),?_,?_,?_⟩
  all_goals
    simp [Cap,join3,band,railBand,rungBand,extra,diff3,path,rot,minus,basic,plus,ZeroP]
    <;> grind

def doubled (p : Nat) := plus (band (2*p) 0 p) (band (2*p) 1 p)
theorem doubleLocal (p : Nat) : Local (2*p) (6*p) (doubled p) := by
  rw [show 6*p=2*p+p+(2*p+p) by omega]
  exact .pair (bands _ _ _ (by omega)) (bands _ _ _ (by omega))

theorem packHalf (p q r : Nat) (hp : 2≤p) (hq : 2≤q) (hr : 2≤r) :
    Pack3 (2*p) (2*q) (2*r) 2 (6*(p+q+r)+3) := by
  have h := liftThree (by omega) (by omega) (by omega) (doubleLocal p) (doubleLocal q) (doubleLocal r)
  have t := extraRow (by omega : 0<2*p) (by omega : 0<2*q) (by omega : 0<2*r)
  have u := rotrow (extraRow (by omega : 0<2*r) (by omega : 0<2*p) (by omega : 0<2*q))
  have v := rotrow (rotrow (extraRow (by omega : 0<2*q) (by omega : 0<2*r) (by omega : 0<2*p)))
  rw [show 6*(p+q+r)+3=6*p+6*q+6*r+(1+1+1) by omega]
  refine ⟨_,.pair h (.pair (.pair (.leaf t) (.leaf u)) (.leaf v)),?_,?_,?_⟩
  all_goals
    simp [Cap,join3,doubled,band,railBand,rungBand,extra,diff3,path,rot,minus,basic,plus,ZeroP]
    <;> grind

/-- Simultaneous optimal packing, scaled duality and exact complete forcing.
A rational assignment with denominator d is a multiset of capacity d
or a nonnegative integer mask with demand d, respectively. -/
theorem theta_main (p q r : Nat) (hp : 2≤p) (hq : 2≤q) (hr : 2≤r) :
    let i := 2*p
    let j := 2*q
    let k := 2*r
    let P := p+q+r
    Pack3 i j k 1 (3*P+1) ∧ (∀ n, Pack3 i j k 1 n → n≤3*P+1) ∧
    Pack3 i j k 2 (6*P+3) ∧ (∀ d n, Pack3 i j k d n → 2*n ≤ (6*P+3)*d) ∧
    (∃ s, Covers3 i j k 2 s ∧ cost3 i j k s = 6*P+3) ∧
    (∀ d s, Covers3 i j k d s → (6*P+3)*d ≤ 2*cost3 i j k s) ∧
    (∃ s, Complete3 i j k s ∧ cost3 i j k s=3*P+2) ∧
    (∀ s, Complete3 i j k s → 3*P+2 ≤ cost3 i j k s) := by
  dsimp only
  have ha := halfCover (by omega : 4≤2*p) (by omega : 4≤2*q) (by omega : 4≤2*r)
  have hb := packHalf p q r hp hq hr
  have sz := halfSize p q r
  refine ⟨packThree p q r hp hq hr,?_,hb,?_,⟨_,ha,sz⟩,?_,theta_cf p q r hp hq hr⟩
  · intro n u
    have := weak3 u ha
    omega
  · intro d n u
    rw [Nat.mul_comm 2,←sz]
    exact weak3 u ha
  · intro d s z
    rw [Nat.mul_comm 2]
    exact weak3 hb z

theorem packTwo (p q : Nat) :
    Pack2 (2*p+1) (2*q+1) 1 (3*(p+q)+5) := by
  let i := 2*p+1
  let j := 2*q+1
  have u (z : Nat) (hz : 0<z) (x : Nat) (hx : x≤1) : Fit z (basic z x x) := baseFit hz hx hx
  have e : Row2 i j (diff2 ⟨basic i 1 1,basic j 1 1⟩ ⟨basic i 0 0,basic j 0 0⟩) := by
    refine ⟨_,_,⟨u i (by omega) 1 (by decide),u j (by omega) 1 (by decide),rfl,rfl,rfl,rfl⟩,
      ⟨u i (by omega) 0 (by decide),u j (by omega) 0 (by decide),rfl,rfl,rfl,rfl⟩,?_,rfl⟩
    intro d
    have := d.1.1
    simp [basic] at this
  have h := liftTwo (by omega) (by omega) (bands i 0 (p+1) (by omega)) (bands j 0 (q+1) (by omega))
  rw [show 3*(p+q)+5=i+(p+1)+(j+(q+1))+1 by omega]
  refine ⟨_,.pair h (.leaf e),?_,?_⟩
  all_goals simp [Cap,join2,band,railBand,rungBand,diff2,minus,basic,plus,ZeroP] <;> grind

theorem zeroK {s x y : Nat} (h : s*(x-y)=0) (b : y≤1) : K s x y := by
  intro a e
  by_cases q : y=0
  · simp [e,q] at h; omega
  · omega
theorem zeroKeep {n : Nat} {s m l : B} (hn : 0<n) (v : Fit n l)
    (z : value n s (minus m l)=0) : Keep n s m l := by
  unfold value at z
  constructor
  · intro i hi
    have u := atMost (fun j => s.x j*(minus m l).x j + s.y j*(minus m l).y j) hi
    have := gapEq v i hi
    simp only [minus] at u z
    exact ⟨zeroK (by omega) (by omega),zeroK (by omega) (by omega)⟩
  · intro i hi
    have u := atMost (fun j => s.v j*(minus m l).v j) (by omega : i<n+1)
    have := (rungSpec hn v i hi).1
    simp only [minus] at u z
    exact zeroK (by omega) (by omega)

theorem toCover2 {i j : Nat} (hi : 0<i) (hj : 0<j) {s : Duo}
    (h : Complete2 i j s) : Covers2 i j 1 s := by
  rintro _ ⟨a,b,f,g,d,rfl⟩
  apply Classical.byContradiction
  intro z
  apply d
  apply h a b f g
  simp only [val2,diff2] at z
  refine ⟨zeroKeep hi g.1 (by omega),zeroKeep hj g.2.1 (by omega),?_⟩
  have := g.1.1
  have := g.1.2.2
  simp only [ve,minus] at z
  exact ⟨⟨zeroK (by omega) (by omega),zeroK (by omega) (by omega),zeroK (by omega) (by omega)⟩,
    zeroK (by omega) (by omega)⟩

theorem double_main (p q : Nat) (hp : 3≤p) (hq : 3≤q) :
    let i := 2*p-1
    let j := 2*q-1
    let N := 3*(p+q)-1
    Pack2 i j 1 N ∧ (∀ c n, Pack2 i j c n → n≤N*c) ∧
    (∃ s, Complete2 i j s ∧ cost2 i j s=N) ∧
    (∀ s, Complete2 i j s → N ≤ cost2 i j s) ∧
    (∀ d s, Covers2 i j d s → N*d ≤ cost2 i j s) := by
  dsimp only
  have u := double_cf p q hp hq
  have v : Pack2 (2*p-1) (2*q-1) 1 (3*(p+q)-1) := by
    have z := packTwo (p-1) (q-1)
    rwa [show 2*(p-1)+1=2*p-1 by omega,show 2*(q-1)+1=2*q-1 by omega,
      show 3*(p-1+(q-1))+5=3*(p+q)-1 by omega] at z
  refine ⟨v,?_,u.1,u.2,?_⟩
  · intro c n w
    obtain ⟨s,f,e⟩ := u.1
    have := weak2 w (toCover2 (by omega) (by omega) f)
    simpa only [Nat.mul_one,e] using this
  · intro d s h
    simpa using weak2 v h
end Ladder

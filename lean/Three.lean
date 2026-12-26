import Core
namespace Ladder
open Theta
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
structure Tri where
  u : B
  v : B
  w : B

def ED (a b : Port) := a.c=b.d
def Pole (a b c : Port) := a.p+b.p+c.p=1 ∧ a.q+b.q+c.q=1
def PM3 (i j k : Nat) (m : Tri) :=
  Fit i m.u ∧ Fit j m.v ∧ Fit k m.w ∧
  ED m.u.a m.v.a ∧ ED m.v.a m.w.a ∧ ED m.w.a m.u.a ∧
  Pole m.u.a m.v.a m.w.a

def Ext (s m l : B) := K s.a.p m.a.p l.a.p ∧ K s.a.c m.a.c l.a.c ∧ K s.a.q m.a.q l.a.q
def outside (s : B) := s.a.p+s.a.c+s.a.q

def Keep3 (i j k : Nat) (s m l : Tri) := Keep i s.u m.u l.u ∧ Keep j s.v m.v l.v ∧
  Keep k s.w m.w l.w ∧ Ext s.u m.u l.u ∧ Ext s.v m.v l.v ∧ Ext s.w m.w l.w
def Same3 (i j k : Nat) (m l : Tri) :=
  Same i m.u l.u ∧ Same j m.v l.v ∧ Same k m.w l.w
def Complete3 (i j k : Nat) (s : Tri) :=
  ∀ m l, PM3 i j k m → PM3 i j k l → Keep3 i j k s m l → Same3 i j k m l
def cost3 (i j k : Nat) (s : Tri) :=
  slots i s.u + slots j s.v + slots k s.w + outside s.u + outside s.v + outside s.w

variable {i j k : Nat} {m l s : Tri}

theorem balFit {b : B} (hn : 0<i) (h : Fit i b) : b.a.p + b.a.d=b.a.c+b.a.q := by
  have a := valid hn h
  simp [Valid] at a
  omega

def bdry (hi : 0<i) (hj : 0<j) (hk : 0<k) (h : PM3 i j k m) : Boundary :=
  ⟨m.u.a,m.v.a,m.w.a,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,
    balFit hi h.1,balFit hj h.2.1,balFit hk h.2.2.1⟩

def pick3 (i j k : Nat) : Tri := ⟨mark i true,mark j true,mark k false⟩
theorem upper3 (hi : 4≤i) (hj : 4≤j) (hk : 4≤k)
    (ei : i%2=0) (ej : j%2=0) (ek : k%2=0) :
    Complete3 i j k (pick3 i j k) := by
  intro a b f g h
  obtain ⟨u,hu⟩ := keepT hi ei f.1 g.1 true h.1
  obtain ⟨v,hv⟩ := keepT hj ej f.2.1 g.2.1 true h.2.1
  obtain ⟨w,hw⟩ := keepT hk ek f.2.2.1 g.2.2.1 false h.2.2.1
  have z : bdry (by omega) (by omega) (by omega) f =
      bdry (by omega) (by omega) (by omega) g := boundary_unique u v w
  exact ⟨hu (congrArg Boundary.a z),hv (congrArg Boundary.b z),hw (congrArg Boundary.c z)⟩

theorem unchanged (s m : B) (n : Nat) : Keep n s m m := by simp [Keep]
theorem unchangedE (s m : B) : Ext s m m := by simp [Ext,K]

theorem diffFlip (a : Nat) (h : a<i) :
    ¬Same i (flip a) (basic i 0 0) ∧ ¬Same i (basic i 0 0) (flip a) := by
  constructor <;> intro q <;> have := (q.2.1 a h).1 <;> simp [flip,basic] at this

theorem sqFirst (hi : 0<i) (hj : 0<j) (hk : 0<k) (h : Complete3 i j k s) :
    Sq i s.u := by
  apply sqForce
  intro a ha
  let v := basic j 1 0
  let w := basic k 0 1
  have hv : Fit j v := baseFit hj (by decide) (by decide)
  have hw : Fit k w := baseFit hk (by decide) (by decide)
  have f : PM3 i j k ⟨flip a,v,w⟩ := ⟨flipFit ha,hv,hw,rfl,rfl,rfl,rfl,rfl⟩
  have g : PM3 i j k ⟨basic i 0 0,v,w⟩ :=
    ⟨baseFit hi (by decide) (by decide),hv,hw,rfl,rfl,rfl,rfl,rfl⟩
  constructor
  · intro b
    exact (diffFlip a ha).1 (h _ _ f g
      ⟨b,unchanged _ _ _,unchanged _ _ _,unchangedE s.u (flip a),unchangedE _ _,unchangedE _ _⟩).1
  · intro b
    exact (diffFlip a ha).2 (h _ _ g f
      ⟨b,unchanged _ _ _,unchanged _ _ _,unchangedE s.u (flip a),unchangedE _ _,unchangedE _ _⟩).1

def rot (s : Tri) : Tri := ⟨s.v,s.w,s.u⟩
theorem cycle3 (h : Complete3 i j k s) : Complete3 j k i (rot s) := by
  intro a b f g m
  have aux : ∀ z, PM3 j k i z → PM3 i j k (rot (rot z)) := by
    rintro z ⟨x,y,w,xy,yw,wx,h1,h2⟩
    exact ⟨w,x,y,wx,xy,yw,by dsimp [rot]; omega,by dsimp [rot]; omega⟩
  obtain ⟨q,r,t,v,w,z⟩ := m
  obtain ⟨x,y,j⟩ := h _ _ (aux a f) (aux b g) ⟨t,q,r,z,v,w⟩
  exact ⟨y,j,x⟩

def path (i j k : Nat) : Tri := ⟨basic i 1 0,basic j 0 1,basic k 0 0⟩
theorem pathPM (hi : 0<i) (hj : 0<j) (hk : 0<k) :
    PM3 i j k (path i j k) := by
  exact ⟨baseFit hi (by decide) (by decide),baseFit hj (by decide) (by decide),
      baseFit hk (by decide) (by decide),rfl,rfl,rfl,rfl,rfl⟩

theorem pathHit (hi : 0<i) (hj : 0<j) (hk : 0<k) (h : Complete3 i j k s) :
    0 < s.u.a.p+s.u.a.c+s.v.a.q+s.v.v 0+s.w.v k := by
  apply Classical.byContradiction
  intro no
  let t : Tri := ⟨basic i 0 0,basic j 1 0,basic k 0 1⟩
  have ht : PM3 i j k t := ⟨baseFit hi (by decide) (by decide),baseFit hj (by decide) (by decide),
    baseFit hk (by decide) (by decide),rfl,rfl,rfl,rfl,rfl⟩
  have q : Keep3 i j k s (path i j k) t := by
    simp [Keep3,Keep,Ext,K,basic,path,t]
    grind
  have r := (h _ _ (pathPM hi hj hk) ht q).1.1
  simp [path,basic,t] at r

theorem lower3 (p q r : Nat) (hp : 2≤p) (hq : 2≤q) (hr : 2≤r)
    (h : Complete3 (2*p) (2*q) (2*r) s) : 3*(p+q+r)+2 ≤ cost3 (2*p) (2*q) (2*r) s := by
  have localBound {i j k : Nat} {s : Tri} (hi : 2≤i) (hj : 2≤j) (hk : 2≤k)
      (f : Complete3 (2*i) (2*j) (2*k) s) :=
    And.intro (sqT i s.u (sqFirst (by omega) (by omega) (by omega) f))
      (pathHit (by omega) (by omega) (by omega) f)
  have a := localBound hp hq hr h
  have b := localBound hq hr hp (cycle3 h)
  have c := localBound hr hp hq (cycle3 (cycle3 h))
  dsimp [rot] at b c
  unfold cost3 outside
  omega

theorem theta_cf (p q r : Nat) (hp : 2≤p) (hq : 2≤q) (hr : 2≤r) :
    let i := 2*p
    let j := 2*q
    let k := 2*r
    (∃ s, Complete3 i j k s ∧ cost3 i j k s=3*(p+q+r)+2) ∧
      ∀ s, Complete3 i j k s → 3*(p+q+r)+2 ≤ cost3 i j k s := by
  refine ⟨⟨pick3 _ _ _,upper3 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega),?_⟩,fun _ h => lower3 p q r hp hq hr h⟩
  simp only [cost3,pick3,sizeT]
  simp [outside,mark,ZeroP]
  omega
end Ladder

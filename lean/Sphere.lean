import Std
namespace Surface
/- A combinatorial sphere certificate by edge subdivisions. A facet
is an unordered triangle represented by three entries. The two seeds
below list the faces of the tetrahedron and the octahedron respectively.
The subdivision rule acts on a consecutive pair in a list context. -/
inductive V where
 | top (i : Nat)
 | bot (i : Nat)
 | sq (i z : Nat)
 deriving DecidableEq
open V
abbrev Facet := V × V × V
def pair (i : Nat) (a b : V) : List Facet :=
  [(top i,a,b),(bot i,a,b)]
def chain (i : Nat) (a : V) : Nat → V → List Facet
 | 0, b => pair i a b
 | n+1, b => chain i a n (sq i n) ++ pair i (sq i n) b
def poles : List Facet := [(top 0,top 1,top 2),(bot 0,bot 1,bot 2)]
def theta (i j k : Nat) :=
  chain 0 (top 1) i (bot 2) ++ (chain 1 (top 2) j (bot 0) ++ (chain 2 (top 0) k (bot 1) ++ poles))
def double (i j : Nat) := chain 0 (top 1) i (bot 1) ++ chain 1 (top 0) j (bot 0)
def clean (v : V) (L : List Facet) :=
  ∀ f ∈ L, v≠f.1 ∧ v≠f.2.1 ∧ v≠f.2.2
inductive Built : List Facet → Prop
 | tetra : Built (double 0 0)
 | octa : Built (theta 0 0 0)
 | split {l r : List Facet} {i : Nat} {a b w : V} :
    Built (l ++ (pair i a b ++ r)) →
    clean w (l ++ (pair i a b ++ r)) →
    Built (l ++ (pair i a w ++ (pair i w b ++ r)))

@[simp]
theorem cleanAppend (v : V) (l r : List Facet) :
    clean v (l++r) ↔ clean v l ∧ clean v r := by
  simp [clean]; grind
@[simp]
theorem cleanPair (i z j : Nat) (a b : V) : clean (sq i z) (pair j a b) ↔
    sq i z ≠ a ∧ sq i z ≠ b := by
  simp [clean,pair]
theorem cleanChain (i z j n : Nat) (a b : V) (h : i≠j) (u : sq i z≠a) (v : sq i z≠b) :
    clean (sq i z) (chain j a n b) := by
  induction n generalizing b with
  | zero => simp [chain,u,v]
  | succ n ih =>
    rw [chain,cleanAppend,cleanPair]
    exact ⟨ih _ (by simp [h]),by simp [h],v⟩
theorem grow {l r : List Facet} {i : Nat} {a b : V} (n : Nat)
    (h : Built (l ++ (pair i a b ++ r)))
    (f : ∀ z, z<n → clean (sq i z) (l ++ (pair i a b ++ r))) :
    Built (l ++ (chain i a n b ++ r)) := by
  induction n generalizing b r with
  | zero => exact h
  | succ n ih =>
    rw [chain,List.append_assoc]
    apply ih (Built.split h (f n (by omega)))
    intro z hz
    have := f z (by omega)
    simp only [cleanAppend,cleanPair] at this ⊢
    exact ⟨this.1,⟨this.2.1.1,by simp [show z≠n by omega]⟩,
        ⟨by simp [show z≠n by omega],this.2.1.2⟩,this.2.2⟩

theorem doubleBuilt (i j : Nat) : Built (double i j) := by
  have A := grow (l:=[]) (r:=pair 1 (top 0) (bot 0)) (i:=0) (a:=top 1) (b:=bot 1)
      i Built.tetra (by intros; simp)
  have B := grow (l:=chain 0 (top 1) i (bot 1)) (r:=[]) (i:=1) (a:=top 0) (b:=bot 0)
    j (by simpa using A) (by
      intro z _
      simpa using cleanChain 1 z 0 i (top 1) (bot 1) (by decide) (by simp) (by simp))
  simpa [double] using B

theorem thetaBuilt (i j k : Nat) : Built (theta i j k) := by
  have H : ∀ i z, clean (sq i z) poles := by intros; simp [clean,poles]
  have A := grow (l:=[]) (r:=pair 1 (top 2) (bot 0) ++ (pair 2 (top 0) (bot 1) ++ poles))
    (i:=0) (a:=top 1) (b:=bot 2) i Built.octa (by intros; simp [H])
  have B := grow (l:=chain 0 (top 1) i (bot 2)) (r:=pair 2 (top 0) (bot 1) ++ poles)
    (i:=1) (a:=top 2) (b:=bot 0) j (by simpa using A) (by
       intro z _
       simpa [H] using cleanChain 1 z 0 i (top 1) (bot 2) (by decide) (by simp) (by simp))
  have C := grow (l:=chain 0 (top 1) i (bot 2) ++ chain 1 (top 2) j (bot 0)) (r:=poles)
    (i:=2) (a:=top 0) (b:=bot 1) k (by simpa using B) (by
      intro z _
      simp [H,cleanChain 2 z 0 i (top 1) (bot 2) (by decide) (by simp) (by simp),
        cleanChain 2 z 1 j (top 2) (bot 0) (by decide) (by simp) (by simp)])
  simpa [theta] using C

theorem chainLen (i n : Nat) (a b : V) : (chain i a n b).length=2*(n+1) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp [chain,ih,pair]; omega
theorem thetaOrder (p q r : Nat) : (theta (2*p) (2*q) (2*r)).length=4*(p+q+r)+8 := by
  simp [theta,chainLen,poles]; omega
theorem doubleOrder (p q : Nat) (hp : 3≤p) (hq : 3≤q) :
    (double (2*p-1) (2*q-1)).length=4*(p+q) := by
  simp [double,chainLen]; omega

def val (w : V) : List Facet → Nat
 | [] => 0
 | (a,b,c)::l => (if w=a then 1 else 0)+(if w=b then 1 else 0)+(if w=c then 1 else 0)+val w l
theorem vadd (w : V) (l r : List Facet) : val w (l++r)=val w l+val w r := by
  induction l with
  | nil => simp [val]
  | cons f l ih => rcases f with ⟨_,_,_⟩; simp [val,ih,Nat.add_assoc]
def ind (w v : V) := if w=v then 1 else 0
def side (w : V) (i : Nat) := ind w (top i)+ind w (bot i)
def bonus (w : V) (i n : Nat) := match w with
  | sq j z => if i=j ∧ z<n then 4 else 0
  | _ => 0
theorem vpair (w : V) (i : Nat) (a b : V) :
    val w (pair i a b)=side w i+2*ind w a+2*ind w b := by
  simp [val,pair,side,ind]; omega
theorem vchain (w : V) (i n : Nat) (a b : V) :
    val w (chain i a n b)=(n+1)*side w i+2*ind w a+2*ind w b+bonus w i n := by
  induction n generalizing b with
  | zero =>
    have z : bonus w i 0=0 := by cases w <;> simp [bonus]
    simp [chain,vpair,z]
  | succ n ih =>
    have q : bonus w i (n+1)=bonus w i n+4*ind w (sq i n) := by
      cases w <;> simp [bonus,ind] <;> grind
    rw [chain,vadd,ih,vpair,q,Nat.succ_mul (n+1)]
    omega

theorem thetaLong (i j k : Nat) :
    let G := theta i j k
    val (top 0) G=i+4 ∧ val (bot 0) G=i+4 ∧
    val (top 1) G=j+4 ∧ val (bot 1) G=j+4 ∧
    val (top 2) G=k+4 ∧ val (bot 2) G=k+4 := by
  simp [theta,vadd,vchain,poles,val,side,ind,bonus]; omega
theorem doubleLong (i j : Nat) :
    let G := double i j
    val (top 0) G=i+3 ∧ val (bot 0) G=i+3 ∧
    val (top 1) G=j+3 ∧ val (bot 1) G=j+3 := by
  simp [double,vadd,vchain,side,ind,bonus]; omega
theorem thetaSq (i j k z : Nat) :
    let G := theta i j k
    (z<i → val (sq 0 z) G=4) ∧ (z<j → val (sq 1 z) G=4) ∧ (z<k → val (sq 2 z) G=4) := by
  simp [theta,vadd,vchain,poles,val,side,ind,bonus]
theorem doubleSq (i j z : Nat) :
    let G := double i j
    (z<i → val (sq 0 z) G=4) ∧ (z<j → val (sq 1 z) G=4) := by
  simp [double,vadd,vchain,side,ind,bonus]
end Surface

import Channels
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

/-! One state for each named configuration, one intermediate state
holding an action, and one accepting state. No anonymous counts are
stored. The two-step simulation alternates node and movement capacities. -/
noncomputable section
open scoped Classical
namespace Cutoff.Network.Program

abbrev Phase (Y A : Type) := Option (Y ⊕ (Y × A))

variable {S Y A T : Type} (P : Program S Y A)

def hop (a : A) (u v : Option S) : Prop :=
  ∃ i j, u = some i ∧ v = some j ∧ P.move a i j

def exitTo (U : Set S) (u v : Option S) : Prop :=
  ∃ i ∈ U, u = some i ∧ v = none

inductive Label : Phase Y A → MatrixCap (Option S) → Phase Y A → Prop
  | enter {p D L a} (h : P.allowed p D L a) (sep : Disjoint D L) :
      Label (some (.inl p)) (diagonal D L) (some (.inr (p,a)))
  | move {p a q} (h : P.named a p q) :
      Label (some (.inr (p,a))) (permit (P.hop a)) (some (.inl q))
  | finish {p U} (h : P.goal p U) :
      Label (some (.inl p)) (permit (exitTo U)) none

def machine (p : Y) : Machine (Phase Y A) (Option S) where
  initial := some (.inl p)
  final := fun i => i=none
  move := P.Label
  unit := by
    intro i m j h x y k q
    cases h with
    | enter =>
      unfold diagonal at q
      split at q
      · contradiction
      · split at q <;> cases q <;> decide
    | move => unfold permit at q;split at q <;> cases q;decide
    | finish => unfold permit at q;split at q <;> cases q;decide

variable [Fintype T] {H : ℕ} {p : Y} {x : T → S}

theorem encode (base : Y) (h : P.Play T H p x) :
    (P.machine base).Travel T H none (some (.inl p)) (mark x) := by
  induction h with
  | @stop p x last =>
    refine .step (Label.finish last) ?_ (.done rfl)
    apply (permit_iff _ _ _).mpr
    exact fun t => ⟨x t,⟨t,rfl⟩,rfl,rfl⟩
  | @step p x D L a q y ok sep sites cap main move _ ih =>
    refine .step (Label.enter ok sep) ((diagonal_iff D L sep x _).mpr ⟨rfl,sites,cap⟩)
      (.step (Label.move main) ?_ ih)
    apply (permit_iff _ _ _).mpr
    exact fun t => ⟨x t,y t,rfl,rfl,move t⟩

def Means (H : ℕ) : Phase Y A → (T → Option S) → Prop
  | none, _ => True
  | some (.inl p), u => ∀ x, u = mark x → P.Play T H p x
  | some (.inr (p,a)), u => ∀ x, u = mark x →
     ∃ q y, P.named a p q ∧ (∀ t, P.move a (x t) (y t)) ∧ P.Play T H q y

lemma decode_at {base : Y} {r : Phase Y A} {y : T → Option S}
    (down : P.Down) (trip : (P.machine base).Travel T H none r y) : P.Means H r y := by
  induction trip with
  | @done p h =>
    change p=none at h
    subst p;trivial
  | @step p x m q y h load _ ih =>
    change P.Label p m q at h
    cases h with
    | @enter p D L a ok sep =>
      intro f hx
      subst x
      obtain ⟨e,scope,cap⟩ := (diagonal_iff D L sep f y).mp load
      obtain ⟨r,g,rn,rg,tail⟩ := ih f e
      exact .step ok sep scope cap rn rg tail
    | @move p a q main =>
      intro f hx
      subst x
      have k := (permit_iff _ _ _).mp load
      have good (t : T) : ∃ z, y t=some z ∧ P.move a (f t) z := by
        obtain ⟨i,j,hi,hj,e⟩ := k t
        have eq : f t=i := Option.some.inj hi
        exact ⟨j,hj,eq.symm ▸ e⟩
      choose g pos mv using good
      exact ⟨q,g,main,mv,ih g (funext pos)⟩
    | @finish p U last =>
      intro f hx
      subst x
      apply Play.stop
      apply down p _ _ _ last
      rintro _ ⟨t,rfl⟩
      obtain ⟨i,inU,u,_⟩ := (permit_iff _ _ _).mp load t
      exact (show f t = i from Option.some.inj u).symm ▸ inU

theorem decode (down : P.Down)
    (trip : (P.machine p).Travel T H none (P.machine p).initial (mark x)) : P.Play T H p x :=
  P.decode_at down trip x rfl

end Cutoff.Network.Program
end
#print axioms Cutoff.Network.Program.encode
#print axioms Cutoff.Network.Program.decode


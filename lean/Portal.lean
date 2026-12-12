import Letters
import Arena
import Program

noncomputable section
open scoped Classical
open Finset
namespace Cutoff

namespace Levels
open Recovery Packing

variable {P T S A : Type}

def num [Fintype S] (U : Set S) := U.toFinset.card
lemma strict_num [Fintype S] {U V : Set S} (h : U ⊂ V) : num U < num V :=
  card_lt_card (Set.toFinset_ssubset_toFinset.mpr h)

/-- At depth d, safety must leave at least d sites unavailable
to the anonymous population. This abstracts disjoint named groups. -/
structure Stage [Fintype P] [Fintype S] (s d : ℕ) (g h : Aim (P → S) S) : Prop where
  gd : Down g
  sd : Down h
  names : Fintype.card P ≤ s*d
  room : ∀ p U, h p U → num U + d ≤ s

abbrev Rule (A S : Type) := A → S → S → Prop
abbrev State (P T S : Type) := (P → S) × (T → S)

def atState [Fintype T] (g : Aim (P → S) S) (z : State P T S) :=
  g z.1 (sites univ z.2)

def game [Fintype T] (r : Rule A S) (h : Aim (P → S) S) :
    Game (State P T S) A where
  safe := atState h
  edge z a z' := legal (r a) z.1 z'.1 ∧ legal (r a) z.2 z'.2

def ok [Fintype T] (s : ℕ) (b : Good (P → S) S) (j : ℕ) (z : State P T S) :=
  j ≤ s ∧ witness b j z.1 z.2

def relabel {U : Type} (p : P ⊕ U → S) : P → S := fun i => p (.inl i)

def place (o : S) (Q : Finset T) (p : P ⊕ ↥Q → S) : T → S :=
  fun t => if h : t ∈ Q then p (.inr ⟨t,h⟩) else o

def plus (o : S) (Q : Finset T) (g : Aim (P → S) S)
    (b : Good (P → S) S) : Aim (P ⊕ ↥Q → S) S :=
  fun p => child g b Q (relabel p) (place o Q p)

def guarded (o : S) (Q : Finset T) (h : Aim (P → S) S) : Aim (P ⊕ ↥Q → S) S :=
  fun p U => h (relabel p) (sites Q (place o Q p) ∪ U) ∧ Disjoint (sites Q (place o Q p)) U

theorem promote [Fintype P] [Fintype S] {s d : ℕ} {g h : Aim (P → S) S}
    (a : Stage s d g h) (b : Good (P → S) S) (o : S) (Q : Finset T)
    (live : 0 < Q.card) (small : Q.card ≤ s) :
    Stage s (d+1) (plus o Q g b) (guarded o Q h) := by
  constructor
  · intro p U V sub t
    exact downward a.gd b Q (place o Q p) (relabel p) U V sub t
  · rintro p U V sub ⟨safe,isol⟩
    exact ⟨a.sd _ _ _ (Set.union_subset_union_right _ sub) safe,isol.mono_right sub⟩
  · rw [Fintype.card_sum,Fintype.card_coe,Nat.mul_succ]
    exact Nat.add_le_add a.names small
  · rintro p U ⟨safe,isol⟩
    obtain ⟨t,q⟩ := Finset.card_pos.mp live
    let V := sites Q (place o Q p)
    have more : U ⊂ V ∪ U :=
      (Set.ssubset_iff_of_subset Set.subset_union_right).mpr
        ⟨place o Q p t,Or.inl ⟨t,q,rfl⟩,Set.disjoint_left.mp isol ⟨t,q,rfl⟩⟩
    have big := strict_num more
    have fit : num (V ∪ U) + d ≤ s := a.room _ _ safe
    omega

variable (Q : Finset T)

abbrev Rest := {t // t ∉ Q}

def mark (p : P → S) (x : T → S) : P ⊕ ↥Q → S := Sum.elim p (fun u => x u.val)
def kept (x : T → S) : Rest Q → S := fun t => x t.val

def erase (z : State (P ⊕ ↥Q) (Rest Q) S) : State P T S :=
  (relabel z.1,fun t => if h : t ∈ Q then z.1 (.inr ⟨t,h⟩) else z.2 ⟨t,h⟩)

lemma undo (p : P → S) (x : T → S) : erase Q (mark Q p x,kept Q x) = (p,x) := by
  apply Prod.ext
  · rfl
  · funext t
    simp [erase,mark,kept]

lemma undo' (z : State (P ⊕ ↥Q) (Rest Q) S) :
    (mark Q (erase Q z).1 (erase Q z).2,kept Q (erase Q z).2) = z := by
  apply Prod.ext
  · funext u
    cases u with
    | inl => rfl
    | inr v => simp [mark,erase]
  · funext v
    simp [kept,erase,v.property]

variable [Fintype T]
lemma erase_sites (o : S) (z : State (P ⊕ ↥Q) (Rest Q) S) :
    sites univ (erase Q z).2 = sites Q (place o Q z.1) ∪ sites univ z.2 := by
  ext a
  constructor
  · rintro ⟨t,_,rfl⟩
    by_cases q : t ∈ Q
    · exact Or.inl ⟨t,q,by simp [place,erase,q]⟩
    · exact Or.inr ⟨⟨t,q⟩,mem_univ _,by simp [erase,q]⟩
  · rintro (⟨t,q,rfl⟩|⟨t,_,rfl⟩)
    · exact ⟨t,mem_univ _,by simp [place,erase,q]⟩
    · exact ⟨t.val,mem_univ _,by simp [erase,t.property]⟩

theorem projection (r : Rule A S) (o : S) (h : Aim (P → S) S) :
    Game.Projects (game r (guarded o Q h)) (game r h) (erase Q (P:=P)) := by
  constructor
  · intro z hz
    change h (relabel z.1) (sites univ (erase Q z).2)
    rw [erase_sites Q o]
    exact hz.1
  · rintro y a z ⟨hp,hx⟩
    refine ⟨fun t => hp (.inl t),?_⟩
    intro t
    by_cases l : t ∈ Q
    · simpa [erase,l] using hp (.inr ⟨t,l⟩)
    · simpa [erase,l] using hx ⟨t,l⟩
  · rintro y a ⟨p,x⟩ ⟨hp,hx⟩
    refine ⟨(mark Q p x,kept Q x),⟨?_,?_⟩,undo Q p x⟩
    · rintro (u|t)
      · exact hp u
      · simpa [erase,mark,t.property] using hx t.val
    · intro t
      simpa [erase,kept,t.property] using hx t.val


/-- Forgetting the newly marked names at the target yields either an
old target or strictly fewer exceptional labels in a good pattern. -/
theorem endpoint {s : ℕ} (small : Q.card ≤ s)
    (o : S) (g : Aim (P → S) S) (b : Good (P → S) S)
    (z : State (P ⊕ ↥Q) (Rest Q) S)
    (done : atState (plus o Q g b) z) :
    Game.earlier (atState g) (ok s b) Q.card (erase Q z) := by
  rcases done with last|⟨D,sub,drop,h⟩
  · left
    unfold atState
    rw [erase_sites Q o]
    exact last
  right
  let J := Q.filter (fun t => place o Q z.1 t ∉ D)
  have eq : extras D (erase Q z).2 = J := by
    ext t
    unfold extras J
    rw [mem_filter,mem_filter]
    by_cases m : t ∈ Q
    · simp [erase,place,m]
    · have v := sub (show z.2 ⟨t,m⟩ ∈ sites univ z.2 from ⟨⟨t,m⟩,mem_univ _,rfl⟩)
      simp [erase,m,v]
  have tab : hist J (erase Q z).2 = hist J (place o Q z.1) := by
    funext a
    unfold hist
    congr 1
    ext t
    conv_lhs => rw [mem_filter]
    conv_rhs => rw [mem_filter]
    by_cases m : t ∈ Q
    · simp [erase,place,m]
    · simp [J,m]
  refine ⟨J.card,drop,drop.le.trans small,D,by rw [eq],?_⟩
  rw [eq,tab]
  exact h

theorem descend {s : ℕ} (small : Q.card ≤ s) (r : Rule A S)
    (o : S) (g h : Aim (P → S) S) (b : Good (P → S) S)
    (p : P → S) (x : T → S)
    (childWin : (game r (guarded o Q h)).Hits (atState (plus o Q g b))
       (mark Q p x,kept Q x)) :
    (game r h).Hits (Game.earlier (atState g) (ok s b) Q.card) (p,x) := by
  have z := Game.project (projection Q r o h) (endpoint Q small o g b) childWin
  rw [undo] at z
  exact z

end Levels
end Cutoff
end
#print axioms Cutoff.Levels.promote
#print axioms Cutoff.Levels.projection
#print axioms Cutoff.Levels.descend

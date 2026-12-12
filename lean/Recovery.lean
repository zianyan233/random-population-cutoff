import Lucky

noncomputable section
open scoped Classical
open Finset
namespace Cutoff

namespace Dist
variable {Ω C : Type} [Fintype Ω] (D : Dist Ω)

/-- Rearrangement of the finite-horizon continuation bound on a cell. -/
theorem posterior (c : Ω → C) (fail : Ω → Prop) {x : Ω} {B v : ℝ}
    (w : 0 < D.w x) (bp : 0 < B)
    (cheap : ¬D.expensive c fail B (c x))
    (cont : D.prob (fun y => c y=c x) * (1-v) ≤ D.prob (fun y => c y=c x ∧ fail y)) :
    1 - 1/B ≤ v := by
  have p := D.prob_pos (p:=fun y => c y = c x) w rfl
  have r := (mul_le_mul_of_nonneg_right cont bp.le).trans (not_lt.mp cheap)
  apply sub_le_comm.mp
  rw [le_div_iff₀ bp]
  apply le_of_mul_le_mul_left _ p
  rw [mul_one,←mul_assoc]
  exact r
end Dist

namespace Recovery
variable {T S P : Type} [Fintype T]

def sites (Q : Finset T) (x : T → S) : Set S := {a | ∃ t ∈ Q, x t = a}
def hist (Q : Finset T) (x : T → S) (a : S) := #(Q.filter fun t => x t = a)
def trial (B : ℕ) (D : Set S) (y : S → ℕ) (a : S) := if a ∈ D then B else y a

lemma fewer (Q : Finset T) (x : T → S) (a : S) : hist Q x a ≤ pop x a :=
  card_le_card (filter_subset_filter _ (subset_univ _))

omit [Fintype T] in
lemma sites_mono {Q V : Finset T} (x : T → S) (sub : V ⊆ Q) : sites V x ⊆ sites Q x :=
  fun _ ⟨t,h,e⟩ => ⟨t,sub h,e⟩

abbrev Aim (P S : Type) := P → Set S → Prop
abbrev Good (P S : Type) := P → Set S → (S → ℕ) → Prop
abbrev Value (P S : Type) := P → (S → ℕ) → ℝ
def Down (g : Aim P S) := ∀ p U V, U ⊆ V → g p V → g p U

/-- The child objective sees only old named positions, the new group's positions
and the support U of its anonymous population. -/
def child (goal : Aim P S) (good : Good P S) (Q : Finset T)
    (p : P) (x : T → S) (U : Set S) :=
  goal p (sites Q x ∪ U) ∨
    ∃ D : Set S, U ⊆ D ∧
      (Q.filter fun t => x t ∉ D).card < Q.card ∧
      good p D (hist (Q.filter fun t => x t ∉ D) x)

omit [Fintype T] in
theorem downward {goal : Aim P S} (down : Down goal) (good : Good P S)
    (Q : Finset T) (x : T → S) :
    Down (fun p U => child goal good Q p x U) := by
  rintro p U V h (a|⟨D,v,b,c⟩)
  · exact Or.inl (down _ _ _ (Set.union_subset_union_right _ h) a)
  · exact Or.inr ⟨D,h.trans v,b,c⟩

/-- A successful history of the parent, stopping at or before H. -/
def reaches (goal safe : Aim P S) {H : ℕ} (x : History H T S P) :=
  ∃ i ≤ H, goal (named x i) (sites univ (obs x i)) ∧
    ∀ j < i, safe (named x j) (sites univ (obs x j))

/-- Reaching the child target under old seclusion and separation of Q. -/
def recovers (goal safe : Aim P S) (good : Good P S)
    (Q V : Finset T) {H : ℕ} (x : History H T S P) :=
  ∃ i ≤ H, child goal good Q (named x i) (obs x i) (sites V (obs x i)) ∧
    ∀ j < i, safe (named x j) (sites Q (obs x j) ∪ sites V (obs x j)) ∧
      Disjoint (sites Q (obs x j)) (sites V (obs x j))

variable {H : ℕ} (goal safe : Aim P S) (B : ℕ) (Q : Finset T)

def halt (x : History H T S P) : ℕ :=
  Nat.find (p:=fun i => i=H ∨ goal (named x i) (sites univ (obs x i)) ∨
    ¬safe (named x i) (sites univ (obs x i)) ∨ ∃ t ∈ Q, t ∉ light B (obs x i))
    ⟨H,Or.inl rfl⟩

theorem halt_le (x : History H T S P) : halt goal safe B Q x ≤ H :=
  Nat.find_min' _ (Or.inl rfl)

lemma past (x : History H T S P) {i : ℕ} (hi : i < halt goal safe B Q x) :
    safe (named x i) (sites univ (obs x i)) ∧
      ∀ t ∈ Q, t ∈ light B (obs x i) := by
  refine ⟨by by_contra h; exact Nat.find_min _ hi (Or.inr (Or.inr (Or.inl h))),?_⟩
  intro t h
  by_contra e
  exact Nat.find_min _ hi (Or.inr (Or.inr (Or.inr ⟨t,h,e⟩)))

lemma precedes (x : History H T S P) (t : T) (h : t ∈ Q) :
    halt goal safe B Q x ≤ stop B H (obs x) t := by
  by_contra! v
  exact hit (v.trans_le (halt_le _ _ _ _ _)) ((past _ _ _ _ _ v).2 t h)

lemma hit_at (x : History H T S P) (win : reaches goal safe x) :
    let k := halt goal safe B Q x
    goal (named x k) (sites univ (obs x k)) ∨ ∃ t ∈ Q, t ∉ light B (obs x k) := by
  obtain ⟨i,hi,g,h⟩ := win
  let k := halt goal safe B Q x
  have a : k ≤ i := Nat.find_min' _ (Or.inr (Or.inl g))
  by_cases e : k=i
  · exact Or.inl (show goal (named x k) (sites univ (obs x k)) by rw [e]; exact g)
  have b : k < H := lt_of_lt_of_le (lt_of_le_of_ne a e) hi
  have w := Nat.find_spec (p:=fun i => i=H ∨ goal (named x i) (sites univ (obs x i)) ∨
    ¬safe (named x i) (sites univ (obs x i)) ∨ ∃ t ∈ Q, t ∉ light B (obs x i))
    (show ∃ i, _ from ⟨H,Or.inl rfl⟩)
  rcases w with v|v|v|v
  · exact (b.ne v).elim
  · exact Or.inl v
  · exact (v (h k (lt_of_le_of_ne a e))).elim
  · exact Or.inr v


theorem clean {V : Finset T} (gd : Down goal) (sd : Down safe)
    (good : Good P S) (x : History H T S P) (win : reaches goal safe x)
    (miss : ∀ v ∈ V, v ∉ defects B H (obs x) Q (halt goal safe B Q x))
    (delete : let k := halt goal safe B Q x
              ∀ D : Set S, ∀ J : Finset T, J ⊆ Q →
              trial B D (hist J (obs x k)) ≤ pop (obs x k) →
              good (named x k) D (hist J (obs x k))) :
    recovers goal safe good Q V x := by
  let k := halt goal safe B Q x
  have sub (i : ℕ) : sites Q (obs x i) ∪ sites V (obs x i) ⊆ sites univ (obs x i) :=
    Set.union_subset (sites_mono _ (subset_univ _)) (sites_mono _ (subset_univ _))
  refine ⟨k,halt_le _ _ _ _ _,?_,?_⟩
  · rcases hit_at goal safe B Q x win with a|⟨t,h,e⟩
    · exact Or.inl (gd _ _ _ (sub k) a)
    right
    obtain ⟨D,hD⟩ : ∃ D : Set S, ∀ a, a ∈ D ↔ B ≤ pop (obs x k) a :=
      ⟨{a | B ≤ pop (obs x k) a},fun _ => Iff.rfl⟩
    let J := Q.filter (fun t => obs x k t ∉ D)
    have jsub : J ⊆ Q := filter_subset _ _
    refine ⟨D, ?_, ?_,delete D J jsub ?_⟩
    · rintro _ ⟨v,hv,rfl⟩
      by_contra q
      exact miss v hv (mem_union.mpr (Or.inl (mem_light.mpr (lt_of_not_ge (mt (hD _).mpr q)))))
    · apply card_lt_card
      exact ⟨jsub, fun rev => (mem_filter.mp (rev h)).2 ((hD _).mpr (le_of_not_gt (fun l => e (mem_light.mpr l))))⟩
    · intro a
      unfold trial
      split
      · exact (hD _).mp (by assumption)
      · exact fewer J _ a
  · intro j hj
    refine ⟨sd _ _ _ (sub j) (past _ _ _ _ _ hj).1, ?_⟩
    apply Set.disjoint_left.mpr
    rintro _ ⟨t,h,rfl⟩ ⟨v,hv,e⟩
    exact miss v hv (mem_union.mpr (Or.inr (mem_biUnion.mpr
      ⟨t,h,mem_filter.mpr ⟨mem_univ _,j,hj.trans_le (precedes _ _ _ _ _ _ h),e.symm⟩⟩)))

end Recovery
end Cutoff
end
#print axioms Cutoff.Dist.posterior
#print axioms Cutoff.Recovery.downward
#print axioms Cutoff.Recovery.clean

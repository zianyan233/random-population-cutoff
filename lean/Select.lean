import Packing

noncomputable section
open scoped Classical
open Finset
namespace Cutoff

namespace Packing
open Recovery
variable {S T : Type} [Fintype S] [Fintype T] {s B : ℕ}

def dest (r : S → S → Prop) (D : Set S) : Set S := {d | ∃ a ∈ D, r a d}

lemma card_sub (D : Set S) : Fintype.card ↥D ≤ Fintype.card S :=
  Fintype.card_le_of_injective (fun a : ↥D => a.val) Subtype.val_injective

/-- Disjoint reservations: every destination from a heavy origin
gets a private block; every prescribed light origin gets one label. -/
theorem reserve {r : S → S → Prop} {D : Set S} {x : T → S}
    (U : Finset S) (f : S → S)
    (ns : Fintype.card S ≤ s) (sp : 1 ≤ s) (bp : 1 ≤ B)
    (heavy : ∀ a ∈ D, s^2 * B ≤ pop x a)
    (light : ∀ a ∈ U, a ∉ D ∧ a ∈ sites univ x ∧ r a (f a)) :
    (rolls r x).card ≤ s^(2*s) *
      #((rolls r x).filter fun y => trial B (dest r D) (hist U f) ≤ pop y) := by
  let G := dest r D
  let I := ↥U ⊕ ↥G
  have srcs (d : ↥G) : ∃ a : ↥D, r a.val d.val := by
    obtain ⟨a,e,h⟩ := d.property
    exact ⟨⟨a,e⟩,h⟩
  choose a ok using srcs
  have enough (u : ↥D) :
      Nonempty ((↥G × Fin (s*B)) ↪ {t : T // x t = u.val}) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_subtype (fun t => x t = u.val)]
    apply le_trans _ (heavy u.val u.property)
    simpa only [sq,←mul_assoc] using Nat.mul_le_mul_right (s*B) ((card_sub G).trans ns)
  let e (u : ↥D) := Classical.choice (enough u)
  let w (d : ↥G) (i : Fin (s*B)) := (e (a d) (d,i)).val
  have loc (d : ↥G) (i) : x (w d i) = (a d).val := (e (a d) (d,i)).property
  have inj (d d' : ↥G) (i j) (h : w d i = w d' j) : d=d' ∧ i=j := by
    have q : a d=a d' := Subtype.ext <| by rw [←loc d i,←loc d' j,h]
    unfold w at h
    rw [q] at h
    exact Prod.mk.inj ((e (a d')).injective (Subtype.ext h))
  have one (u : ↥U) : ∃ t, x t = u.val := by
    obtain ⟨t,_,h⟩ := (light _ u.property).2.1
    exact ⟨t,h⟩
  choose y ly using one
  have sep (u : ↥U) (d : ↥G) (i) : y u ≠ w d i := by
    intro h
    exact (light _ u.property).1 (by rw [←ly u,h,loc];exact (a d).property)
  let dim := fun (d : ↥G) => univ.image (w d)
  let pool : I → Finset T := Sum.elim (fun u => {y u}) dim
  let src : I → S := Sum.elim Subtype.val (fun d => (a d).val)
  let want : I → S := Sum.elim (fun u => f u.val) Subtype.val
  let quota : I → ℕ := Sum.elim (fun _ => 1) (fun _ => B)
  have unique : ∀ i j t, t ∈ pool i → t ∈ pool j → i=j := by
    rintro (u|d) (v|z) t ht ht' <;> simp only [pool,dim,Sum.elim_inl,Sum.elim_inr,
      mem_singleton,mem_image,mem_univ,true_and] at ht ht'
    · exact congrArg Sum.inl (Subtype.ext (by rw [←ly u,←ly v,←ht,←ht']))
    · obtain ⟨i,f'⟩ := ht'
      exact (sep u z i (ht.symm.trans f'.symm)).elim
    · obtain ⟨i,f'⟩ := ht
      exact (sep v d i (ht'.symm.trans f'.symm)).elim
    · obtain ⟨i,e₁⟩ := ht
      obtain ⟨j,e₂⟩ := ht'
      exact congrArg Sum.inr (inj _ _ i j (e₁.trans e₂.symm)).1
  have located : ∀ i t, t ∈ pool i → x t = src i := by
    rintro (u|d) t ht <;> simp only [pool,dim,Sum.elim_inl,Sum.elim_inr,
      mem_singleton,mem_image,mem_univ,true_and] at ht
    · rw [ht];exact ly u
    · obtain ⟨i,rfl⟩ := ht;exact loc d i
  have moves : ∀ i, r (src i) (want i) := by
    rintro (u|d)
    · exact (light _ u.property).2.2
    · exact ok d
  have large : ∀ i, Fintype.card S * (quota i-1) < (pool i).card := by
    rintro (u|d)
    · simp [pool,quota]
    · have wi : Function.Injective (w d) := fun i j h => (inj d d i j h).2
      simp only [pool,dim,quota,Sum.elim_inr,card_image_of_injective _ wi,card_univ,
        Fintype.card_fin]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ ns)
        (Nat.mul_lt_mul_of_pos_left (by omega) sp)
  let b : Blocks r x I := ⟨pool,unique,src,located,want,moves,quota,large⟩
  apply b.compression.trans
  apply Nat.mul_le_mul
  · apply (Nat.pow_le_pow_left ns _).trans
    apply Nat.pow_le_pow_right sp
    have h := (card_le_univ U).trans ns
    have k := (card_sub G).trans ns
    simp only [I,Fintype.card_sum,Fintype.card_coe]
    omega
  · apply card_le_card
    intro z hz
    obtain ⟨hz,h⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨hz,?_⟩
    intro d
    unfold trial
    split
    · rename_i dmem
      exact (h (Sum.inr ⟨d,dmem⟩)).trans (fewer _ z d)
    · let W := U.filter (fun u => f u=d)
      let keep (u : ↥W) : ↥U := ⟨u.val,(mem_filter.mp u.property).1⟩
      have incl (u : ↥W) : y (keep u) ∈ univ.filter (fun t => z t=d) := by
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        have val : 1 ≤ hist {y (keep u)} z (f (keep u).val) := h (Sum.inl (keep u))
        rw [show f (keep u).val=d from (mem_filter.mp u.property).2] at val
        obtain ⟨t,v⟩ := card_pos.mp val
        obtain ⟨a₁,a₂⟩ := mem_filter.mp v
        rw [mem_singleton.mp a₁] at a₂
        exact a₂
      apply card_le_card_of_injective (f:=fun u : ↥W => ⟨y (keep u),incl u⟩)
      intro u v eq
      have eq' : y (keep u) = y (keep v) := congrArg Subtype.val eq
      exact Subtype.ext ((ly (keep u)).symm.trans ((congrArg x eq').trans (ly (keep v))))


/-- Uniform labelled successor law: after specifying a supported successor
for all named tokens, light movements and simultaneous large-site coverage
still retain a 4/A fraction of the support. -/
theorem prescribe {P : Type} [Fintype P]
    {r : S → S → Prop} {D : Set S} {x : T → S} {p : P → S}
    (U : Finset S) (f : S → S)
    (ns : Fintype.card S ≤ s) (sp : 1 ≤ s) (bp : 1 ≤ B)
    (ps : Fintype.card P ≤ s^2) (heavy : ∀ a ∈ D, s^2 * B ≤ pop x a)
    (light : ∀ a ∈ U, a ∉ D ∧ a ∈ sites univ x ∧ r a (f a)) :
    4 * ((rolls r p).card * (rolls r x).card) ≤ Size.budget s *
      #((rolls r x).filter fun y => trial B (dest r D) (hist U f) ≤ pop y) := by
  have m : (rolls r p).card ≤ s^(s^2) := by
    apply (card_le_univ _).trans
    rw [Fintype.card_fun]
    exact (Nat.pow_le_pow_left ns _).trans (Nat.pow_le_pow_right sp ps)
  apply (Nat.mul_le_mul_left 4 (Nat.mul_le_mul m (reserve U f ns sp bp heavy light))).trans
  rw [←mul_assoc (s^(s^2)),←pow_add,←mul_assoc]
  exact Nat.mul_le_mul_right _ (Size.coverage s)

end Packing
end Cutoff
end
#print axioms Cutoff.Packing.reserve
#print axioms Cutoff.Packing.prescribe

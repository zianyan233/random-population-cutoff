import Transfer
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin

noncomputable section
open scoped Classical
open Finset
namespace Cutoff

namespace Packing
open Recovery
variable {T S I : Type} [Fintype T] [Fintype S] [Fintype I]

def legal (r : S → S → Prop) (x y : T → S) := ∀ t, r (x t) (y t)

def rolls (r : S → S → Prop) (x : T → S) : Finset (T → S) :=
  univ.filter (legal r x)

structure Blocks (r : S → S → Prop) (x : T → S) (I : Type) where
  pool : I → Finset T
  unique : ∀ i j t, t ∈ pool i → t ∈ pool j → i=j
  src : I → S
  located : ∀ i t, t ∈ pool i → x t=src i
  want : I → S
  ok : ∀ i, r (src i) (want i)
  quota : I → ℕ
  large : ∀ i, Fintype.card S * (quota i-1) < (pool i).card

namespace Blocks

variable {r : S → S → Prop} {x : T → S} (b : Blocks r x I)

def hit (y : T → S) := ∀ i, b.quota i ≤ hist (b.pool i) y (b.want i)

omit [Fintype T] [Fintype I] in
/-- A suitable colour is attained often and is therefore a legal output. -/
lemma popular (y : T → S) (h : legal r x y) (i : I) :
    ∃ a, r (b.src i) a ∧ b.quota i ≤ hist (b.pool i) y a := by
  have cnt : ∑ a,hist (b.pool i) y a = (b.pool i).card := by
    simpa [hist] using sum_card_fiberwise_eq_card_filter (b.pool i) univ y
  by_contra! no
  have small (a : S) (_ : a ∈ univ) : hist (b.pool i) y a ≤ b.quota i-1 := by
    by_cases ea : r (b.src i) a
    · exact Nat.le_sub_one_of_lt (no a ea)
    · have e : (b.pool i).filter (fun t => y t = a) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t k
        obtain ⟨m,g⟩ := mem_filter.mp k
        exact ea (by rw [←b.located i t m,←g];exact h t)
      simp [hist,e]
  have d := sum_le_card_nsmul univ _ _ small
  rw [cnt,card_univ,smul_eq_mul] at d
  exact (b.large i).not_ge d

def choose (y : ↥(rolls r x)) (i : I) :=
  Classical.choose (b.popular y.val (mem_filter.mp y.property).2 i)

omit [Fintype I] in
lemma spec (y : ↥(rolls r x)) (i : I) :
    r (b.src i) (b.choose y i) ∧ b.quota i ≤ hist (b.pool i) y.val (b.choose y i) :=
  Classical.choose_spec (b.popular y.val (mem_filter.mp y.property).2 i)

def change (code : I → S) (y : T → S) (t : T) : S :=
  if h : ∃ i, t ∈ b.pool i then
    let i := Classical.choose h
    Equiv.swap (code i) (b.want i) (y t)
  else y t

omit [Fintype T] in
lemma inside (code : I → S) (y : T → S) {t : T} {i : I} (m : t ∈ b.pool i) :
    b.change code y t = Equiv.swap (code i) (b.want i) (y t) := by
  have k : ∃ j, t ∈ b.pool j := ⟨i,m⟩
  simp only [change,dif_pos k,b.unique _ _ _ (Classical.choose_spec k) m]

omit [Fintype T] in
lemma twice (code : I → S) (y : T → S) : b.change code (b.change code y) = y := by
  funext t
  unfold change
  split <;> simp

lemma changed (y : ↥(rolls r x)) :
    b.change (b.choose y) y.val ∈ (rolls r x).filter b.hit := by
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · intro t
    have old := (mem_filter.mp y.property).2 t
    by_cases k : ∃ i, t ∈ b.pool i
    · obtain ⟨i,m⟩ := k
      rw [b.inside _ _ m]
      have loc := b.located _ _ m
      rw [loc] at old ⊢
      rw [Equiv.swap_apply_def]
      split
      · exact b.ok _
      · split
        · exact (b.spec y i).1
        · exact old
    · simpa only [change,dif_neg k] using old
  · intro i
    apply (b.spec y i).2.trans
    apply card_le_card
    intro t h
    obtain ⟨m,e⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨m,by rw [b.inside _ _ m, e,Equiv.swap_apply_left]⟩

theorem compression :
    (rolls r x).card ≤ (Fintype.card S)^(Fintype.card I) *
      ((rolls r x).filter b.hit).card := by
  let f : ↥(rolls r x) → (I → S) × ↥((rolls r x).filter b.hit) :=
    fun y => (b.choose y,⟨_,b.changed y⟩)
  have inj : Function.Injective f := by
    intro y z h
    have eq : b.choose y = b.choose z := congrArg Prod.fst h
    have e : b.change (b.choose y) y.val = b.change (b.choose z) z.val :=
      congrArg (fun a => a.2.val) h
    rw [eq] at e
    exact Subtype.ext (by simpa only [b.twice] using congrArg (b.change (b.choose z)) e)
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe] using
    Fintype.card_le_of_injective f inj
end Blocks

end Packing
end Cutoff
end
#print axioms Cutoff.Packing.Blocks.compression

import Protocol
import Plateau

/-!
From one finite high-multiplicity run to a feasible unit-capacity run
on every prescribed finite configuration. Only RegularBound (the
external fair-flow theorem, specialized) is passed in as a hypothesis.
-/
noncomputable section
open scoped Classical
open Finset
namespace Cutoff.Network

namespace Machine
variable {Q V C : Type} [Fintype C] (M : Machine Q V)

lemma flat (src : C → V) (z : V) (m : ℕ)
    (d : M.Demand src z (fun _ => m)) : M.Fair src z m := by
  obtain ⟨n,w,h,p,a,b⟩ := d
  refine ⟨n,w,h,fun t => p t.1 t.2, fun t => a _ _,?_⟩
  intro e k eq
  rw [Fintype.sum_prod_type,Nat.cast_one,one_mul]
  exact b _ _ eq

end Machine

namespace Program
variable {S Y A T : Type} [Fintype S] [Fintype Y] [Fintype A] [Fintype T]

lemma phases {s : ℕ} (ny : Fintype.card Y ≤ s^(s^2)) (na : Fintype.card A ≤ 2^(s^2)) :
    Fintype.card (Phase Y A) ≤ Size.labels s := by
  unfold Phase
  rw [Fintype.card_option,Fintype.card_sum,Fintype.card_prod]
  exact Size.automaton_count ny na

/-- Free sites may have any counts, including zero. The control path
and all anonymous trajectories are chosen together in one accepted run. -/
theorem expand (P : Program S Y A) (external : RegularBound) {s K B : ℕ}
    (sp : 1 ≤ s) (kp : 1 ≤ K) (bp : 1 ≤ B)
    (ns : Fintype.card S ≤ s) (ny : Fintype.card Y ≤ s^(s^2))
    (na : Fintype.card A ≤ 2^(s^2))
    (down : P.Down) (C : Set S) (p : Y)
    (big : P.Play (C × Fin (B * Size.ratio s K)) (s^2 * B) p (test C _))
    (x : T → S) (origin : ∀ t, x t ∈ C) : P.Play T 1 p x := by
  let src : C → Option S := fun c => some c.val
  let M := P.machine p
  have start : M.Travel (C × Fin (B * Size.ratio s K)) (s^2 * B) none M.initial
      (fun t => src t.1) := P.encode p big
  obtain ⟨n,w,a,b⟩ := Machine.write (src:=src) start
  have many : M.Fair src none (Fintype.card T) := by
    by_cases h : Nonempty C
    · have v : Fintype.card (Option S) ≤ s+1 := by rw [Fintype.card_option];omega
      have inj : Function.Injective src := fun _ _ y => Subtype.ext (Option.some.inj y)
      exact M.flat _ _ _ (pump external M src none sp kp bp v (phases ny na)
        inj (fun _ => by simp [src]) w a b _)
    · let _ : IsEmpty C := ⟨fun c => h ⟨c⟩⟩
      refine ⟨n,w,a,fun t => isEmptyElim t.1, fun t => isEmptyElim t.1,?_⟩
      intro e l _
      simp
  let i := fun t => ((⟨x t,origin t⟩ : C), Fintype.equivFin T t)
  have ii : Function.Injective i := by
    intro a b e
    exact (Fintype.equivFin T).injective (congrArg Prod.snd e)
  exact P.decode down (Machine.read_inject many i ii)

end Program
end Cutoff.Network
end
#print axioms Cutoff.Network.Machine.flat
#print axioms Cutoff.Network.Program.phases
#print axioms Cutoff.Network.Program.expand

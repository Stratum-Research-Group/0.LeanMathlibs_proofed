import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialHullInChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MinimalExponents
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.StratumIdeal
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.StratumLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem toFun_zero (w : LocalSeminorm k K) : w.v 0 = 0 :=
  (w.supp 0 w.R.zero_mem).2 fun h => h.2.1 rfl

theorem toFun_prod (w : LocalSeminorm k K) {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ w.R) :
    w.v (∏ i ∈ s, f i) = ∏ i ∈ s, w.v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w.one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      w.mul _ (hf a (Finset.mem_insert_self a s)) _
        (Subalgebra.prod_mem _ fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem toFun_pow (w : LocalSeminorm k K) {y : K} (hy : y ∈ w.R) (n : ℕ) : w.v (y ^ n) = w.v y ^ n := by
  have := toFun_prod w (Finset.range n) (fun _ => y) (fun _ _ => hy)
  simpa using this

theorem toFun_eq_one_of_isUnitIn {w : LocalSeminorm k K} {R : Subalgebra k K} (hc : w.IsCentredAt R) {u : K} (hu : IsUnitIn R u) :
    w.v u = 1 := by
  obtain ⟨huR, hu0, hui⟩ := hu
  have h := w.mul u (hc.1 huR) u⁻¹ (hc.1 hui)
  rw [mul_inv_cancel₀ hu0, w.one] at h
  have h1 := (hc.2 u huR).1
  have h2 := (hc.2 _ hui).1
  have h3 := w.nonneg u
  have h4 := w.nonneg u⁻¹
  nlinarith

theorem toFun_le_of_mem_spanIn {w : LocalSeminorm k K} {R : Subalgebra k K} (hc : w.IsCentredAt R) {S : Set K} (hS : S ⊆ R) {t : ℝ}
    (ht0 : 0 ≤ t) (hSt : ∀ s ∈ S, w.v s ≤ t) : ∀ f ∈ spanIn R S, w.v f ≤ t := by
  have : spanIn R S ⊆ {f | f ∈ R ∧ w.v f ≤ t} := by
    refine spanIn_subset_of_closed (N := {f | f ∈ R ∧ w.v f ≤ t}) (fun s hs => ⟨hS hs, hSt s hs⟩)
      ⟨R.zero_mem, by rw [toFun_zero]; exact ht0⟩ ?_ ?_
    · rintro a ⟨haR, ha⟩ b ⟨hbR, hb⟩
      exact ⟨R.add_mem haR hbR, (w.add a (hc.1 haR) b (hc.1 hbR)).trans (max_le ha hb)⟩
    · rintro c hcR a ⟨haR, ha⟩
      refine ⟨R.mul_mem hcR haR, ?_⟩
      rw [w.mul c (hc.1 hcR) a (hc.1 haR)]
      calc w.v c * w.v a ≤ 1 * t := mul_le_mul (hc.2 c hcR).1 ha (w.nonneg a) zero_le_one
        _ = t := one_mul t
  exact fun f hf => (this hf).2

theorem spanIn_subset_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) : spanIn R S ⊆ spanIn R' S :=
  spanIn_subset_of_closed (subset_spanIn R' S) (zero_mem_spanIn _ _) (fun _ ha _ hb => add_mem_spanIn ha hb)
    (fun _ hr _ ha => mul_mem_spanIn (h hr) ha)

theorem isUnitIn_mul {R : Subalgebra k K} {u v : K} (hu : IsUnitIn R u) (hv : IsUnitIn R v) : IsUnitIn R (u * v) :=
  ⟨R.mul_mem hu.1 hv.1, mul_ne_zero hu.2.1 hv.2.1, by rw [mul_inv]; exact R.mul_mem hu.2.2 hv.2.2⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.StratumLocalization

import Desingularization.MathlibCompat.RingHom
import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.ChartCoaction
import Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.WeightProjections
import Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.GradedSubalgebras
import Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.HomogeneousOfWeight
import Desingularization.FunctorialResolution.NormalizedChartConditions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.NormalizedSetComponents
universe u

section

open AddMonoidAlgebra

noncomputable section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ} (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hQ : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGradedModuleFamily Q)
  (k : Type u) [Field k] [Algebra k A] [Algebra.FiniteType k A] (hFG : Q.bigradedAlgebra.FG)
  {c c' : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1)) {n₁ n₂ : Fin r → ℤ}
  (h₁ : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight c n₁) (h₂ : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight c' n₂)

def _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.MemNormalizedChartIdeal {j : ℕ} {y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hy : y ∈ Q.piece (j, j)) : Prop :=
  algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hy) * IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ j ∈ _root_.Desingularization.FunctorialResolution.normalizedChartIdeal k Q hc hc'

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.memNormalizedChartIdeal_congr {j : ℕ} {y y' : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hy : y ∈ Q.piece (j, j)) (hy' : y' ∈ Q.piece (j, j)) (e : y = y')
    (h : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.MemNormalizedChartIdeal Q k hc hc' hy) : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.MemNormalizedChartIdeal Q k hc hc' hy' := by
  subst e; exact h

open Classical in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesElement_weightProjection (P : (Fin r → ℤ) → Prop) {ν : ℕ × ℕ} {y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hy : y ∈ Q.piece ν) :
    Q.generator (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightProjection_mem Q hQ P hy) = ∑ m ∈ (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.weights y).filter P, Q.generator ((hQ ν y hy).2 m) :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesElement_sum Q _ _ _ _

include hFG h₁ h₂ in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.memNormalizedChartIdeal_weightProjection (D : Fin r) (d : ℤ) {j : ℕ} {y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hy : y ∈ Q.piece (j, j)) (hP : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.MemNormalizedChartIdeal Q k hc hc' hy) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.MemNormalizedChartIdeal Q k hc hc' (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightProjection_mem Q hQ (fun m => m D = d) hy) := by
  classical
  have key := _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.coeff_chartCoaction_mem_normalizedChartIdeal Q hQ D hc hc' h₁ h₂ k hFG hP ((d, 0) + j • (-((n₁ D, 0) + (n₂ D, 0))))
  have hγ : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartCoaction Q hQ D hc hc' h₁ h₂ (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hy) *
      IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ j) =
      ∑ m ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.weights y, single ((m D, 0) + j • (-((n₁ D, 0) + (n₂ D, 0))))
        (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator ((hQ (j, j) y hy).2 m)) *
          IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ j) := by
    rw [map_mul, map_pow, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartCoaction_algebraMap_rees, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartCoaction_invSelf, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.divisorReesCoaction_el_eq_sum, RingHom.map_finsetSum, single_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mapRingHom_single, single_mul_single]
  rw [hγ, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.coeff_finset_sum] at key
  simp only [coeff_single, Finsupp.single_apply, add_left_inj, Prod.mk.injEq, and_true] at key
  rw [← Finset.sum_filter] at key
  unfold _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.MemNormalizedChartIdeal
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.reesElement_weightProjection Q hQ _ hy, RingHom.map_finsetSum, Finset.sum_mul]
  convert key using 2
  exact Finset.filter_congr_decidable _ _ _

include hFG h₁ h₂ in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.memNormalizedChartIdeal_component {j : ℕ} {y : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hy : y ∈ Q.piece (j, j)) (hP : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.MemNormalizedChartIdeal Q k hc hc' hy) (p : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.MemNormalizedChartIdeal Q k hc hc' ((hQ (j, j) y hy).2 p) := by
  classical
  have hr := (hQ (j, j) y hy).1
  have H : ∀ F : Finset (Fin r), _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.MemNormalizedChartIdeal Q k hc hc' (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightProjection_mem Q hQ (fun m => ∀ D ∈ F, m D = p D) hy) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      refine _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.memNormalizedChartIdeal_congr Q k hc hc' hy _ ?_ hP
      refine _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.ext_weightComponent hr (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightProjection_mem_range _ _) fun m => ?_
      rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightComponent_weightProjection _ hr, if_pos (fun D hD => absurd hD (Finset.notMem_empty D))]
    | insert D F hD ih =>
      have e : _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightProjection (fun m => ∀ D' ∈ insert D F, m D' = p D') y =
          _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightProjection (fun m => m D = p D) (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightProjection (fun m => ∀ D' ∈ F, m D' = p D') y) := by
        rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightProjection_weightProjection _ _ hr]
        congr 1
        funext m
        rw [Finset.forall_mem_insert]
        exact propext and_comm
      exact _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.memNormalizedChartIdeal_congr Q k hc hc' _ _ e.symm
        (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.memNormalizedChartIdeal_weightProjection Q hQ k hFG hc hc' h₁ h₂ D (p D) _ ih)
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.memNormalizedChartIdeal_congr Q k hc hc' _ _ (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightProjection_eq_weightComponent hr p) (H Finset.univ)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.isHomogeneousOfWeight_pow {g : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} {n : Fin r → ℤ} (h : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight g n) (j : ℕ) : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight (g ^ j) (j • n) := by
  induction j with
  | zero => exact ⟨1, by rw [pow_zero, zero_smul, ← one_def, map_one]⟩
  | succ j ih => rw [pow_succ, succ_nsmul]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_mul ih h

include hQ hFG h₁ h₂ in
theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightComponent_mem_normalizedSet {z : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hz : z ∈ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.centerSet k Q c c' hc hc') (n : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n z ∈ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.centerSet k Q c c' hc hc' := by
  refine hz.elim fun j hj => hj.elim fun x hx => hx.elim fun hxM hxe => ?_
  have hf : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight (Ring.inverse (c * c') ^ j) (j • -(n₁ + n₂)) :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.isHomogeneousOfWeight_pow (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.isHomogeneousOfWeight_inverse (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_mul h₁ h₂)) j
  have e : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n z = _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component (n - j • -(n₁ + n₂)) x * Ring.inverse (c * c') ^ j := by
    rw [hxe.1, mul_comm, ← _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_mul_homogeneous hf (hQ (j, j) x hxM).1, sub_add_cancel]
  exact ⟨j, _, (hQ (j, j) x hxM).2 _, e, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.memNormalizedChartIdeal_component Q hQ k hFG hc hc' h₁ h₂ hxM hxe.2 _⟩

end

end

end Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.NormalizedSetComponents

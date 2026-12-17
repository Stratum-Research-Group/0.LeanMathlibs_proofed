import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartDenominators
import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMembership.ChartMembership
import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMembershipCriteria
import Desingularization.FunctorialResolution.ArtinianChainConstruction.FittingDimension.FittingDimension
import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.ComponentProducts
import Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.NormalizedSetComponents
import Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.MonomialFractionField
import Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.GradedSubalgebras
import Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.HomogeneousOfWeight
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.RelativeIntegralClosure
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.LocalComponents
universe u

section

open AddMonoidAlgebra

noncomputable section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.mem_span_of_subalgebra_eq {O O' : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)} (h : O = O') (S : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) {v : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r}
    (hv : v ∈ Submodule.span O S) : v ∈ Submodule.span O' S := by
  subst h
  exact hv

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightComponent_mul_homogeneous {x f : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} {m : Fin r → ℤ} (hx : x ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r)) (hf : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight f m) (n : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n (x * f) = _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component (n - m) x * f := by
  rw [mul_comm, show n = (n - m) + m by abel, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_mul_homogeneous hf hx, sub_add_cancel]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.isHomogeneousOfWeight_inverse_pow {c c' : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} {n₁ n₂ : Fin r → ℤ} (h₁ : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight c n₁) (h₂ : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight c' n₂) (j : ℕ) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight (Ring.inverse (c * c') ^ j) (j • -(n₁ + n₂)) :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.isHomogeneousOfWeight_pow (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.isHomogeneousOfWeight_inverse (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_mul h₁ h₂)) j

variable (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hQ : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGradedModuleFamily Q)
include hQ

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartGeneratorSet_componentsIn {c c' : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} {n₁ n₂ : Fin r → ℤ} (h₁ : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight c n₁) (h₂ : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight c' n₂) {z : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r}
    (hz : z ∈ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.reesDiagonalSet Q c c') : z ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) ∧ ∀ n, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n z ∈ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.reesDiagonalSet Q c c' := by
  refine hz.elim fun j hj => hj.elim fun x hx => ?_
  have hf := _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.isHomogeneousOfWeight_inverse_pow h₁ h₂ j
  refine ⟨?_, fun n => ⟨j, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component (n - j • -(n₁ + n₂)) x, (hQ (j, j) x hx.1).2 _, ?_⟩⟩
  · rw [hx.2]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.mul_mem_range_laurentEmbedding (hQ (j, j) x hx.1).1 (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.mem_range_of_isHomogeneousOfWeight hf)
  · rw [hx.2, _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightComponent_mul_homogeneous (hQ (j, j) x hx.1).1 hf]

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.mem_range_laurentEmbedding_of_mem_normalizedSet (k : Type u) [Field k] [Algebra k A] {c c' : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hc : c ∈ Q.piece (0 + 1, 0))
    (hc' : c' ∈ Q.piece (0, 0 + 1)) {n₁ n₂ : Fin r → ℤ} (h₁ : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight c n₁) (h₂ : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight c' n₂) {z : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r}
    (hz : z ∈ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.centerSet k Q c c' hc hc') : z ∈ Set.range (_root_.Desingularization.FunctorialResolution.LaurentCharts.FractionFieldEmbedding.laurentToMonomialFractionField A r) := by
  refine hz.elim fun j hj => hj.elim fun x hx => hx.elim fun hxM hxe => ?_
  rw [hxe.1]
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.mul_mem_range_laurentEmbedding (hQ (j, j) x hxM).1 (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.mem_range_of_isHomogeneousOfWeight (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.isHomogeneousOfWeight_inverse_pow h₁ h₂ j))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.componentsIn_span_of_local (k : Type u) [Field k] [Algebra k A] [Algebra.FiniteType k A] (hFG : Q.bigradedAlgebra.FG)
    (𝔈 : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (IS : Ideal A) (hR : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS) {mc : ℕ} (cc : Fin mc → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)
    (hspan : Submodule.span A (Set.range cc) = 𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (hu : ∀ i, IsUnit (cc i))
    (hcc : ∀ i, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction (cc i)) (i : Fin mc) (T : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))
    (hOK : ∀ (c c' : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1)),
      c ∈ 𝔈 → c' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS → IsUnit (c * c') →
      Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.reesDiagonalSet Q c c')) T =
        Submodule.span (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.reesDiagonalSet Q c c'))
          (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.centerSet k Q c c' hc hc'))
    {c c' : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r} (hcE : c ∈ 𝔈) (hc'E : c' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS) (hcu : IsUnit (c * c')) {n₁ n₂ : Fin r → ℤ}
    (h₁ : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight c n₁) (h₂ : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsHomogeneousOfWeight c' n₂) {w : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r}
    (hw : w ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) T) (n : Fin r → ℤ) :
    ∃ N : ℕ, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio (c * c') (cc i) ^ N * _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n w ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) T := by
  have hc := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMembership.mem_reesDegree_one_zero hR hcE
  have hc' := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartMembership.mem_reesDegree_zero_one hR hc'E
  have hb : c * c' ∈ Submodule.span A (Set.range cc) := by
    rw [hspan]
    exact Submodule.mul_mem_mul hcE hc'E
  have hb₀ : cc i ∈ Submodule.span A (Set.range cc) := Submodule.subset_span ⟨i, rfl⟩
  have hd := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ratio_mem_chart cc hb (cc i)
  have hXX : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.reesDiagonalSet Q c c' = (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (c * c') : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) :=
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.degreeRatioSet_eq_chart _ _ Q 𝔈 IS hR mc cc hspan c c' hcE hc'E hcu
  have hO : Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.reesDiagonalSet Q c c') =
      _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.awaySubalgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i)) hd := by
    rw [hXX]
    exact _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.adjoin_charts_eq_awaySubalgebra _ _ mc cc (c * c') (cc i) hb hb₀ hcu (hu i) hd
  have hX := _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isGraded_chainSubalgebra k cc hcc i
  have hgrO : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGraded (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.reesDiagonalSet Q c c')) := by
    refine _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.isGraded_adjoin _ fun x hx => ?_
    refine hx.elim (fun hxX => ⟨(hX x hxX).1, fun m => Algebra.subset_adjoin (Or.inl ((hX x hxX).2 m))⟩)
      (fun hxS => ?_)
    have h := _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.chartGeneratorSet_componentsIn Q hQ h₁ h₂ hxS
    exact ⟨h.1, fun m => Algebra.subset_adjoin (Or.inr (h.2 m))⟩
  have hle : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) ≤ Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.blowupChartAlgebra (A := A) cc (cc i) : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) ∪ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.reesDiagonalSet Q c c') :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hw' := _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.span_mono_subalgebra hle T hw
  rw [hOK c c' hc hc' hcE hc'E hcu] at hw'
  have hcc' := _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.componentsIn_span _ hgrO (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.centerSet k Q c c' hc hc') (fun z hz =>
    ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.mem_range_laurentEmbedding_of_mem_normalizedSet Q hQ k hc hc' h₁ h₂ hz,
      fun m => Submodule.subset_span (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.weightComponent_mem_normalizedSet Q hQ k hFG hc hc' h₁ h₂ hz m)⟩) w hw'
  have h3 := hcc'.2 n
  rw [← hOK c c' hc hc' hcE hc'E hcu] at h3
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.denominatorSet_span _ hd T (_root_.Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.mem_span_of_subalgebra_eq hO T h3)

end

end

end Desingularization.FunctorialResolution.LaurentCharts.BigradedCoaction.LocalComponents

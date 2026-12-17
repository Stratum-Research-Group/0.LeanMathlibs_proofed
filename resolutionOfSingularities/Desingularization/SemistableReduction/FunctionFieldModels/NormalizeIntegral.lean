import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
namespace Desingularization.SemistableReduction.SchemeModels.Normalization
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels

theorem mem_normalize_of_isIntegral (A : Subalgebra k K) (x : K) (hx : IsIntegral (Desingularization.LogRegularModels.normalization A) x) :
    x ∈ Desingularization.LogRegularModels.normalization A := by
  refine Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff.2 ?_
  letI : Algebra A (Desingularization.LogRegularModels.normalization A) :=
    (Subalgebra.inclusion fun y hy => Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff.2
      (isIntegral_algebraMap (R := A) (x := (⟨y, hy⟩ : A)))).toRingHom.toAlgebra
  haveI : IsScalarTower A (Desingularization.LogRegularModels.normalization A) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsIntegral A (Desingularization.LogRegularModels.normalization A) :=
    ⟨fun y => (isIntegral_algebraMap_iff (B := K)).1
      (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff.1 y.2)⟩
  exact isIntegral_trans x hx

theorem mem_of_isIntegral_of_isIntegrallyClosed {R : Subalgebra k K} (hF : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField R) (h : IsIntegrallyClosed R)
    (x : K) (hx : IsIntegral R x) : x ∈ R := by
  haveI := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isFractionRing_of_spansFractionField hF
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (K := K)).1 hx
  exact y.2

end Desingularization.SemistableReduction.SchemeModels.Normalization

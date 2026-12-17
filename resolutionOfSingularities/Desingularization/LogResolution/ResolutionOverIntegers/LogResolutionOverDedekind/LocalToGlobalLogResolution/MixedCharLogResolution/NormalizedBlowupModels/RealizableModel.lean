import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.ClosureModelPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StalkImageRegularity
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

namespace NormalFunctionFieldModel

theorem normalizedBlowup_congr {k K : Type u} [CommRing k] [Field K] [Algebra k K] {W : PointSpace k K} {J J' : IdealSheaf k K}
    (h : ∀ R ∈ W, J R = J' R) : normalizedBlowup W J = normalizedBlowup W J' := by
  ext R'
  constructor
  · rintro ⟨R, hR, j, hj, hj0, A, hA, hs, hd⟩
    exact ⟨R, hR, j, h R hR ▸ hj, hj0, A, h R hR ▸ hA, hs, hd⟩
  · rintro ⟨R, hR, j, hj, hj0, A, hA, hs, hd⟩
    exact ⟨R, hR, j, (h R hR).symm ▸ hj, hj0, A, (h R hR).symm ▸ hA, hs, hd⟩

theorem pullback_congr {k K : Type u} [CommRing k] [Field K] [Algebra k K] {W : PointSpace k K} {J J' : IdealSheaf k K}
    (h : ∀ R ∈ W, J R = J' R) (R' : Subalgebra k K) : pullback W J R' = pullback W J' R' := by
  have hset : {f | ∃ R ∈ W, Dominates R' R ∧ f ∈ J R} = {f | ∃ R ∈ W, Dominates R' R ∧ f ∈ J' R} := by
    ext f
    constructor
    · rintro ⟨R, hR, hd, hf⟩
      exact ⟨R, hR, hd, h R hR ▸ hf⟩
    · rintro ⟨R, hR, hd, hf⟩
      exact ⟨R, hR, hd, (h R hR).symm ▸ hf⟩
  unfold pullback
  rw [hset]

theorem exists_functionFieldModel_isNormalScheme (k : Type u) [CommRing k] (hS : ExistsIdealSheafOfCoherentIdeal k) (hN : ExistsNormalizedBlowup k) (hP : IdealOfSheafComapEqPullback k)
    (K : Type u) [Field K] [Algebra k K] (F : EquivariantBoundaryVariety k K 0) (hF : IsRealizedByNormalScheme F) (W : PointSpace k K) (hW : F.IsBlowupModel W) :
    ∃ (S : Scheme.{u}) (_ : IsIntegral S) (M : FunctionFieldModel S k K) (Iπ : S.IdealSheafData),
      Desingularization.LogResolution.ExistenceOfResolution.IsNormalScheme S ∧ M.pointSpace = W ∧ ∀ x : S, M.idealOfSheaf Iπ (M.point x) = pullback F.X F.π (M.point x) := by
  obtain ⟨S, hSi, M, Iπ, hnorm, hsp, hπ⟩ := hF
  obtain ⟨J, hJ, rfl⟩ := hW
  have hvar : IsNormalVariety M.pointSpace := hsp ▸ F.var
  have hidl : IsCoherentIdeal M.pointSpace J := hsp ▸ hJ.1
  obtain ⟨IJ, hIJ0, hProdEq⟩ := hS K S M J hvar hidl
  have hic : ∀ x, IsIntegrallyClosed (M.point x) := fun x => (stalkRegularityIffImage k K S M x).2.mp (hnorm x).2
  obtain ⟨W', hW'i, M', ν, hnb, hcomp, hsp', hdom⟩ := hN K S M IJ hIJ0 hic
  refine ⟨W', hW'i, M', Iπ.comap ν, hnb.1, ?_, fun w => ?_⟩
  · rw [hsp', ← hsp]
    exact normalizedBlowup_congr (by rintro _ ⟨x, rfl⟩; exact hProdEq x)
  · rw [hP K S W' M M' ν Iπ hcomp hdom w, ← hsp]
    exact pullback_congr (by rintro _ ⟨x, rfl⟩; exact hπ x) _

end NormalFunctionFieldModel

theorem existsNormalSchemeOfBlowupModel_of_normalizedBlowup (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p))]
    (hS : ExistsIdealSheafOfCoherentIdeal (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)) (hN : ExistsNormalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p))
    (hP : IdealOfSheafComapEqPullback (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)) : ExistsNormalSchemeOfBlowupModel p :=
  fun K _ _ F hF W hW => NormalFunctionFieldModel.exists_functionFieldModel_isNormalScheme _ hS hN hP K F hF W hW

theorem realizableOfModel_of_existsNormalizedBlowup (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p))]
    (hS : ExistsIdealSheafOfCoherentIdeal (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)) (hN : ExistsNormalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p))
    (hP : IdealOfSheafComapEqPullback (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p)) : RealizableOfModel p := by
  intro K _ _ F F₁ hF hM hπ
  obtain ⟨S, hSi, M, Iπ, hn, hsp, h⟩ := existsNormalSchemeOfBlowupModel_of_normalizedBlowup p hS hN hP K F hF F₁.X hM
  exact ⟨S, hSi, M, Iπ, hn, hsp, fun x => (h x).trans (hπ _ (hsp ▸ ⟨x, rfl⟩)).symm⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties

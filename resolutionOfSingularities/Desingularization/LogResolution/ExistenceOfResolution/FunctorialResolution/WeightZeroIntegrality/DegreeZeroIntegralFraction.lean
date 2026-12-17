import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.WeightSpaces
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.NormalSchemeSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.NormalizationToSubscheme
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.BasicChartGrading
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.DegreeZeroConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.GradingOnNormalizedBlowup
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.NonZeroDivisorGerms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.QuotientMapSurjective
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.WeightZeroFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.DegreeZeroIntegralFraction
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.degreeZeroIntegralFraction_of_parts (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.CenterIdealHomogeneous.{u} p) (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.DegreeZeroIsFraction.{u} p) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.DegreeZeroIsIntegral.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.DegreeZeroIntegralFraction.{u} p := by
  intro Tr κ δ E X hX qb hqb U P hP h d f hQ hA he s
  refine ⟨?_, ?_, hI Tr κ δ E X hX qb hqb U P hP h d f hQ hA he s,
    hF Tr κ δ E X hX qb hqb U P hP h d f hQ hA he s⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hπb⟩ := hX.2.2.1.1
    have hFbN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme X.D.Fb := by
      obtain ⟨-, -, -, -, -, -, hN, -⟩ := hπb
      exact hN
    haveI : IsReduced X.D.Fb := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isReduced_of_isNormalScheme hFbN
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.app_injective_of_surjective qb (fun z => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.quotientMap_surjective hX qb hqb z) _
  · intro t
    obtain ⟨hA', hmem⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.preimage_basicOpen_mem_charts hJ hX hqb hQ he s
    have hG := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.pullbackGradingCompatible_of_centerIdealHomogeneous hJ Tr κ δ E X hX
    obtain ⟨hi, hgm⟩ := hG.1.2.2.1 _ hmem
    letI : GradedRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberWeight X δ (qb ⁻¹ᵁ X.D.Fb.basicOpen s)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.gradedRingOfInternal _ hi hgm
    have hloc := hA.isLocalization_basicOpen s
    obtain ⟨⟨t0, ⟨_, n, rfl⟩⟩, ht⟩ := IsLocalization.surj (Submonoid.powers s) t
    have hle : X.D.Fb.basicOpen s ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusBelow X δ U f := X.D.Fb.basicOpen_le s
    have hVY : qb ⁻¹ᵁ X.D.Fb.basicOpen s ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusAbove X δ P h := by
      rw [← he]; exact qb.preimage_mono hle
    have hpull : ∀ x : Γ(X.D.Fb, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.generatorLocusBelow X δ U f),
        qb.app (X.D.Fb.basicOpen s) (X.D.Fb.presheaf.map (homOfLE hle).op x) ∈
          _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberWeight X δ (qb ⁻¹ᵁ X.D.Fb.basicOpen s) 0 := by
      intro x
      have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrict_mem_weightSpace hVY (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.appLE_mem_weight_zero_of_factorization hJ hX hqb hQ he x)
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.app_restrict]
      convert h1 using 1
      rw [Scheme.Hom.appLE, CommRingCat.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrict_restrict]
    have hu : IsUnit (qb.app (X.D.Fb.basicOpen s) (X.D.Fb.presheaf.map (homOfLE hle).op s)) :=
      (X.D.Fb.toRingedSpace.isUnit_res_basicOpen s).map _
    have ht' : qb.app (X.D.Fb.basicOpen s) (X.D.Fb.presheaf.map (homOfLE hle).op s) ^ n *
        qb.app (X.D.Fb.basicOpen s) t = qb.app (X.D.Fb.basicOpen s) (X.D.Fb.presheaf.map (homOfLE hle).op t0) := by
      rw [← map_pow, ← map_pow, ← map_mul, mul_comm]
      exact congrArg _ ht
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.mem_degree_zero_of_pow_mul_eq _ (hpull s) hu.mem_nonZeroDivisors (hpull t0) n ht'

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.DegreeZeroIntegralFraction

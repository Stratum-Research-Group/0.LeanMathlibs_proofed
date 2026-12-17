import Desingularization.LogResolution.AdditivePolynomials.DeckGroupAction
import Desingularization.LogResolution.AdditivePolynomials.DerivationKernel
import Desingularization.LogResolution.AdditivePolynomials.UltrametricSetting
import Desingularization.LogResolution.PurelyInseparableApproximation.OrthonormalFlagBasis
import Desingularization.LogResolution.OrthonormalFrames.TateFiniteness
import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame
import Desingularization.LogResolution.ContractionFlows.PBasisExpChar
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ThickFinitePBasis
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.PolynomialActionCriteria
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
  {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}

theorem contractivePointsAreHullConjugates_of_boundedPointIsConjugateHullPoint (hPt : BoundedPointIsConjugateHullPoint k p) (T : SettingWithHull p η n n' j m) : ContractivePointsAreHullConjugates T := by
  intro E Q A hA χ hχ hK' hηQ
  obtain ⟨σ, hσ, z, hz, hres⟩ := hPt K P η n n' j m T A hA E χ hχ hK'
  refine ⟨σ, hσ, z, hz, fun h => ?_⟩
  have hmem : η h ∈ (A : Set P) := by
    rw [hA]
    exact subset_closure (Subring.subset_closure (Or.inr ⟨h, rfl⟩))
  rw [← hηQ ⟨η h, hmem⟩ h rfl, hres ⟨η h, hmem⟩ ⟨η h, T.L_le h⟩ rfl, SettingWithHull.restrictTaylor, T.lift_L h]

theorem hasFinitePBasis_of_settingWithHull [Fact p.Prime] [CharP K p] (T : SettingWithHull p η n n' j m) : HasFinitePBasis K := by
  obtain ⟨y, hy⟩ := T.ysep
  have h := Desingularization.LogResolution.ArtinSchreierFlows.PBasisRingExpChar.isPBasis_comp_equiv finSumFinEquiv.symm hy
  exact ⟨T.l + m, _, Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isPBasis_of_isPBasis h⟩

theorem isPFiniteValued_of_settingWithHull [Fact p.Prime] [CharP K p] (T : SettingWithHull p η n n' j m) {v : Valuation K ℝ≥0}
    (hη : ∀ g, ‖η g‖ = v g) (hvff : ∃ x : K, v x ≠ 0 ∧ v x ≠ 1) : IsPFiniteValued k v :=
  ⟨Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.valuation_algebraMap_eq_one_of_isLargeValuedField T.big η hη, hasFinitePBasis_of_settingWithHull (k := k) T, hvff⟩
end

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime]

theorem polynomialActionOfStableData_of_stableActionImpliesFamily (h1 : StableActionImpliesFamily k p) (h2 : ArcDatumOfPFiniteOfBoundedDerivations k p) (h3 : PolyActOfArcDatumCardinality k p) : PolynomialActionOfStableData k p := by
  intro K P _ _ _ _ _ _ v η j U hη hv ht hG
  exact h3 K v hv ht (h2 K v hv ht (h1 K P v η j U hη hG))

theorem exists_framedSeriesSetting_builtFrom [CharP k p] (hU : ExistsFramedSeriesSettingOfSetting k p) (hC : CountableResiduePointsOfHull k p) (hT : TensorFrobeniusIsometric k p) (hK : DeckTransformations.ResidueClassesConstant k p)
    (hPt : BoundedPointIsConjugateHullPoint k p)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P] [CharP P p]
    {v : Valuation K NNReal} {η : K →ₐ[k] P} {n n' j m : ℕ} (T : SettingWithHull p η n n' j m) (F : OrthonormalFlagFrame T.toUltrametricSetting)
    (hv : IsPFiniteValued k v) (ht : HasBoundedDerivations k v) (hη : ∀ g, ‖η g‖ = v g) (ho : T.toUltrametricSetting.OrthonormalOverUnitBall) (hc : T.HasCountableFiberComponents) :
    ∃ U : FramedSeriesSetting k p η j, Nonempty (U.BuiltFrom T.toUltrametricSetting F) ∧ U.ActsWith (fun _ _ => True) ∧ U.CountableResiduePoints := by
  obtain ⟨U, h1, h2⟩ := hU K P v η n n' j T.toUltrametricSetting hv ht hη T.big F ho
    (fun g hg => by
      obtain ⟨c, hc1, hc2⟩ := hK K P η n n' j m T ⟨F⟩ g hg
      exact ⟨0, c, hc1, by simpa using hc2⟩)
    (fun D => hT K P η n n' j m T D)
  exact ⟨U, h1, h2, hC K P v η n n' j T.toUltrametricSetting hv ht hη T.big m T F U h1 (contractivePointsAreHullConjugates_of_boundedPointIsConjugateHullPoint hPt T) hc⟩

theorem polyActOfDeckGroup_of_boundedPointIsConjugateHullPoint [CharP k p] (hU : ExistsFramedSeriesSettingOfSetting k p) (hC : CountableResiduePointsOfHull k p) (hT : TensorFrobeniusIsometric k p) (hK : DeckTransformations.ResidueClassesConstant k p)
    (hPt : BoundedPointIsConjugateHullPoint k p) (h1 : ExistsDeckGroupActionOfInfinite k p) (h2 : DeckGroupActionClassifiesBlock k p) (h3 : DeckGroupOfBlockClassification k p) (h4 : NonemptyOfDeckGroup k p)
    (h5 : ExistsCurveOfInfiniteDeckTower k p) (h6 : PolynomialActionOfStableData k p) : PolynomialFamilyOfDeckTransformationProperties k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη fr hs Y hsF heF hkap d0 d1 hinf ho ⟨F⟩
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hpf : IsPFiniteValued k v := Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isPFiniteValued_of_isLargeValuedField fr Y.T.big η hη
  have hth : HasBoundedDerivations k v := Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.hasBoundedDerivations fr
  obtain ⟨U, u1, _, u3⟩ := exists_framedSeriesSetting_builtFrom hU hC hT hK hPt Y.T F hpf hth hη ho Y.cnt
  obtain ⟨D, hD⟩ := h1 K P v G η n t s e' j hj hη fr hs Y hsF heF hkap d0 d1 F U u1 hinf
  have c := h2 K P v G η n t s e' j hj hη fr hs Y hsF heF hkap d0 d1 F U u1 D hD
  have g := h3 K P v G η n t s e' j hj hη fr hs Y hsF heF hkap d0 d1 F U u1 D c
  have a := h4 K P v G η n t s e' j hj hη fr hs Y hsF heF hkap d0 d1 F U u1 D hD g
  exact Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExpCharPBasis.polynomialAction_transfer k K p v (h6 K P v η j U hη hpf hth (h5 K P v η j U hη u3 a))

end Desingularization.LogResolution.AnalyticFrames.PolynomialActionCriteria

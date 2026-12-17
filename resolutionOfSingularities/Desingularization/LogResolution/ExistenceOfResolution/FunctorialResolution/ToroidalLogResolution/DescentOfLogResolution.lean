import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.AdmissibleExponentChoices
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.ChoiceOrDefault
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.FlatOverBase
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.AdmissibleRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricOrder
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.OrderRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToroidalPairs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.DescentOfLogResolution
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.specialFiberGood_of (p : ℕ) [Fact p.Prime] (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberToroidal.{u} p) (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToroidalSpreads.{u} p)
    (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberRegularOffBoundary.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.SpecialFiberGood.{u} p := by
  intro Tr hTr κ δ E X hF hX hok
  have hin : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsSpecialFiberInput Tr κ δ E X := ⟨hTr, hF, hX, hok⟩
  exact ⟨fun z hz => hO Tr κ δ E X hin z hz, fun z hz => hS Tr κ δ E X hin z hz (hT Tr κ δ E X hin z hz)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.descentLogResolution_of (p : ℕ) [Fact p.Prime] (hEx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowupExists.{u} p) (hDOK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.ExistsExponentsBlowupConditions.{u} p)
    (hGood : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.SpecialFiberGood.{u} p) (hLR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.LogResolutionRuleExists.{u} p) (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.DescentCenterResolves.{u} p) (hDP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.BlowupConditionsOfSurjective.{u} p)
    (hPull : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.DescentCenterPullback.{u} p) (hOut : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.ResolvingIdealComapIff.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsEquivariantRegularizingBlowupCenterViaJets.{u} p := by
  intro Tr hTr
  obtain ⟨R, hR⟩ := hLR
  have hne : ∀ (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsAdmissibleConstantsViaJets Tr κ E → (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.admissibleExponentChoices Tr R κ E).Nonempty := by
    intro κ E hF hA
    obtain ⟨δ, hG⟩ := hDOK Tr hTr κ E hF hA
    obtain ⟨X, hX⟩ := hEx Tr hTr κ E hF hA δ
    have hk := hG X hX
    obtain ⟨M, hM⟩ := hJ Tr hTr R hR κ δ E X.D hF hX.1 (hGood Tr hTr κ δ E X hF hX hk)
    exact ⟨(δ, M), X, hX, hk, hM⟩
  have hW : ∀ (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (E E' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (f : E'.EE ⟶ E.EE), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E' → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsSetupHom f →
      Surjective f → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsAdmissibleConstantsViaJets Tr κ E → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsAdmissibleConstantsViaJets Tr κ E' → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.admissibleExponentChoices Tr R κ E' = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.admissibleExponentChoices Tr R κ E := by
    intro κ E E' f hF hF' hm hs hA hA'
    ext x
    constructor
    · rintro ⟨X', hX', hk', hO'⟩
      obtain ⟨X, hX⟩ := hEx Tr hTr κ E hF hA x.1
      obtain ⟨hk, -⟩ := hDP Tr hTr κ x.1 E E' f X X' hF hF' hm hs hX hX' (Or.inr hk')
      have hJ' := hPull Tr hTr R hR κ x.1 x.2 E E' f X.D X'.D hF hF' hm hs hX.1 hX'.1
        (hGood Tr hTr κ x.1 E X hF hX hk) (hGood Tr hTr κ x.1 E' X' hF' hX' hk')
      refine ⟨X, hX, hk, ?_⟩
      rw [hJ'] at hO'
      exact (hOut E E' f _ hF hF' hm hs).2 hO'
    · rintro ⟨X, hX, hk, hO⟩
      obtain ⟨X', hX'⟩ := hEx Tr hTr κ E' hF' hA' x.1
      obtain ⟨-, hk'⟩ := hDP Tr hTr κ x.1 E E' f X X' hF hF' hm hs hX hX' (Or.inl hk)
      have hJ' := hPull Tr hTr R hR κ x.1 x.2 E E' f X.D X'.D hF hF' hm hs hX.1 hX'.1
        (hGood Tr hTr κ x.1 E X hF hX hk) (hGood Tr hTr κ x.1 E' X' hF' hX' hk')
      refine ⟨X', hX', hk', ?_⟩
      rw [hJ']
      exact (hOut E E' f _ hF hF' hm hs).1 hO
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.chosenOutputIdeal Tr R, ?_, ?_⟩
  · intro κ E hF hA
    have hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.choiceOrDefault (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.admissibleExponentChoices Tr R κ E) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.admissibleExponentChoices Tr R κ E := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.choiceOrDefault_mem (hne κ E hF hA)
    have hO := (Classical.choose_spec hx).2.2
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.chosenOutputIdeal
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.outputIdealOfChoice_eq hx]
    exact hO
  · intro κ E E' f hF hF' hm hs hA hA'
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.chosenOutputIdeal
    rw [hW κ E E' f hF hF' hm hs hA hA']
    have hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.choiceOrDefault (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.admissibleExponentChoices Tr R κ E) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.admissibleExponentChoices Tr R κ E := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.choiceOrDefault_mem (hne κ E hF hA)
    have hx' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.choiceOrDefault (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.admissibleExponentChoices Tr R κ E) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.admissibleExponentChoices Tr R κ E' := by
      rw [hW κ E E' f hF hF' hm hs hA hA']; exact hx
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.outputIdealOfChoice_eq hx, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.outputIdealOfChoice_eq hx']
    have s1 := Classical.choose_spec hx
    have s2 := Classical.choose_spec hx'
    exact hPull Tr hTr R hR κ _ _ E E' f _ _ hF hF' hm hs s1.1.1 s2.1.1
      (hGood Tr hTr κ _ E _ hF s1.1 s1.2.1) (hGood Tr hTr κ _ E' _ hF' s2.1 s2.2.1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.logResolutionRuleExists_of (p : ℕ) [Fact p.Prime] (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.AdmissibleMonoidalRuleExists.{u}) (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.RuleSupportInZeroLocus.{u} p) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.RuleBlowupRegular.{u} p)
    (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.RuleSmoothFunctorial.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.LogResolutionRuleExists.{u} p := by
  obtain ⟨R, hR⟩ := hC
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.centerIdeal R, fun V _ f hV => ⟨hS R hR V f hV, hB R hR V f hV⟩, ?_⟩
  intro V V' _ _ f f' g hs hsu hv hV hV'
  exact hF R hR V V' f f' g hs hsu hv hV hV'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ruleSupportInZeroLocus_of (p : ℕ) [Fact p.Prime] (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IdealSheafOfStalksProperties.{u}) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.RuleLocallyGenerated.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.RuleSupportInZeroLocus.{u} p := by
  intro R hR V _ f hV x hx
  have hne := ((hG V (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkIdeal R V f) (hL R hR V f hV)).1 x).1 hx
  by_contra hz
  apply hne
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkIdeal_eq_top_of_isUnit R hR V f x
  have : x ∈ V.basicOpen f := by
    by_contra hb
    exact hz ((Scheme.mem_zeroLocus_iff V _ x).mpr (fun g hg => by
      rw [Set.mem_singleton_iff] at hg; subst hg; exact hb))
  exact (V.mem_basicOpen f x trivial).mp this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.descentLogResolution_of_components (p : ℕ) [Fact p.Prime] (hEx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowupExists.{u} p) (hDOK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.ExistsExponentsBlowupConditions.{u} p)
    (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberToroidal.{u} p) (hSp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToroidalSpreads.{u} p) (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberRegularOffBoundary.{u} p)
    (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.AdmissibleMonoidalRuleExists.{u}) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IdealSheafOfStalksProperties.{u}) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.RuleLocallyGenerated.{u} p) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.RuleBlowupRegular.{u} p) (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.RuleSmoothFunctorial.{u} p)
    (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.DescentCenterResolves.{u} p) (hDP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.BlowupConditionsOfSurjective.{u} p) (hPull : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.DescentCenterPullback.{u} p) (hOut : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.ResolvingIdealComapIff.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsEquivariantRegularizingBlowupCenterViaJets.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.descentLogResolution_of p hEx hDOK (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.specialFiberGood_of p hT hSp hO)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.logResolutionRuleExists_of p hC (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ruleSupportInZeroLocus_of p hG hL) hB hF) hJ hDP hPull hOut

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.DescentOfLogResolution

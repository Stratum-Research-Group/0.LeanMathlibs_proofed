import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupTowerProperness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.TransferredGrading
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.SaturatedGrading
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.SupportComplementCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.WeightSpaces
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.WeightSpanOfCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.HomogeneityConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.HomogeneousIdealProducts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.NormalityFromStalks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.ChartRestriction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.NormalSchemeSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.LocallyNoetherian
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.NormalizedBlowupIso
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.ColoredRegularity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.StepExistenceAndUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupAffineCharts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupAffineChartsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.RestrictionIsomorphisms
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime] {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p}
  {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.preimage_complement_le (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E) (δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents) : X.D.φ ⁻¹ᵁ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement (X.D.pushforwardWeightedIdeal δ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement X.D.weightIdealProduct := by
  intro z hz hzS
  have hle : (X.D.pushforwardWeightedIdeal δ).comap X.D.φ ≤ X.D.weightIdealProduct := by
    refine (Scheme.IdealSheafData.comap_map_le _ _).trans ?_
    intro U
    exact (Ideal.mul_le_right : ((X.D.pushforwardProductIdeal δ).comap X.D.φ ^ δ.eJ).ideal U * X.D.weightIdealProduct.ideal U ≤ X.D.weightIdealProduct.ideal U)
  have h1 := Scheme.IdealSheafData.support_antitone hle hzS
  rw [Scheme.IdealSheafData.support_comap] at h1
  exact hz h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.fiber_noetherian_regular (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p) (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsSpecialFiberInput Tr κ δ E X) :
    IsLocallyNoetherian X.D.U.Ifff.subscheme ∧
      ∀ z : X.D.U.Ifff.subscheme, IsRegularLocalRing (X.D.U.Ifff.subscheme.presheaf.stalk z) := by
  obtain ⟨-, hκ, hr0, hexp, hrun, -⟩ := hX.2.2.1.1
  obtain ⟨-, hreg, -⟩ := hRS Tr hX.1 κ X.D.Er X.D.U hκ hr0 hexp hrun
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.isLocallyNoetherian_windowData (X.D.U.T2.level κ.L').2
  exact ⟨LocallyOfFiniteType.isLocallyNoetherian X.D.U.Ifff.subschemeι, hreg⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.sigma_hypotheses (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p) (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsSpecialFiberInput Tr κ δ E X) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.IsModificationOver X.σ X.D.gY (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement X.D.weightIdealProduct) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.GradedOpensCover X.σ X.D.gY (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement X.D.weightIdealProduct) := by
  obtain ⟨-, -, -, -, -, -, -, -, hgY, -, -, hwt, -⟩ := hX.2.2.1.1
  obtain ⟨hLN, hreg⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.fiber_noetherian_regular hRS hX
  have hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.IsHomogeneousIdeal X.D.gY X.D.weightIdealProduct :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.isHomogeneousIdeal_prod X.D.gY hgY Finset.univ _ fun l _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.isHomogeneousIdeal_of_weight X.D.gY (hwt l)
  have hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup X.σ X.D.weightIdealProduct := hX.2.2.1.2
  have hN' := hN
  obtain ⟨B, b, ν, hb, hνb, hfin, hWn, UB, -, hiso, hdense⟩ := hN'
  have : IsReduced X.FS := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isReduced_of_isNormalScheme hWn
  have hsep : IsSeparated X.σ := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.isProper_of_isNormalizedBlowup hN
    infer_instance
  rw [← hνb] at hsep ⊢
  have H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.IsModificationOver (ν ≫ b) X.D.gY (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement X.D.weightIdealProduct) :=
    { grading_ok := hgY
      isIso_restrict := fun U hU => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerProperness.isIso_restrict_of_isNormalizedBlowup (hνb ▸ hN) hreg U (fun x hx => hU hx)
      eq_zero_of_restrict_eq_zero := fun V c hc => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.eq_zero_of_restrict_eq_zero hb UB hiso hdense (fun x => by
        obtain ⟨U, -, hx⟩ := hgY.1 x
        exact ⟨U, hx⟩) V c hc
      isSeparated := hsep }
  refine ⟨H, ?_⟩
  intro U hU x hx
  obtain ⟨DB⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.nonempty_blowupAffineCharts hb U
  have hG : Ideal.span {s | s ∈ X.D.weightIdealProduct.ideal U ∧ ∃ l : ℤ, s ∈ X.D.gY.wt U l} = X.D.weightIdealProduct.ideal U :=
    le_antisymm (Ideal.span_le.mpr fun s hs => hs.1) (hI U hU)
  obtain ⟨a, ⟨ha, d, had⟩, hxa⟩ := DB.cov _ hG (ν x) hx
  exact ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chart_mem_gradedOpens H hWn UB hiso hdense hI hU DB ha had, hxa, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.preimage_chart_le_preimage DB a⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.projection_hypotheses (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsSpecialFiberInput Tr κ δ E X) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.IsModificationOver (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.saturateGrading X.D.gN) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement (X.D.pushforwardWeightedIdeal δ)) := by
  obtain ⟨-, -, -, -, -, hν, -, hgN, -, -, -, -, -⟩ := hX.2.2.1.1
  haveI : IsLocallyNoetherian X.D.Er.I.subscheme := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.isLocallyNoetherian_subscheme _
  haveI : IsLocallyNoetherian X.D.Nu := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.isLocallyNoetherian_of_isNormalizedBlowup hν
  have hNu : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme X.D.Nu := by
    obtain ⟨-, -, -, -, -, -, hN, -⟩ := hν
    exact hN
  have hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X) (X.D.pushforwardWeightedIdeal δ) := hX.2.2.2.2
  have hg := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedSectionsGluing.saturateGrading_ok hgN
  have hN' := hN
  obtain ⟨B, b, ν, hb, hνb, hfin, hWn, UB, -, hiso, hdense⟩ := hN'
  have hsep : IsSeparated (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberToNormalization X) := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.isProper_of_isNormalizedBlowup hN
    infer_instance
  have : IsReduced X.FS := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isReduced_of_isNormalScheme hWn
  rw [← hνb] at hsep ⊢
  exact
    { grading_ok := hg
      isIso_restrict := fun U hU => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isIso_restrict_of_isNormalizedBlowup_of_isNormal (hνb ▸ hN) U
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.isNormal_opens_of_stalks U (fun x _ => hNu x)) (fun x hx => hU hx)
      eq_zero_of_restrict_eq_zero := fun V c hc => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.eq_zero_of_restrict_eq_zero hb UB hiso hdense (fun x => by
        obtain ⟨U, -, hx⟩ := hg.1 x
        exact ⟨U, hx⟩) V c hc
      isSeparated := hsep }

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.app_bijective_of_isIso_restrict {Y Z : Scheme.{u}} (f : Y ⟶ Z) {U : Z.Opens} (h : IsIso (f ∣_ U)) :
    Function.Bijective (f.app U).hom := by
  have h1 : IsIso ((f ∣_ U).app ⊤) := Scheme.Hom.isIso_app _ _ (by
    intro x _
    refine ⟨(inv (f ∣_ U)).base x, ?_⟩
    show ((inv (f ∣_ U)) ≫ (f ∣_ U)) x = x
    rw [IsIso.inv_hom_id]
    rfl)
  change IsIso ((f ∣_ U).appTop) at h1
  rw [morphismRestrict_appTop] at h1
  have h2 : IsIso (f.app (U.ι ''ᵁ ⊤)) := @IsIso.of_isIso_comp_right _ _ _ _ _ (f.app (U.ι ''ᵁ ⊤)) _
    (by rw [eqToHom_op, eqToHom_map]; exact CategoryTheory.instIsIsoEqToHom _) h1
  rw [Scheme.Opens.ι_image_top] at h2
  exact ConcreteCategory.bijective_of_isIso _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.isIso_restrict_of_le (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p) (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsSpecialFiberInput Tr κ δ E X) {U : X.D.Nu.Opens}
    (hU : U ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement (X.D.pushforwardWeightedIdeal δ)) : IsIso (X.D.φ ∣_ U) := by
  have h1 : IsIso ((X.σ ≫ X.D.φ) ∣_ U) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.projection_hypotheses hX).isIso_restrict U hU
  have h2 : IsIso (X.σ ∣_ (X.D.φ ⁻¹ᵁ U)) :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.sigma_hypotheses hRS hX).1.isIso_restrict _ ((X.D.φ.preimage_mono hU).trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.preimage_complement_le X δ))
  rw [morphismRestrict_comp] at h1
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ (X.σ ∣_ (X.D.φ ⁻¹ᵁ U)) (X.D.φ ∣_ U) h2 h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.exists_homogeneous_of_mem_complement {Y : Scheme.{u}} {g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading Y} {I : Y.IdealSheafData} (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.IsHomogeneousIdeal g I)
    {U : Y.affineOpens} (hU : U ∈ g.St) {x : Y} (hxU : x ∈ U.1) (hx : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement I) :
    ∃ (l : ℤ) (a : Γ(Y, U.1)), a ∈ I.ideal U ∧ a ∈ g.wt U l ∧ x ∈ Y.basicOpen a := by
  obtain ⟨k, hk, hxk⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.exists_of_mem_supportComplement hxU hx
  by_contra hn
  push Not at hn
  let M : Ideal Γ(Y, U.1) :=
    Ideal.comap (Y.presheaf.germ U.1 x hxU).hom (IsLocalRing.maximalIdeal (Y.presheaf.stalk x))
  have hS : Ideal.span {s | s ∈ I.ideal U ∧ ∃ l : ℤ, s ∈ g.wt U l} ≤ M := by
    rw [Ideal.span_le]
    rintro s ⟨hs, l, hsl⟩
    show _ ∈ IsLocalRing.maximalIdeal _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← Scheme.mem_basicOpen _ _ _ hxU]
    exact hn l s hs hsl
  have hkM := hS (hI U hU hk)
  change _ ∈ IsLocalRing.maximalIdeal _ at hkM
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← Scheme.mem_basicOpen _ _ _ hxU] at hkM
  exact hkM hxk

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.RestrictionIsomorphisms

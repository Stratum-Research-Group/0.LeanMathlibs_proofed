import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupTowerProperness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.HomogeneousIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.WeightSpaces
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.GradedOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.SupportComplementCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.WeightSpaces
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.WeightSpanOfCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.CoactionOfGrading
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.HomogeneityOfCoaction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.ChartRestriction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.NormalSchemeSections
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.HomogeneityConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.ColoredRegularity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.StepExistenceAndUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupAffineCharts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupAffineChartsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.CoactionOnNormalizedBlowup
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.app_map_eq_map_map_app_comp {W X E : Scheme.{u}} (π : W ⟶ X) (g0 : X ⟶ E) {V : E.Opens} (x : Γ(E, V)) {U1 : X.Opens}
    (hU1 : U1 ≤ g0 ⁻¹ᵁ V) {U' : W.Opens} (h : U' ≤ (π ≫ g0) ⁻¹ᵁ V) (h2 : π ⁻¹ᵁ U1 ≤ U') :
    π.app U1 (X.presheaf.map (homOfLE hU1).op (g0.app V x)) =
      W.presheaf.map (homOfLE h2).op (W.presheaf.map (homOfLE h).op ((π ≫ g0).app V x)) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.app_restrict, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.restrict_restrict]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.normalized_blowup_coaction (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.NormalizedBlowupCarriesCoaction.{u} p := by
  intro s X c hc K hK W ν hN
  have : IsLocallyNoetherian X.V := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.isLocallyNoetherian_windowData X
  have hreg : ∀ x : X.V, IsRegularLocalRing (X.V.presheaf.stalk x) := X.crs.2.2.2.2.1
  have hI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.isHomogeneousIdeal_of_isHomog c hc K hK
  have hg := c.toGrading_isAdmissible hc
  have hN' := hN
  obtain ⟨B, b, ν', hb, hνb, hfin, hWn, UB, -, hiso, hdense⟩ := hN'
  subst hνb
  have : IsReduced W := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isReduced_of_isNormalScheme hWn
  have hsep : IsSeparated (ν' ≫ b) := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.isProper_of_isNormalizedBlowup hN
    infer_instance
  have H : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.IsModificationOver (ν' ≫ b) c.toGrading (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement K) :=
    { grading_ok := hg
      isIso_restrict := fun U hU => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerProperness.isIso_restrict_of_isNormalizedBlowup hN hreg U (fun x hx => hU hx)
      eq_zero_of_restrict_eq_zero := fun V e he => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.eq_zero_of_restrict_eq_zero hb UB hiso hdense (fun x => by
        obtain ⟨U, -, hx⟩ := hg.1 x
        exact ⟨U, hx⟩) V e he
      isSeparated := hsep }
  have hcov : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.GradedOpensCover (ν' ≫ b) c.toGrading (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement K) := by
    intro U hU x hx
    obtain ⟨DB⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.nonempty_blowupAffineCharts hb U
    have hG : Ideal.span {s | s ∈ K.ideal U ∧ ∃ l : ℤ, s ∈ c.toGrading.wt U l} = K.ideal U :=
      le_antisymm (Ideal.span_le.mpr fun s hs => hs.1) (hI U hU)
    obtain ⟨a, ⟨ha, d, had⟩, hxa⟩ := DB.cov _ hG (ν' x) hx
    exact ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.chart_mem_gradedOpens H hWn UB hiso hdense hI hU DB ha had, hxa, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.preimage_chart_le_preimage DB a⟩
  have hgW : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.pulledGrading (ν' ≫ b) c.toGrading (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement K)).IsGradedCover := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.pulledGrading_ok H hcov
  have hHom : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant c.toGrading (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.pulledGrading (ν' ≫ b) c.toGrading (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement K)) (ν' ≫ b) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.pulledGrading_isHom H hcov
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOfGrading _ hgW, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOfGrading_ok hgW, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOfGrading_isHom hgW c hc _ hHom, ?_, ?_⟩
  · intro Er Y0 q g0 hup
    refine ⟨?_, ?_⟩
    · intro w
      obtain ⟨U'', hU'', U, hUa, hx, hle⟩ := hup.1 ((ν' ≫ b) w)
      obtain ⟨V, hV, hwV, hVle⟩ := hcov U'' hU'' w hx
      exact ⟨V, hV, U, hUa, hwV, fun y hy => hle (hVle hy)⟩
    · intro U U' hU' h
      have hle : ∀ U1 : X.V.affineOpens, U1.1 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.supportComplement K → (ν' ≫ b) ⁻¹ᵁ U1.1 ≤ U'.1 →
          U1.1 ≤ g0 ⁻¹ᵁ (q ⁻¹ᵁ U.1) :=
        fun U1 h1 h2 => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.le_of_preimage_le H h1 (h2.trans h)
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOfGrading_weight hgW hU', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOfGrading_weight hgW hU', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOfGrading_weight hgW hU']
      refine ⟨fun e => ?_, ?_, ?_⟩
      · intro U1 hU1 h1 h2
        exact ⟨_, (hup.2 U U1 hU1 (hle U1 h1 h2)).1 e,
          _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.app_map_eq_map_map_app_comp (ν' ≫ b) g0 (q.app U.1 e) (hle U1 h1 h2) h h2⟩
      · intro U1 hU1 h1 h2
        exact ⟨_, (hup.2 U U1 hU1 (hle U1 h1 h2)).2.1,
          _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.app_map_eq_map_map_app_comp (ν' ≫ b) g0 Er.T' (le_top : U1.1 ≤ g0 ⁻¹ᵁ ⊤) le_top h2⟩
      · intro U1 hU1 h1 h2
        exact ⟨_, (hup.2 U U1 hU1 (hle U1 h1 h2)).2.2,
          _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.app_map_eq_map_map_app_comp (ν' ≫ b) g0 Er.w (le_top : U1.1 ≤ g0 ⁻¹ᵁ ⊤) le_top h2⟩
  · intro I hIh V hV z hz l
    obtain ⟨⟨U0, hU0, hVU0⟩, -, -⟩ := id hV
    have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.comap_ideal_on_affine X.V W (ν' ≫ b) I U0 V hVU0
    show (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionMap _ hgW V z).coeff l ∈ (I.comap (ν' ≫ b)).ideal V
    rw [e] at hz ⊢
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coeff_coactionMap_mem_map hgW (c.coaction U0) (hc.2.2.1 U0 hU0) (hc.2.2.2.1 U0 hU0) hV
      ((ν' ≫ b).appLE U0.1 V.1 hVU0).hom (fun a m ha => hHom.2 U0 hU0 V hV hVU0 m a ha) (I.ideal U0)
      (hIh U0 hU0) z hz l

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.CoactionOnNormalizedBlowup

import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.ChartCoverOfNormalFinite
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IntegralClosureIdealComparison
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupAffineCharts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupAffineChartsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IdealIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntegralClosurePowIdealSheaf
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizationAffineCoverSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.NormalizedBlowupBaseChangeSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationBlowupOfPowers
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.normalizationBlowupIntegralClosurePow : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntrinsicIdealBaseChange.NormalizationBlowupIntegralClosurePow.{u} := by
  intro S W _ _ π _ _ K _ hN
  obtain ⟨B, b, ν, hb, hνb, hνf, hWn, UB, -, hiso, hdense⟩ := hN
  subst hνb
  have hbH : _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf b K := hb
  have DB : ∀ U : S.affineOpens, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.BlowupAffineCharts b K U := fun U => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.nonempty_blowupAffineCharts hbH U).some
  obtain ⟨𝒰, h𝒰⟩ : ∃ 𝒰 : Finset S.affineOpens, ∀ x : S, ∃ U ∈ 𝒰, x ∈ (U : S.Opens) := by
    have hc := (isCompact_univ (X := S)).elim_finite_subcover (fun U : S.affineOpens => (U : Set S))
      (fun U => U.1.isOpen) (by
        intro x _
        have hx : x ∈ (⨆ U : S.affineOpens, (U : S.Opens)) := by
          rw [iSup_affineOpens_eq_top S]; trivial
        obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
        exact Set.mem_iUnion.mpr ⟨U, hU⟩)
    obtain ⟨t, ht⟩ := hc
    refine ⟨t, fun x => ?_⟩
    obtain ⟨U, hU, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact ⟨U, hU, hx⟩
  have hG : ∀ U : S.affineOpens, ∃ G : Finset Γ(S, U), Ideal.span (G : Set Γ(S, U)) = K.ideal U := by
    intro U
    have : IsNoetherianRing Γ(S, U) := IsLocallyNoetherian.component_noetherian U
    exact (IsNoetherian.noetherian (K.ideal U))
  choose G hGs using hG
  have : IsFinite ν := hνf
  have hloc := fun U : S.affineOpens => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.exists_chart_cover_of_normal_finite (DB U) hWn UB hiso hdense (G U) (hGs U)
  choose e he using hloc
  refine ⟨𝒰.sup e, fun d hd => ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosurePow (K.comap (ν ≫ b).fromNormalization) d, fun V => ?_, ?_⟩⟩
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosurePow_ideal, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.coe_integralClosureIdeal]
  · show _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf _ _
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.isBlowupAlongIdealSheaf_toNormalization_of_affine_cover (ν ≫ b) _ (𝒰 : Set S.affineOpens) (fun x => ?_) fun U hU => ?_
    · obtain ⟨U, hU, hx⟩ := h𝒰 x
      exact ⟨U, hU, hx⟩
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.comap_integralClosurePow_normalization]
      exact he U d (le_trans (Finset.le_sup hU) hd)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.NormalizationBlowupOfPowers

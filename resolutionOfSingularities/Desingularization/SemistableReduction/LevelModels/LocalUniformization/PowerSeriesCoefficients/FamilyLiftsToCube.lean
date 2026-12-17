import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LiftedPresentationFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

namespace FamilyLiftsToCube
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem pullback_pullbackIdeal_eq_span_of_dominates (hV : VarietyProperties vk) (i : K →ₐ[k] K') {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {π : IdealSheaf vk K}
    {X' : ModelSpace vk K'} (hX' : IsSeparatedVariety X') {π' : IdealSheaf vk K'} (hπ' : π' = pullbackIdeal i X π)
    {R₁ : Subalgebra vk.integer K} (hR₁ : R₁ ∈ X) {R' : Subalgebra vk.integer K'} (hR' : R' ∈ X') (hl : IsLocalSubalgebra R')
    (hd : Dominates R' (R₁.map (i.restrictScalars vk.integer))) {g : K} (hπ : π R₁ = span R₁ {g}) :
    pullback X' π' R' = span R' {i g} := by
  rw [pullback_eq_span hV hX' hR' hl, hπ']
  unfold pullbackIdeal
  rw [span_span]
  apply le_antisymm
  · apply span_subset_of_subset_span
    rintro _ ⟨R, hRX, hdR, f, hf, rfl⟩
    have e : R = R₁ := hV.dom_eq hX hRX hR₁ (isLocalSubalgebra_comap i hl) (dominates_comap i hdR) (dominates_comap i hd)
    subst e
    rw [hπ] at hf
    obtain ⟨r, hr, rfl⟩ := mem_span_singleton.mp hf
    exact mem_span_singleton.mpr ⟨i r, hd.1 ⟨r, hr, rfl⟩, map_mul i r g⟩
  · apply span_mono
    rintro _ rfl
    exact ⟨R₁, hR₁, hd, g, by rw [hπ]; exact subset_span _ _ rfl, rfl⟩

theorem hasCoeffsIn_span_mapCoeffs_C_mul (i : K →ₐ[k] K') {n : ℕ} (u : MvPowerSeries (Fin n) K) {R₁ : Subalgebra vk.integer K}
    {R' : Subalgebra vk.integer K'} (hu : HasCoeffsIn (R₁ : Set K) u) (hRR : R₁.map (i.restrictScalars vk.integer) ≤ R') (g : K) :
    HasCoeffsIn (span R' {i g}) (mapCoeffs i (C g * u)) := by
  intro d
  rw [coeff_mapCoeffs, coeff_C_mul, map_mul]
  exact mem_span_singleton.mpr ⟨i (coeff d u), hRR ⟨_, hu d, rfl⟩, mul_comm _ _⟩

end FamilyLiftsToCube

open Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FamilyLiftsToCube in
theorem familyLiftsToCube (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hKp : CoeffPreservationProperties vk)
    (hSA : CoeffSpanProperties vk) (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (hAB : CarrierBaseChange vk) (hChF : ChainProperties vk) (hCubeChartsOverPrincipal : CubeChartsOverPrincipalChart vk) : FamilyLiftsToCube vk := by
  intro A K' _ _ i ι _ v N j' F' hQ hX hπ m hm
  obtain ⟨m', lab, A₁, gs, P1, P2, P3, P4, P5, P6, P7, P8, P9⟩ :=
    exists_liftedPresentationFamily hB hV hKp hSA hPowerSeriesExtension hAB hChF hCubeChartsOverPrincipal A i ι v N F' hQ hX m hm
  have hpull : ∀ s, ∀ R' ∈ F'.X, R' ∈ spec (m'.A s) → ∃ R₁ ∈ spec (A₁ s), Dominates R' (R₁.map (i.restrictScalars vk.integer)) ∧
      IsLocalizationOf (m'.A s) R' ∧ pullback F'.X F'.π R' = span R' {i (gs s)} := by
    intro s R' hR' hs
    obtain ⟨hl, hlo⟩ := hB.spec_iff.mp hs
    rw [P2 s] at hs
    obtain ⟨-, R₁, hR₁, hd⟩ := hs
    have hR₁X : R₁ ∈ A.F.X := (m.chart (lab s)).2.1 (P3 s hR₁)
    exact ⟨R₁, hR₁, hd, hlo, pullback_pullbackIdeal_eq_span_of_dominates hV i A.F.var F'.var hπ hR₁X hR' hl hd (P4 s R₁ hR₁)⟩
  refine ⟨m', fun R' hR' => ⟨?_, ?_⟩, ?_, ?_, P9⟩
  · intro p' hp'
    rw [hChF.at_iff m' F'.var hR'] at hp'
    obtain ⟨s, rfl, hs⟩ := hp'
    rw [P2 s] at hs
    obtain ⟨-, R₁, hR₁, hd⟩ := hs
    refine ⟨m.p (lab s), ⟨lab s, rfl, R₁, P3 s hR₁, dominates_comap i hd⟩, ?_⟩
    rw [P1 s]; exact extendsPresentationFixingVars_liftPresentation hPowerSeriesExtension i v N hQ _
  · intro p hp
    have hR'm : R' ∈ cubeModelSpace i A.F.X A.F.π v N := hX ▸ hR'
    obtain ⟨R, hRX, hdom, hspec⟩ := hR'm
    have hl : IsLocalSubalgebra R' := (hB.spec_iff.mp hspec).1
    rw [hChF.at_dom m A.F.var hRX (isLocalSubalgebra_comap i hl) (dominates_comap i hdom), hChF.at_iff m A.F.var hRX] at hp
    obtain ⟨l, rfl, hRl⟩ := hp
    obtain ⟨s, rfl, hRs⟩ := P8 l R hRl
    refine ⟨m'.p s, ⟨s, rfl, R', ?_, dominates_refl R'⟩, ?_⟩
    · rw [P2 s]; exact ⟨hX ▸ hR', R, hRs, hdom⟩
    · rw [P1 s]; exact extendsPresentationFixingVars_liftPresentation hPowerSeriesExtension i v N hQ _
  · intro R' hR' p' hp' f hf
    rw [hChF.at_iff m' F'.var hR'] at hp'
    obtain ⟨s, rfl, hs⟩ := hp'
    obtain ⟨R₁, hR₁, hd, hlo, hpe⟩ := hpull s R' hR' hs
    rw [hpe] at hf ⊢
    have hk : MapsCoeffsInto (m'.p s).τ (R' : Set K') := hKp.kloc (m'.p s).τ (m'.p s).id0 (P7 s) hlo
    have hgen : ∀ x ∈ ({i (gs s)} : Set K'), HasCoeffsIn (span R' {i (gs s)}) ((m'.p s).τ x) := by
      rintro x rfl
      rw [P1 s, liftPresentation_expansion_map]
      obtain ⟨u, hu, -, hτ⟩ := P6 s
      rw [hτ]
      exact hasCoeffsIn_span_mapCoeffs_C_mul i u (fun d => (hB.spec_iff.mp hR₁).2.1 (hu d)) hd.1 (gs s)
    intro d
    exact mem_integralClosureIdeal_of_mem_span (by rw [span_span]; exact hKp.kspan (m'.p s).τ hk hgen f hf d)
  · intro s R' hR'
    rw [P1 s, liftPresentation_radius]
    have hmono := A.c.rad m hm (lab s)
    have hR'X : R' ∈ F'.X := (m'.chart s).2.1 hR'
    obtain ⟨R₁, hR₁, hd, -, hpe⟩ := hpull s R' hR'X hR'
    have hR₁m := P3 s hR₁
    have hT := hmono R₁ hR₁m
    have hR₁X : R₁ ∈ A.F.X := (m.chart (lab s)).2.1 hR₁m
    have hp1 : pullback A.F.X A.F.π R₁ = span R₁ {gs s} := by
      rw [pullback_eq_span hV A.F.var hR₁X (hB.spec_iff.mp hR₁m).1, P4 s R₁ hR₁, span_span]
    have hg : gs s ∈ radical R₁ {(m.p (lab s)).T} := hT.2.2 (by rw [hp1]; exact subset_span _ _ rfl)
    obtain ⟨hgR, n, hn⟩ := hg
    obtain ⟨t, ht, he⟩ := mem_span_singleton.mp hn
    refine ⟨hd.1 ⟨_, hT.1, rfl⟩, fun h0 => hT.2.1 ((map_eq_zero_iff i i.toRingHom.injective).mp h0), ?_⟩
    rw [hpe]
    intro y hy
    obtain ⟨r, hr, rfl⟩ := mem_span_singleton.mp hy
    refine ⟨R'.mul_mem hr (hd.1 ⟨_, hgR, rfl⟩), n, mem_span_singleton.mpr ⟨r ^ n * i t,
      R'.mul_mem (R'.pow_mem hr n) (hd.1 ⟨t, ht, rfl⟩), ?_⟩⟩
    rw [mul_pow, ← map_pow, he, map_mul]; ring

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies

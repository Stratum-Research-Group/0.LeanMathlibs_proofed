import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.CubeFamilyLiftExistence
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

namespace CubeFamilyLifts
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem pull_eq_span_map_of_eq_span (hV : NormalVarietyProperties k) (i : K →ₐ[k] K') {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {π : Desingularization.LogRegularModels.IdealSheaf k K}
    {X' : Desingularization.LogRegularModels.Model k K'} (hX' : Desingularization.LogRegularModels.IsNormalVariety X') {π' : Desingularization.LogRegularModels.IdealSheaf k K'} (hπ' : π' = pullAlong i X π)
    {R₁ : Subalgebra k K} (hR₁ : R₁ ∈ X) {R' : Subalgebra k K'} (hR' : R' ∈ X') (hl : IsLocalSubalgebra R')
    (hd : Desingularization.LogRegularModels.Dominates R' (R₁.map i)) {g : K} (hπ : π R₁ = Desingularization.LogRegularModels.spanIn R₁ {g}) :
    Desingularization.LogRegularModels.pullback X' π' R' = Desingularization.LogRegularModels.spanIn R' {i g} := by
  rw [pull_eq_spanIn hV hX' hR' hl, hπ']
  unfold pullAlong
  rw [spanIn_spanIn]
  apply le_antisymm
  · apply spanIn_subset_of_subset
    rintro _ ⟨R, hRX, hdR, f, hf, rfl⟩
    have e : R = R₁ := hV.dom_eq hX hRX hR₁ (isLocalSubalgebra_comap i hl) (dominates_comap_of_dominates_map i hdR) (dominates_comap_of_dominates_map i hd)
    subst e
    rw [hπ] at hf
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.mp hf
    exact mem_spanIn_singleton.mpr ⟨i r, hd.1 ⟨r, hr, rfl⟩, map_mul i r g⟩
  · apply spanIn_mono
    rintro _ rfl
    exact ⟨R₁, hR₁, hd, g, by rw [hπ]; exact subset_spanIn _ _ rfl, rfl⟩

theorem hasCoeffsIn_span_mapCoeffs_C_mul (i : K →ₐ[k] K') {n : ℕ} (u : MvPowerSeries (Fin n) K) {R₁ : Subalgebra k K}
    {R' : Subalgebra k K'} (hu : HasCoeffsIn (R₁ : Set K) u) (hRR : R₁.map i ≤ R') (g : K) :
    HasCoeffsIn (Desingularization.LogRegularModels.spanIn R' {i g}) (mapCoeffs i (C g * u)) := by
  intro d
  rw [coeff_mapCoeffs, coeff_C_mul, map_mul]
  exact mem_spanIn_singleton.mpr ⟨i (coeff d u), hRR ⟨_, hu d, rfl⟩, mul_comm _ _⟩

end CubeFamilyLifts

open Desingularization.SemistableReduction.BallFamilies.CubeFamilyLifts in
theorem cubeFamilyLifts (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hKp : CoeffPreservationProperties k)
    (hSA : CoeffSpanProperties k) (hDeformationExtension : DeformationExtensionProperties k) (hAB : CarrierBaseChange k) (hChF : PresentationChainWordProperties k) (hCubeChartsOverPrincipal : CubeChartsOverPrincipalChart k) : CubeFamilyLifts k := by
  intro A K' _ _ i ι _ v N j' F' hQ hX hπ m hm
  obtain ⟨m', lab, A₁, gs, P1, P2, P3, P4, P5, P6, P7, P8⟩ :=
    exists_cube_family_lift hB hV hKp hSA hDeformationExtension hAB hChF hCubeChartsOverPrincipal A i ι v N F' hQ hX m hm
  have hpull : ∀ s, ∀ R' ∈ F'.X, R' ∈ Desingularization.LogRegularModels.spec (m'.A s) → ∃ R₁ ∈ Desingularization.LogRegularModels.spec (A₁ s), Desingularization.LogRegularModels.Dominates R' (R₁.map i) ∧
      IsLocalizationOf (m'.A s) R' ∧ Desingularization.LogRegularModels.pullback F'.X F'.π R' = Desingularization.LogRegularModels.spanIn R' {i (gs s)} := by
    intro s R' hR' hs
    obtain ⟨hl, hlo⟩ := hB.spec_iff.mp hs
    rw [P2 s] at hs
    obtain ⟨-, R₁, hR₁, hd⟩ := hs
    have hR₁X : R₁ ∈ A.F.X := (m.chart (lab s)).2.1 (P3 s hR₁)
    exact ⟨R₁, hR₁, hd, hlo, pull_eq_span_map_of_eq_span hV i A.F.var F'.var hπ hR₁X hR' hl hd (P4 s R₁ hR₁)⟩
  refine ⟨m', fun R' hR' => ⟨?_, ?_⟩, ?_, ?_⟩
  · intro p' hp'
    rw [hChF.at_iff m' F'.var hR'] at hp'
    obtain ⟨s, rfl, hs⟩ := hp'
    rw [P2 s] at hs
    obtain ⟨-, R₁, hR₁, hd⟩ := hs
    refine ⟨m.p (lab s), ⟨lab s, rfl, R₁, P3 s hR₁, dominates_comap_of_dominates_map i hd⟩, ?_⟩
    rw [P1 s]; exact inducesFixing_liftPresentation hDeformationExtension i v N hQ _
  · intro p hp
    have hR'm : R' ∈ cubeExtensionSpace i A.F.X A.F.π v N := hX ▸ hR'
    obtain ⟨R, hRX, hdom, hspec⟩ := hR'm
    have hl : IsLocalSubalgebra R' := (hB.spec_iff.mp hspec).1
    rw [hChF.at_dom m A.F.var hRX (isLocalSubalgebra_comap i hl) (dominates_comap_of_dominates_map i hdom), hChF.at_iff m A.F.var hRX] at hp
    obtain ⟨l, rfl, hRl⟩ := hp
    obtain ⟨s, rfl, hRs⟩ := P8 l R hRl
    refine ⟨m'.p s, ⟨s, rfl, R', ?_, dominates_refl R'⟩, ?_⟩
    · rw [P2 s]; exact ⟨hX ▸ hR', R, hRs, hdom⟩
    · rw [P1 s]; exact inducesFixing_liftPresentation hDeformationExtension i v N hQ _
  · intro R' hR' p' hp' f hf
    rw [hChF.at_iff m' F'.var hR'] at hp'
    obtain ⟨s, rfl, hs⟩ := hp'
    obtain ⟨R₁, hR₁, hd, hlo, hpe⟩ := hpull s R' hR' hs
    rw [hpe] at hf ⊢
    have hk : PreservesCoeffs (m'.p s).τ (R' : Set K') := hKp.kloc (m'.p s).τ (m'.p s).id0 (P7 s) hlo
    have hgen : ∀ x ∈ ({i (gs s)} : Set K'), HasCoeffsIn (Desingularization.LogRegularModels.spanIn R' {i (gs s)}) ((m'.p s).τ x) := by
      rintro x rfl
      rw [P1 s, liftPresentation_expand_map]
      obtain ⟨u, hu, -, hτ⟩ := P6 s
      rw [hτ]
      exact hasCoeffsIn_span_mapCoeffs_C_mul i u (fun d => (hB.spec_iff.mp hR₁).2.1 (hu d)) hd.1 (gs s)
    intro d
    exact mem_integralClosure_of_mem_spanIn (by rw [spanIn_spanIn]; exact hKp.kspan (m'.p s).τ hk hgen f hf d)
  · intro s
    rw [P1 s, liftPresentation_radius]
    rcases A.c.rad m hm (lab s) with h0 | hmono
    · left; rw [h0, map_zero]
    · right
      intro R' hR'
      have hR'X : R' ∈ F'.X := (m'.chart s).2.1 hR'
      obtain ⟨R₁, hR₁, hd, -, hpe⟩ := hpull s R' hR'X hR'
      have hR₁m := P3 s hR₁
      have hT := hmono R₁ hR₁m
      have hR₁X : R₁ ∈ A.F.X := (m.chart (lab s)).2.1 hR₁m
      have hp1 : Desingularization.LogRegularModels.pullback A.F.X A.F.π R₁ = Desingularization.LogRegularModels.spanIn R₁ {gs s} := by
        rw [pull_eq_spanIn hV A.F.var hR₁X (hB.spec_iff.mp hR₁m).1, P4 s R₁ hR₁, spanIn_spanIn]
      have hg : gs s ∈ Desingularization.LogRegularModels.radical R₁ {(m.p (lab s)).T} := hT.2.2 (by rw [hp1]; exact subset_spanIn _ _ rfl)
      obtain ⟨hgR, n, hn⟩ := hg
      obtain ⟨t, ht, he⟩ := mem_spanIn_singleton.mp hn
      refine ⟨hd.1 ⟨_, hT.1, rfl⟩, fun h0 => hT.2.1 ((map_eq_zero_iff i i.toRingHom.injective).mp h0), ?_⟩
      rw [hpe]
      intro y hy
      obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.mp hy
      refine ⟨R'.mul_mem hr (hd.1 ⟨_, hgR, rfl⟩), n, mem_spanIn_singleton.mpr ⟨r ^ n * i t,
        R'.mul_mem (R'.pow_mem hr n) (hd.1 ⟨t, ht, rfl⟩), ?_⟩⟩
      rw [mul_pow, ← map_pow, he, map_mul]; ring

end Desingularization.SemistableReduction.BallFamilies

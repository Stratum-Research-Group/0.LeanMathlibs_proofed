import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.Normalization
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.LevelBlowupSemistable
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.SpreadOutAtLevel
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IdealLevelForm
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.SpreadNormalizedBlowup
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem normalizedBlowupSemistable_of_semistableUniformizerRadical (hRed : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SemistableUniformizerRadical.{u}) (hLS : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelBlowupSemistable.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupSemistable.{u} := by
  intro p _ kk _ _ _ g hR h K _ _ V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L k 𝔨 hL2 hS hO hRam hk hI hJ i
  obtain ⟨hLev, hSS⟩ := hLS p kk g hR h K V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L k 𝔨 hL2 hS hO hRam hk hI hJ i
  obtain ⟨s⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.spreadOutExistsAtLevel kk g (K i) (L i) (V i) (hV i) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.spaceIsOfLevel_mono (hRam.1 i) (hS.2.1 i).1)
  obtain ⟨𝔍, h𝔍, -, hD⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.idealLevelFormExists kk g (K i) (L i) (V i) s (𝔨 i) (hV i) (hJ i).1 (hJ i).2 hLev
  have hred : ∀ S' ∈ Desingularization.LogRegularModels.normalizedBlowup s.𝒳 𝔍, ∀ (y : (L i).formField) (m : ℕ), y ∈ S' → y ^ m ∈ Desingularization.LogRegularModels.spanIn S' {(L i).formUniformizer} → 0 < m →
      y ∈ Desingularization.LogRegularModels.spanIn S' {(L i).formUniformizer} := by
    intro S' hS' y m hy hym hm
    by_cases hv : (L i).formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S'
    · exact hRed p kk (L i).formField (L i).formUniformizer S' (hSS s 𝔍 h𝔍 hD S' hS' hv).1 (hSS s 𝔍 h𝔍 hD S' hS' hv).2 y m hy hym hm
    · obtain ⟨S, hS𝒳, j, -, -, A, -, -, hdom⟩ := hS'
      have hp : (L i).formUniformizer ∈ S' := hdom.1 (s.pin S hS𝒳)
      have hu : Desingularization.LogRegularModels.IsUnitIn S' (L i).formUniformizer := by
        by_contra hnu; exact hv ⟨hp, hnu⟩
      have : y = (⟨y * ((L i).formUniformizer)⁻¹, S'.mul_mem hy hu.2.2⟩ : S') • (L i).formUniformizer := by
        show y = y * ((L i).formUniformizer)⁻¹ * (L i).formUniformizer
        rw [mul_assoc, inv_mul_cancel₀ hu.2.1, mul_one]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  obtain ⟨s', hs'⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.normalizedBlowup_spreadsOut_of_reducedFiber kk g (K i) (L i) (V i) s (𝔨 i) 𝔍 (hV i) (hJ i).1 h𝔍 hD hred
  refine ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isSeparatedVariety_normalizedBlowup p (hV i) (𝔨 i) s', s'.cov, fun R hRn hRv => ⟨s'.lev R hRn hRv, ?_⟩⟩
  have hmem : (L i).comapSubalgebra R ∈ Desingularization.LogRegularModels.normalizedBlowup s.𝒳 𝔍 := hs' ▸ s'.sub R hRn
  refine (hSS s 𝔍 h𝔍 hD _ hmem ⟨?_, ?_⟩).2
  · show (L i).incl (L i).formUniformizer ∈ R
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_formUniformizer]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_subalgebra g R _ (L i).lt.le
  · rintro ⟨-, -, hinv⟩
    have hinv' : (algebraMap g.Eb (K i) (L i).ϖ)⁻¹ ∈ R := by
      have : (L i).incl ((L i).formUniformizer)⁻¹ ∈ R := hinv
      rwa [map_inv₀, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_formUniformizer] at this
    obtain ⟨N, e, he, hN⟩ := (L i).exists_uniformizer_pow_eq_mul
    apply hRv.2
    refine ⟨hRv.1, (map_ne_zero _).2 g.π_ne, ?_⟩
    have h1 : (algebraMap g.Eb (K i) g.π)⁻¹ = algebraMap g.Eb (K i) e * ((algebraMap g.Eb (K i) (L i).ϖ)⁻¹) ^ N := by
      have hπ : algebraMap g.Eb (K i) g.π ≠ 0 := (map_ne_zero _).2 g.π_ne
      have hϖ : algebraMap g.Eb (K i) (L i).ϖ ≠ 0 := (map_ne_zero _).2 (L i).ne
      have h2 : algebraMap g.Eb (K i) (L i).ϖ ^ N = algebraMap g.Eb (K i) g.π * algebraMap g.Eb (K i) e := by
        rw [← map_pow, hN, map_mul]
      rw [inv_pow, h2]
      have he0 : algebraMap g.Eb (K i) e ≠ 0 := by
        intro h0; rw [h0, mul_zero] at h2; exact pow_ne_zero N hϖ h2
      field_simp
    rw [h1]
    exact R.mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_subalgebra g R e he) (R.pow_mem hinv' N)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

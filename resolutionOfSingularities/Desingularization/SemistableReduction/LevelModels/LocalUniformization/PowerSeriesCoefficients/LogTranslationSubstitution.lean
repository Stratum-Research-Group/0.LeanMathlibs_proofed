import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LogTranslation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FieldOfDefinitionAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FieldOfDefinitionPreservation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartTrdeg
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeTaylorMapsSubstitution
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_mapCoeffs_logTranslation_eq_subst_of_mem_spec (hB : SpecLocalizationProperties vk) (hNF : NormalizationFinite vk) (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (hK : CoeffPreservationProperties vk) (hBallPresentationProperties : BallPresentationProperties vk)
    (hST : LogSubmersiveTaylorSubstitution vk) (hTL : TranslationMapsFieldOfDefinitionToPowerSeries vk) (i : K →ₐ[k] K') {ι : Type} [Fintype ι] (v : ι → K') (N : ι → ℕ) (R : Subalgebra vk.integer K)
    (π : IdealSheaf vk K) (g : K) (π' : IdealSheaf vk K') (hQ : IsCubeVariables i v N) (hR : IsPoint R) (hg : g ∈ R) (hg0 : g ≠ 0)
    (hπ : π R = span R {g}) (R' : Subalgebra vk.integer K') (hR's : R' ∈ spec (cubeChartOfGenerator i R g v N))
    (hd : Dominates R' (R.map (i.restrictScalars vk.integer))) (hπ' : π' R' = span R' {i g})
    (L : LogCoordinates R (π R)) (L' : LogCoordinates R' (π' R'))
    (τ : K →ₐ[k] MvPowerSeries (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) K)
    (τ' : K' →ₐ[k] MvPowerSeries (Fin L'.r ⊕ Fin L'.c ⊕ Fin L'.d) K')
    (hτ0 : ∀ f, constantCoeff (τ f) = f) (hτT : IsLogTranslation L 1 τ) (hτ'0 : ∀ f, constantCoeff (τ' f) = f)
    (hτ'T : IsLogTranslation L' 1 τ') :
    ∃ c : (Fin L'.r ⊕ Fin L'.c ⊕ Fin L'.d) → MvPowerSeries (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) K',
      (∀ l, HasCoeffsIn R' (c l) ∧ constantCoeff (c l) = 0) ∧ ∀ f, mapCoeffs i (τ f) = subst c (τ' (i f)) := by
  obtain ⟨A₀, hA₀, hA₀R, -, hR', hspec⟩ := exists_affineChart_mem_spec_normalization_adjoinCubeCoordinates hB hNF i v N R g hQ hR hg R' hR's hd
  have hL := isLogCoordSystem_of_isLogTranslation hBallPresentationProperties π R g hR hg hg0 hπ L τ hτ0 hτT
  have hig : i g ∈ R' := hd.1 ⟨g, hg, rfl⟩
  have hig0 : i g ≠ 0 := (map_ne_zero i).mpr hg0
  have hπR' : π' R' ⊆ R' := by rw [hπ']; exact span_singleton_subset hig
  have hπne' : ∃ f ∈ π' R', f ≠ 0 := ⟨i g, by rw [hπ']; exact self_mem_span_singleton _, hig0⟩
  have hgM : g ∈ monomials π R := ⟨hg, hg0, by
    rw [hπ]; intro f hf; exact ⟨span_singleton_subset hg hf, 1, by rw [pow_one]; exact hf⟩⟩
  obtain ⟨u, hu, -, hug⟩ := hL.scales g hgM
  let ψ₀ : K →ₐ[k] MvPowerSeries (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) K' := (mapAlgHom i _).comp τ
  obtain ⟨ψ, hψm, hψi, hψv⟩ := hPowerSeriesExtension.ext i v ψ₀ (fun a => C (v a)) hQ.2.1 hQ.2.2
    (fun f => by simp only [ψ₀, AlgHom.comp_apply, constantCoeff_mapAlgHom, hτ0])
    (fun a => by simp)
  have hqchg : cubeChartOfGenerator i R g v N ≤ R' := (hB.spec_iff.mp hR's).2.1
  have hv : ∀ a, v a ∈ R' := fun a =>
    hqchg (le_normalization (adjoinCubeCoordinates i R g v N) (Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩))))
  have hgv : ∀ a, i g ^ N a / v a ∈ R' := fun a =>
    hqchg (le_normalization (adjoinCubeCoordinates i R g v N) (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)))
  have hv0 : ∀ a, v a ≠ 0 := fun a => hQ.2.1.ne_zero a
  have hmapu : HasCoeffsIn (R' : Set K') (mapAlgHom i _ u) := hasCoeffsIn_mapAlgHom i hd.1 hu
  have hψg : ψ (i g) = C (i g) * mapAlgHom i _ u := by
    rw [hψi]; simp only [ψ₀, AlgHom.comp_apply, hug, map_mul, mapAlgHom_C]
  have hgen : ∀ f ∈ ((A₀.map (i.restrictScalars vk.integer) : Set K') ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a)),
      HasCoeffsIn (R' : Set K') (ψ f) := by
    rintro f ((⟨a, ha, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    · show HasCoeffsIn (R' : Set K') (ψ (i a))
      rw [hψi]; exact hasCoeffsIn_mapAlgHom i hd.1 (hL.keeps a (hA₀R ha))
    · rw [hψv]; exact hasCoeffsIn_C R' (hv a)
    · have hCv : (C (v a) : MvPowerSeries (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) K') * C (v a)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ (hv0 a), map_one]
      have he : ψ (i g ^ N a / v a) = C (i g ^ N a / v a) * (mapAlgHom i _ u) ^ N a := by
        calc ψ (i g ^ N a / v a) = ψ (i g ^ N a / v a) * (C (v a) * C (v a)⁻¹) := by rw [hCv, mul_one]
          _ = ψ (i g ^ N a / v a * v a) * C (v a)⁻¹ := by rw [map_mul, hψv, mul_assoc]
          _ = ψ (i g) ^ N a * C (v a)⁻¹ := by rw [div_mul_cancel₀ _ (hv0 a), map_pow]
          _ = C (i g ^ N a / v a) * (mapAlgHom i _ u) ^ N a := by
            rw [hψg, mul_pow, ← map_pow, div_eq_mul_inv, map_mul]; ring
      rw [he]
      exact hasCoeffsIn_C_mul R' (hgv a) (hasCoeffsIn_pow R' hmapu _)
  have hKq : ∀ f ∈ adjoinCubeCoordinates i A₀ g v N, HasCoeffsIn (R' : Set K') (ψ f) := fun f hf => hK.kadjoin ψ hgen f hf
  have hKeep : MapsCoeffsInto ψ (R' : Set K') :=
    hBallPresentationProperties.into ψ (adjoinCubeCoordinates i A₀ g v N) R' R' hψm hR' (isFractionSubalgebra_adjoinCubeCoordinates i A₀ g v N hQ hA₀.2.1) hKq hspec le_rfl
  have hs : ∀ f ∈ span R' {i g}, HasCoeffsIn (span R' {i g}) (ψ f) := by
    refine hK.kspan ψ hKeep ?_
    rintro f rfl d
    rw [hψg, coeff_C_mul]
    exact mem_span_singleton.mpr ⟨coeff d (mapAlgHom i _ u), hmapu d, by ring⟩
  have hrad : ∀ f ∈ π' R', HasCoeffsIn (radical R' (π' R')) (ψ f) := by
    intro f hf d
    rw [hπ'] at hf ⊢
    have h1 := hs f hf d
    exact ⟨span_singleton_subset hig h1, 1, by rw [pow_one]; exact Submodule.subset_span h1⟩
  have hψlev : MapsFieldOfDefinitionToPowerSeries vk ⇑ψ := by
    classical
    obtain ⟨A_, hA_, -⟩ := hR
    obtain ⟨K₀, hK₀, hτK⟩ := hTL _ _ τ hL.move hL.tr hL.sep (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters.essFiniteType_of_fg_of_eq_div A_ hA_.1 hA_.2.1)
    refine mapsFieldOfDefinitionToPowerSeries_of_generators ψ hψm (isFieldOfDefinition_cube vk i ι v N hQ K₀ hK₀) _ le_rfl ?_
    rintro f (⟨a, ha, rfl⟩ | ⟨a, rfl⟩) d
    · rw [hψi]
      show coeff d (mapAlgHom i _ (τ a)) ∈ _
      rw [mapAlgHom_apply, coeff_mapCoeffs]
      exact Subfield.subset_closure (Or.inl ⟨_, hτK a ha d, rfl⟩)
    · rw [hψv, coeff_C]
      split_ifs
      · exact Subfield.subset_closure (Or.inr ⟨a, rfl⟩)
      · exact Subfield.zero_mem _
  let s : PowerSeriesExpansion K' := ⟨Fin L.r ⊕ Fin L.c ⊕ Fin L.d, inferInstance, ψ⟩
  obtain ⟨c, hcN, hc⟩ := (hST π' R' L' τ' hR' hπR' hπne' hτ'0 hτ'T s ψ (fun _ => rfl) hψm hψlev hKeep hrad).1
  refine ⟨c, hcN, fun f => ?_⟩
  rw [← mapAlgHom_apply, ← hc, hψi]
  rfl

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeTaylorMapsSubstitution

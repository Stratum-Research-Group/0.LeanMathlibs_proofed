import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ActionUnitsOfMonomials
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushTowers
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AtlasOfAllCharts
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace ExistsGradedTrivialExtension

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem restrictValuation_normValuation_apply (K : IntermediateField k Ω) (f : K) : restrictValuation (normValuation Ω) K f = ‖(f : Ω)‖₊ := by
  simp [restrictValuation, NormedField.valuation_apply]

theorem isIsometricPoint_val (K : IntermediateField k Ω) : IsIsometricPoint (restrictValuation (normValuation Ω) K) K.val :=
  fun f => (restrictValuation_normValuation_apply K f).symm

noncomputable def atlasOfCharts {K : IntermediateField k Ω} (𝒜 : ValuationAtlas k K (restrictValuation (normValuation Ω) K))
    (eq : 𝒜.ι ≃ ValuationChart (normValuation Ω) K) (hR : ∀ i, 𝒜.R i = chartSubring (eq i))
    (hle : ∀ i j, 𝒜.le i j ↔ (eq i).IsRefinedBy (eq j)) : ValuationAtlas k K (restrictValuation (normValuation Ω) K) := by
  have hR' : ∀ C, 𝒜.R (eq.symm C) = chartSubring C := fun C => by rw [hR, eq.apply_symm_apply]
  have hle' : ∀ C D, 𝒜.le (eq.symm C) (eq.symm D) ↔ C.IsRefinedBy D := fun C D => by
    rw [hle, eq.apply_symm_apply, eq.apply_symm_apply]
  exact
  { ι := ValuationChart (normValuation Ω) K
    R := chartSubring
    X := fun C => 𝒜.X (eq.symm C)
    le := fun C D => C.IsRefinedBy D
    le_refl := fun C => (hle' C C).1 (𝒜.le_refl _)
    le_trans := fun a b c h1 h2 => (hle' a c).1 (𝒜.le_trans _ _ _ ((hle' a b).2 h1) ((hle' b c).2 h2))
    k_mem := fun C c => by rw [← hR' C]; exact 𝒜.k_mem _ c
    R_le := fun C => by rw [← hR' C]; exact 𝒜.R_le _
    inv_mem := fun C => by rw [← hR' C]; exact 𝒜.inv_mem _
    normal := fun C => by rw [← hR' C]; exact 𝒜.normal _
    X_mem := fun C => by rw [← hR' C]; exact 𝒜.X_mem _
    gens := fun C => by rw [← hR' C]; exact 𝒜.gens _
    le_R := fun C D h => by rw [← hR' C, ← hR' D]; exact 𝒜.le_R _ _ ((hle' C D).2 h)
    le_X := fun C D h => by rw [← hR' D]; exact 𝒜.le_X _ _ ((hle' C D).2 h)
    den := fun C D h => by rw [← hR' C, ← hR' D]; exact 𝒜.den _ _ ((hle' C D).2 h)
    elu := fun C Ψ h0 => by
      obtain ⟨j, h1, h2⟩ := 𝒜.elu (eq.symm C) Ψ h0
      refine ⟨eq j, (hle' C (eq j)).1 (by rwa [eq.symm_apply_apply]), ?_⟩
      rw [← hR j, eq.symm_apply_apply]
      exact h2 }

theorem containsGaussPoints_of_isLargeExtension (hB : IsLargeExtension k Ω) (K : IntermediateField k Ω) (C : ValuationChart (normValuation Ω) K) :
    ContainsGaussPoints k (restrictValuation (normValuation Ω) K) Ω := by
  have htr : Algebra.trdeg k K < Cardinal.aleph0 := by
    rw [← C.dim_eq]; exact Cardinal.natCast_lt_aleph0
  refine ⟨⟨K.val, isIsometricPoint_val K⟩, fun P hP e => ?_⟩
  have hPn : ∀ z : K, ‖P z‖ = ‖(z : Ω)‖ := fun z => by
    have := hP z; rw [restrictValuation_normValuation_apply] at this; exact congrArg (fun r : ℝ≥0 => (r : ℝ)) this
  obtain ⟨j, hj, hjP⟩ := hB.ext K htr P hPn
  obtain ⟨b, hb1, hb2⟩ := hB.gauss K htr e 1 (fun _ => one_pos)
  refine ⟨fun i => j (b i), fun i => ?_, fun p d => ?_⟩
  · rw [hj]
    have := hb1 i
    rw [NormedField.valuation_apply] at this
    have h2 : ‖b i‖ = 1 := by simpa using congrArg (fun r : ℝ≥0 => (r : ℝ)) this
    exact h2.le
  · have key : (j : Ω →+* Ω) (eval₂ ((K.val : K →+* Ω).comp (restrictValuation (normValuation Ω) K).integer.subtype) b p) =
        evalPoint (restrictPoint P (restrictValuation (normValuation Ω) K).integer) (fun i => j (b i)) p := by
      simp only [evalPoint, coe_eval₂Hom]
      rw [MvPolynomial.eval₂_comp_left]
      congr 1
      ext z
      simp [restrictPoint, hjP]
    rw [← key, RingHom.coe_coe, hj]
    have h := hb2 (MvPolynomial.map (restrictValuation (normValuation Ω) K).integer.subtype p) d
    rw [MvPolynomial.eval₂_map, MvPolynomial.coeff_map] at h
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one,
      NormedField.valuation_apply] at h
    have h' : ‖(((p.coeff d : (restrictValuation (normValuation Ω) K).integer) : K) : Ω)‖ ≤
        ‖eval₂ ((K.val : K →+* Ω).comp (restrictValuation (normValuation Ω) K).integer.subtype) b p‖ := by
      exact_mod_cast h
    have hl : ‖restrictPoint P (restrictValuation (normValuation Ω) K).integer (p.coeff d)‖ =
        ‖(((p.coeff d : (restrictValuation (normValuation Ω) K).integer) : K) : Ω)‖ := hPn _
    rw [hl]
    exact h'

end ExistsGradedTrivialExtension
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

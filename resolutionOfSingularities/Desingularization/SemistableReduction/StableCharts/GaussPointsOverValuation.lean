import Desingularization.SemistableReduction.StableCharts.ResidueOneOfMonomialFactor
import Desingularization.SemistableReduction.StableCharts.ChartTowerCommutators
import Desingularization.SemistableReduction.StableCharts.AtlasOfCharts
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace ExistsLetterExtension

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem restrict_normValuation_apply (K : IntermediateField k Ω) (f : K) : Desingularization.restrict (normValuation Ω) K f = ‖(f : Ω)‖₊ := by
  simp [Desingularization.restrict, NormedField.valuation_apply]

theorem isPointOverValuation_val (K : IntermediateField k Ω) : IsPointOverValuation (Desingularization.restrict (normValuation Ω) K) K.val := fun f => (restrict_normValuation_apply K f).symm

noncomputable def atlasOfCharts {K : IntermediateField k Ω} (𝒜 : Atlas k K (Desingularization.restrict (normValuation Ω) K))
    (eq : 𝒜.ι ≃ MonomialChart (normValuation Ω) K) (hR : ∀ i, 𝒜.R i = chartSubring (eq i))
    (hle : ∀ i j, 𝒜.le i j ↔ (eq i).IsDominatedBy (eq j)) : Atlas k K (Desingularization.restrict (normValuation Ω) K) := by
  have hR' : ∀ C, 𝒜.R (eq.symm C) = chartSubring C := fun C => by rw [hR, eq.apply_symm_apply]
  have hle' : ∀ C D, 𝒜.le (eq.symm C) (eq.symm D) ↔ C.IsDominatedBy D := fun C D => by
    rw [hle, eq.apply_symm_apply, eq.apply_symm_apply]
  exact
  { ι := MonomialChart (normValuation Ω) K
    R := chartSubring
    X := fun C => 𝒜.X (eq.symm C)
    le := fun C D => C.IsDominatedBy D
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

end ExistsLetterExtension
end Desingularization.SemistableReduction.FormalFlows

namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace ExistsLetterExtension

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem hasGaussPointsOverValuation_of_largeField (hB : LargeField k Ω) (K : IntermediateField k Ω) (C : MonomialChart (normValuation Ω) K) :
    HasGaussPointsOverValuation k (Desingularization.restrict (normValuation Ω) K) Ω := by
  have htr : Algebra.trdeg k K < Cardinal.aleph0 := by rw [← C.dim_eq]; exact Cardinal.natCast_lt_aleph0
  refine ⟨⟨K.val, isPointOverValuation_val K⟩, fun P hP e => ?_⟩
  have hPn : ∀ z : K, ‖P z‖ = ‖(z : Ω)‖ := fun z => by
    have := hP z; rw [restrict_normValuation_apply] at this; exact congrArg (fun r : ℝ≥0 => (r : ℝ)) this
  obtain ⟨j, hj, hjP⟩ := hB.ext K htr P hPn
  obtain ⟨b, hb1, hb2⟩ := hB.gauss K htr e 1 (fun _ => one_pos)
  refine ⟨fun i => j (b i), fun i => ?_, fun p d => ?_⟩
  · rw [hj]
    have := hb1 i
    rw [NormedField.valuation_apply] at this
    have h2 : ‖b i‖ = 1 := by simpa using congrArg (fun r : ℝ≥0 => (r : ℝ)) this
    exact h2.le
  · have key : (j : Ω →+* Ω) (eval₂ ((K.val : K →+* Ω).comp (Desingularization.restrict (normValuation Ω) K).integer.subtype) b p) =
        Desingularization.HenselianFunctions.evalPoint (restrictPoint P (Desingularization.restrict (normValuation Ω) K).integer) (fun i => j (b i)) p := by
      simp only [Desingularization.HenselianFunctions.evalPoint, coe_eval₂Hom]
      rw [MvPolynomial.eval₂_comp_left]
      congr 1
      ext z
      simp [restrictPoint, hjP]
    rw [← key, RingHom.coe_coe, hj]
    have h := hb2 (MvPolynomial.map (Desingularization.restrict (normValuation Ω) K).integer.subtype p) d
    rw [MvPolynomial.eval₂_map, MvPolynomial.coeff_map] at h
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one, NormedField.valuation_apply] at h
    have h' : ‖(((p.coeff d : (Desingularization.restrict (normValuation Ω) K).integer) : K) : Ω)‖ ≤ ‖eval₂ ((K.val : K →+* Ω).comp (Desingularization.restrict (normValuation Ω) K).integer.subtype) b p‖ := by
      exact_mod_cast h
    have hl : ‖restrictPoint P (Desingularization.restrict (normValuation Ω) K).integer (p.coeff d)‖ = ‖(((p.coeff d : (Desingularization.restrict (normValuation Ω) K).integer) : K) : Ω)‖ := hPn _
    rw [hl]
    exact h'

end ExistsLetterExtension
end Desingularization.SemistableReduction.FormalFlows

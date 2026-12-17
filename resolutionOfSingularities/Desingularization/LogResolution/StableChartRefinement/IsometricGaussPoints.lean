import Desingularization.LogResolution.StableChartRefinement.LetterExtensionOfMonomial
import Desingularization.LogResolution.StableChartRefinement.ChartPointTower
import Desingularization.LogResolution.StableChartRefinement.AtlasOfAllCharts
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace LeadingTermTrivialLetterExtends

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem restrict_normValuation_apply (K : IntermediateField k Ω) (f : K) : Desingularization.restrict (normValuation Ω) K f = ‖(f : Ω)‖₊ := by
  simp [Desingularization.restrict, NormedField.valuation_apply]

theorem isIsometricPoint_val (K : IntermediateField k Ω) : IsIsometricPoint (Desingularization.restrict (normValuation Ω) K) K.val :=
  fun f => (restrict_normValuation_apply K f).symm

noncomputable def atlasOfCharts {K : IntermediateField k Ω} (𝒜 : ChartAtlas k K (Desingularization.restrict (normValuation Ω) K))
    {κg : Subfield Ω} (eq : 𝒜.ι ≃ {C : ValuationChart (normValuation Ω) K // C.IsCenterOfFiniteType κg}) (hR : ∀ i, 𝒜.R i = centerSubring (eq i).1)
    (hle : ∀ i j, 𝒜.le i j ↔ (eq i).1.IsDominatedBy (eq j).1) : ChartAtlas k K (Desingularization.restrict (normValuation Ω) K) := by
  have hR' : ∀ C, 𝒜.R (eq.symm C) = centerSubring C.1 := fun C => by rw [hR, eq.apply_symm_apply]
  have hle' : ∀ C D, 𝒜.le (eq.symm C) (eq.symm D) ↔ C.1.IsDominatedBy D.1 := fun C D => by
    rw [hle, eq.apply_symm_apply, eq.apply_symm_apply]
  exact
  { ι := {C : ValuationChart (normValuation Ω) K // C.IsCenterOfFiniteType κg}
    R := fun C => centerSubring C.1
    X := fun C => 𝒜.X (eq.symm C)
    le := fun C D => C.1.IsDominatedBy D.1
    le_refl := fun C => (hle' C C).1 (𝒜.le_refl _)
    le_trans := fun a b c h1 h2 => (hle' a c).1 (𝒜.le_trans _ _ _ ((hle' a b).2 h1) ((hle' b c).2 h2))
    k_mem := fun C c => by rw [← hR' C]; exact 𝒜.k_mem _ c
    R_le := fun C => by rw [← hR' C]; exact 𝒜.R_le _
    inv_mem := fun C => by rw [← hR' C]; exact 𝒜.inv_mem _
    normal := fun C => by rw [← hR' C]; exact 𝒜.normal _
    X_mem := fun C => by rw [← hR' C]; exact 𝒜.X_mem _
    gr := 𝒜.gr
    gr_mem := fun C => by rw [← hR' C]; exact 𝒜.gr_mem _
    gr_ffin := 𝒜.gr_ffin
    gr_fgr := 𝒜.gr_fgr
    gensG := fun C => by rw [← hR' C]; exact 𝒜.gensG _
    noetherian := fun C => by rw [← hR' C]; exact 𝒜.noetherian _
    D := 𝒜.D
    t := fun C => 𝒜.t (eq.symm C)
    t_mem := fun C => by rw [← hR' C]; exact 𝒜.t_mem _
    pb := fun C => by rw [← hR' C]; exact 𝒜.pb _
    thick := 𝒜.thick
    le_R := fun C D h => by rw [← hR' C, ← hR' D]; exact 𝒜.le_R _ _ ((hle' C D).2 h)
    le_X := fun C D h => by rw [← hR' D]; exact 𝒜.le_X _ _ ((hle' C D).2 h)
    den := fun C D h => by rw [← hR' C, ← hR' D]; exact 𝒜.den _ _ ((hle' C D).2 h)
    elu := fun C Ψ h0 => by
      obtain ⟨j, h1, h2⟩ := 𝒜.elu (eq.symm C) Ψ h0
      refine ⟨eq j, (hle' C (eq j)).1 (by rwa [eq.symm_apply_apply]), ?_⟩
      rw [← hR j, eq.symm_apply_apply]
      exact h2 }

end LeadingTermTrivialLetterExtends
end Desingularization.LogResolution.PushedBall

namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace LeadingTermTrivialLetterExtends

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem hasIsometricGaussPoints_of_isLargeHahnField (hB : IsLargeHahnField k Ω) (K : IntermediateField k Ω) (htr : IsSmall K) :
    HasIsometricGaussPoints k (Desingularization.restrict (normValuation Ω) K) Ω := by
  refine ⟨⟨K.val, isIsometricPoint_val K⟩, fun P hP e => ?_⟩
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

end LeadingTermTrivialLetterExtends
end Desingularization.LogResolution.PushedBall

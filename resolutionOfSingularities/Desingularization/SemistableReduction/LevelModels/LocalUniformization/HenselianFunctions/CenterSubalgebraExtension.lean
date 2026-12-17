import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EvalMovedHom
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallNormStability
namespace FamilyConjugation
namespace AdditiveSystemSolutions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {N : ℕ} {a : Fin N → Ω} {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω}

theorem exists_centerSubalgebra_algHom_extending {L : IntermediateField k Ω} (hBL : ∀ f ∈ B, f ∈ L) (hB1 : ∀ f ∈ B, ‖f‖ ≤ 1)
    (hG : IsGaussTuple (normValuation Ω) L.val a 1) (φ : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hφ : ∀ f : B, ‖φ f - f‖ < 1) (α : Fin N → Ω)
    (hα : ∀ i, ‖α i - a i‖ < 1) :
    ∃ P : localizationAtCenterSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)) →ₐ[(Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))] Ω,
      (∀ (f : localizationAtCenterSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a))) (b : B), (f : Ω) = b → P f = φ b) ∧
      (∀ (f : localizationAtCenterSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a))) i, (f : Ω) = a i → P f = α i) ∧
      (∀ f, ‖P f - f‖ < 1) := by
  classical
  have ha1 := norm_eq_one_of_isGaussTuple hG
  let V : localizationAtCenterSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)) → Ω := fun f =>
    evalMovedHom φ α (Classical.choose (exists_eq_evalAlgHom_div_of_mem_centerSubalgebra f.2)) / evalMovedHom φ α (Classical.choose (Classical.choose_spec (exists_eq_evalAlgHom_div_of_mem_centerSubalgebra f.2)))
  have hV : ∀ (f : localizationAtCenterSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a))) pg ph, ‖evalAlgHom B a ph‖ = 1 →
      (f : Ω) = evalAlgHom B a pg / evalAlgHom B a ph →
      V f = evalMovedHom φ α pg / evalMovedHom φ α ph := by
    intro f pg ph hh hf
    have hs := Classical.choose_spec (Classical.choose_spec (exists_eq_evalAlgHom_div_of_mem_centerSubalgebra f.2))
    exact evalMovedHom_div_eq_of_evalAlgHom_div_eq hBL hB1 hG φ hφ α hα hs.1 hh (hs.2.symm.trans hf)
  have n1 : ‖evalAlgHom B a 1‖ = 1 := by rw [map_one, norm_one]
  have nmul : ∀ {p q : MvPolynomial (Fin N) B}, ‖evalAlgHom B a p‖ = 1 → ‖evalAlgHom B a q‖ = 1 →
      ‖evalAlgHom B a (p * q)‖ = 1 := fun hp hq => by rw [map_mul, norm_mul, hp, hq, one_mul]
  have ne0 : ∀ {p : MvPolynomial (Fin N) B}, ‖evalAlgHom B a p‖ = 1 → evalAlgHom B a p ≠ 0 := fun hp h => by
    rw [h, norm_zero] at hp; exact zero_ne_one hp
  have qne0 : ∀ {p : MvPolynomial (Fin N) B}, ‖evalAlgHom B a p‖ = 1 → evalMovedHom φ α p ≠ 0 := fun hp h => by
    have := norm_evalMovedHom_eq_one ha1 hB1 φ hφ α hα hp; rw [h, norm_zero] at this; exact zero_ne_one this
  let P : localizationAtCenterSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)) →ₐ[(Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))] Ω :=
    { toFun := V
      map_one' := by
        rw [hV 1 1 1 n1 (by rw [map_one, div_one]; rfl), map_one, div_one]
      map_mul' := by
        intro f g
        obtain ⟨pf, qf, hqf, hf⟩ := exists_eq_evalAlgHom_div_of_mem_centerSubalgebra f.2
        obtain ⟨pg, qg, hqg, hg⟩ := exists_eq_evalAlgHom_div_of_mem_centerSubalgebra g.2
        rw [hV f pf qf hqf hf, hV g pg qg hqg hg, hV (f * g) (pf * pg) (qf * qg) (nmul hqf hqg) (by
          rw [Subalgebra.coe_mul, hf, hg, map_mul, map_mul, div_mul_div_comm]), map_mul, map_mul,
          div_mul_div_comm]
      map_zero' := by
        rw [hV 0 0 1 n1 (by rw [map_zero, zero_div]; rfl), map_zero, zero_div]
      map_add' := by
        intro f g
        obtain ⟨pf, qf, hqf, hf⟩ := exists_eq_evalAlgHom_div_of_mem_centerSubalgebra f.2
        obtain ⟨pg, qg, hqg, hg⟩ := exists_eq_evalAlgHom_div_of_mem_centerSubalgebra g.2
        rw [hV f pf qf hqf hf, hV g pg qg hqg hg, hV (f + g) (pf * qg + qf * pg) (qf * qg) (nmul hqf hqg) (by
          rw [Subalgebra.coe_add, hf, hg, div_add_div _ _ (ne0 hqf) (ne0 hqg), map_add, map_mul, map_mul,
            map_mul]), div_add_div _ _ (qne0 hqf) (qne0 hqg), map_add, map_mul, map_mul, map_mul]
      commutes' := by
        intro c
        rw [hV _ (C (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) B c)) 1 n1 (by rw [map_one, div_one, evalAlgHom_C]; rfl), map_one, div_one,
          evalMovedHom_C, AlgHom.commutes] }
  refine ⟨P, fun f b hfb => ?_, fun f i hfi => ?_, fun f => ?_⟩
  · show V f = φ b
    rw [hV f (C b) 1 n1 (by rw [map_one, div_one, evalAlgHom_C]; exact hfb), map_one, div_one, evalMovedHom_C]
  · show V f = α i
    rw [hV f (X i) 1 n1 (by rw [map_one, div_one, evalAlgHom_X]; exact hfi), map_one, div_one, evalMovedHom, eval₂Hom_X']
  · obtain ⟨pg, ph, hh, hf⟩ := exists_eq_evalAlgHom_div_of_mem_centerSubalgebra f.2
    show ‖V f - f‖ < 1
    rw [hV f pg ph hh hf, hf]
    have hq := norm_evalMovedHom_eq_one ha1 hB1 φ hφ α hα hh
    rw [div_sub_div _ _ (qne0 hh) (ne0 hh), norm_div, norm_mul, hq, hh, mul_one, div_one]
    have e : evalMovedHom φ α pg * evalAlgHom B a ph - evalMovedHom φ α ph * evalAlgHom B a pg =
        (evalMovedHom φ α pg - evalAlgHom B a pg) * evalAlgHom B a ph + evalAlgHom B a pg * (evalAlgHom B a ph - evalMovedHom φ α ph) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul, hh, mul_one]; exact norm_evalMovedHom_sub_evalAlgHom_lt_one ha1 hB1 φ hφ α hα pg
    · rw [norm_mul, norm_sub_rev]
      calc ‖evalAlgHom B a pg‖ * ‖evalMovedHom φ α ph - evalAlgHom B a ph‖ ≤ 1 * ‖evalMovedHom φ α ph - evalAlgHom B a ph‖ :=
            mul_le_mul_of_nonneg_right (norm_evalAlgHom_le_one ha1 hB1 pg) (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact norm_evalMovedHom_sub_evalAlgHom_lt_one ha1 hB1 φ hφ α hα ph

end
end AdditiveSystemSolutions
end FamilyConjugation
end BallNormStability
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

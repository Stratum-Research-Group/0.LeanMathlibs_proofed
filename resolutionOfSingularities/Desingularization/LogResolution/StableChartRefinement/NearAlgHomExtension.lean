import Desingularization.LogResolution.StableChartRefinement.EvalAlongAlgHomNorms
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace FamilyEquivariance
namespace AdditiveSystems
open Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {N : ℕ} {a : Fin N → Ω} {B : Subalgebra k Ω}

theorem exists_algHom_centerSubalgebra_extending_near {L : IntermediateField k Ω} (hBL : ∀ f ∈ B, f ∈ L) (hB1 : ∀ f ∈ B, ‖f‖ ≤ 1)
    (hG : IsGaussTuple (normValuation Ω) L.val a 1) (φ : B →ₐ[k] Ω) (hφ : ∀ f : B, ‖φ f - f‖ < 1) (α : Fin N → Ω)
    (hα : ∀ i, ‖α i - a i‖ < 1) :
    ∃ P : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a)) →ₐ[k] Ω,
      (∀ (f : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a))) (b : B), (f : Ω) = b → P f = φ b) ∧
      (∀ (f : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a))) i, (f : Ω) = a i → P f = α i) ∧
      (∀ f, ‖P f - f‖ < 1) := by
  classical
  have ha1 := norm_eq_one_of_isGaussTuple hG
  let V : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a)) → Ω := fun f =>
    evalAlongAlgHom φ α (Classical.choose (exists_eq_div_aevalOverSubalgebra f.2)) / evalAlongAlgHom φ α (Classical.choose (Classical.choose_spec (exists_eq_div_aevalOverSubalgebra f.2)))
  have hV : ∀ (f : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a))) pg ph, ‖aevalOverSubalgebra B a ph‖ = 1 →
      (f : Ω) = aevalOverSubalgebra B a pg / aevalOverSubalgebra B a ph →
      V f = evalAlongAlgHom φ α pg / evalAlongAlgHom φ α ph := by
    intro f pg ph hh hf
    have hs := Classical.choose_spec (Classical.choose_spec (exists_eq_div_aevalOverSubalgebra f.2))
    exact evalAlongAlgHom_div_eq_of_div_eq hBL hB1 hG φ hφ α hα hs.1 hh (hs.2.symm.trans hf)
  have n1 : ‖aevalOverSubalgebra B a 1‖ = 1 := by rw [map_one, norm_one]
  have nmul : ∀ {p q : MvPolynomial (Fin N) B}, ‖aevalOverSubalgebra B a p‖ = 1 → ‖aevalOverSubalgebra B a q‖ = 1 →
      ‖aevalOverSubalgebra B a (p * q)‖ = 1 := fun hp hq => by rw [map_mul, norm_mul, hp, hq, one_mul]
  have ne0 : ∀ {p : MvPolynomial (Fin N) B}, ‖aevalOverSubalgebra B a p‖ = 1 → aevalOverSubalgebra B a p ≠ 0 := fun hp h => by
    rw [h, norm_zero] at hp; exact zero_ne_one hp
  have qne0 : ∀ {p : MvPolynomial (Fin N) B}, ‖aevalOverSubalgebra B a p‖ = 1 → evalAlongAlgHom φ α p ≠ 0 := fun hp h => by
    have := norm_evalAlongAlgHom_eq_one ha1 hB1 φ hφ α hα hp; rw [h, norm_zero] at this; exact zero_ne_one this
  let P : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a)) →ₐ[k] Ω :=
    { toFun := V
      map_one' := by
        rw [hV 1 1 1 n1 (by rw [map_one, div_one]; rfl), map_one, div_one]
      map_mul' := by
        intro f g
        obtain ⟨pf, qf, hqf, hf⟩ := exists_eq_div_aevalOverSubalgebra f.2
        obtain ⟨pg, qg, hqg, hg⟩ := exists_eq_div_aevalOverSubalgebra g.2
        rw [hV f pf qf hqf hf, hV g pg qg hqg hg, hV (f * g) (pf * pg) (qf * qg) (nmul hqf hqg) (by
          rw [Subalgebra.coe_mul, hf, hg, map_mul, map_mul, div_mul_div_comm]), map_mul, map_mul,
          div_mul_div_comm]
      map_zero' := by
        rw [hV 0 0 1 n1 (by rw [map_zero, zero_div]; rfl), map_zero, zero_div]
      map_add' := by
        intro f g
        obtain ⟨pf, qf, hqf, hf⟩ := exists_eq_div_aevalOverSubalgebra f.2
        obtain ⟨pg, qg, hqg, hg⟩ := exists_eq_div_aevalOverSubalgebra g.2
        rw [hV f pf qf hqf hf, hV g pg qg hqg hg, hV (f + g) (pf * qg + qf * pg) (qf * qg) (nmul hqf hqg) (by
          rw [Subalgebra.coe_add, hf, hg, div_add_div _ _ (ne0 hqf) (ne0 hqg), map_add, map_mul, map_mul,
            map_mul]), div_add_div _ _ (qne0 hqf) (qne0 hqg), map_add, map_mul, map_mul, map_mul]
      commutes' := by
        intro c
        rw [hV _ (C (algebraMap k B c)) 1 n1 (by rw [map_one, div_one, aevalOverSubalgebra_C]; rfl), map_one, div_one,
          evalAlongAlgHom_C, AlgHom.commutes] }
  refine ⟨P, fun f b hfb => ?_, fun f i hfi => ?_, fun f => ?_⟩
  · show V f = φ b
    rw [hV f (C b) 1 n1 (by rw [map_one, div_one, aevalOverSubalgebra_C]; exact hfb), map_one, div_one, evalAlongAlgHom_C]
  · show V f = α i
    rw [hV f (X i) 1 n1 (by rw [map_one, div_one, aevalOverSubalgebra_X]; exact hfi), map_one, div_one, evalAlongAlgHom, eval₂Hom_X']
  · obtain ⟨pg, ph, hh, hf⟩ := exists_eq_div_aevalOverSubalgebra f.2
    show ‖V f - f‖ < 1
    rw [hV f pg ph hh hf, hf]
    have hq := norm_evalAlongAlgHom_eq_one ha1 hB1 φ hφ α hα hh
    rw [div_sub_div _ _ (qne0 hh) (ne0 hh), norm_div, norm_mul, hq, hh, mul_one, div_one]
    have e : evalAlongAlgHom φ α pg * aevalOverSubalgebra B a ph - evalAlongAlgHom φ α ph * aevalOverSubalgebra B a pg =
        (evalAlongAlgHom φ α pg - aevalOverSubalgebra B a pg) * aevalOverSubalgebra B a ph + aevalOverSubalgebra B a pg * (aevalOverSubalgebra B a ph - evalAlongAlgHom φ α ph) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul, hh, mul_one]; exact norm_evalAlongAlgHom_sub_aevalOverSubalgebra_lt_one ha1 hB1 φ hφ α hα pg
    · rw [norm_mul, norm_sub_rev]
      calc ‖aevalOverSubalgebra B a pg‖ * ‖evalAlongAlgHom φ α ph - aevalOverSubalgebra B a ph‖ ≤ 1 * ‖evalAlongAlgHom φ α ph - aevalOverSubalgebra B a ph‖ :=
            mul_le_mul_of_nonneg_right (norm_aevalOverSubalgebra_le_one ha1 hB1 pg) (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact norm_evalAlongAlgHom_sub_aevalOverSubalgebra_lt_one ha1 hB1 φ hφ α hα ph

end
end AdditiveSystems
end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall

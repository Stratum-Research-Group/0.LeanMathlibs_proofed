import Desingularization.LogResolution.HahnFieldEmbeddings.PullbackIdentityPrinciple
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves Desingularization.LogResolution.AdditiveWords.EvaluationAlongAlgHom
namespace FieldRangeComposition
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem ne_zero_of_norm_eq_one {z : Ω} (h : ‖z‖ = 1) : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at h; exact zero_ne_one h

theorem exists_eq_div_aeval_of_mem_centerSubalgebraAdjoin {B₀ : Subalgebra k Ω} {L : IntermediateField k Ω} (R : ValuationChart (normValuation Ω) L)
    (hR : (R.R : Set Ω) = centerLocalization (normValuation Ω) B₀) {M : ℕ} (d : Fin M → Ω) {u : Ω} (hu : u ∈ centerSubalgebraSupAdjoin R d) :
    ∃ p q : MvPolynomial (Fin M) B₀, ‖aevalOverSubalgebra B₀ d q‖ = 1 ∧ u = aevalOverSubalgebra B₀ d p / aevalOverSubalgebra B₀ d q := by
  obtain ⟨pg, ph, hh, rfl⟩ := exists_eq_div_aevalOverSubalgebra hu
  have hc : ∀ (pp : MvPolynomial (Fin M) R.R) α, ∃ g h : B₀, ‖B₀.val h‖ = 1 ∧
      ((pp.coeff α : R.R) : Ω) = B₀.val g / B₀.val h := by
    intro pp α
    have hm : ((pp.coeff α : R.R) : Ω) ∈ centerLocalization (normValuation Ω) B₀ := by rw [← hR]; exact (pp.coeff α).2
    obtain ⟨g, hg, h, hh', w1, e⟩ := hm
    exact ⟨⟨g, hg⟩, ⟨h, hh'⟩, norm_eq_one_of_normValuation_eq_one w1, e⟩
  obtain ⟨e1, p, he1, hp⟩ := exists_clear_denominators d B₀.val pg (hc pg)
  obtain ⟨e2, q, he2, hq⟩ := exists_clear_denominators d B₀.val ph (hc ph)
  rw [← aevalOverSubalgebra_eq_evalAlongAlgHom] at hp hq
  have n1 : ((e1 : B₀) : Ω) ≠ 0 := ne_zero_of_norm_eq_one he1
  have n2 : ((e2 : B₀) : Ω) ≠ 0 := ne_zero_of_norm_eq_one he2
  have nh : aevalOverSubalgebra R.R d ph ≠ 0 := ne_zero_of_norm_eq_one hh
  refine ⟨p * MvPolynomial.C e2, q * MvPolynomial.C e1, ?_, ?_⟩
  · rw [map_mul, aevalOverSubalgebra_C, hq, norm_mul, norm_mul]
    have h1' : ‖((e1 : B₀) : Ω)‖ = 1 := he1
    rw [he2, hh, h1']; norm_num
  · rw [map_mul, map_mul, aevalOverSubalgebra_C, aevalOverSubalgebra_C, hp, hq]
    simp only [Subalgebra.coe_val]
    field_simp

end
end FieldRangeComposition
end Desingularization.LogResolution.AdditiveWords

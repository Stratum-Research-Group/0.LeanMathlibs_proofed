import Desingularization.LogResolution.HahnFieldEmbeddings.ExtensionData
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves
namespace EvaluationAlongAlgHom
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

namespace ExtensionData
variable (D : ExtensionData k Ω)

def pullbackSubalgebra : Subalgebra k Ω := ((centerSubalgebraSupAdjoin D.C D.d0).comap D.extendedEmbedding).map (adjoinTuple D.L₁ D.d).val

theorem mem_pullbackSubalgebra_iff {x : Ω} : x ∈ D.pullbackSubalgebra ↔ ∃ h : x ∈ adjoinTuple D.L₁ D.d, D.extendedEmbedding ⟨x, h⟩ ∈ centerSubalgebraSupAdjoin D.C D.d0 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨h, hy⟩
    exact ⟨⟨x, h⟩, hy, rfl⟩

theorem pullbackSubalgebra_le_adjoinTuple : D.pullbackSubalgebra ≤ (adjoinTuple D.L₁ D.d).toSubalgebra := fun _ hx => (D.mem_pullbackSubalgebra_iff.1 hx).1

def embeddingOnPullback : D.pullbackSubalgebra →ₐ[k] Ω := D.extendedEmbedding.comp (Subalgebra.inclusion D.pullbackSubalgebra_le_adjoinTuple)

theorem embeddingOnPullback_apply (f : D.pullbackSubalgebra) : D.embeddingOnPullback f = D.extendedEmbedding ⟨f, D.pullbackSubalgebra_le_adjoinTuple f.2⟩ := rfl

theorem embeddingOnPullback_mem_centerSubalgebraAdjoin (f : D.pullbackSubalgebra) : D.embeddingOnPullback f ∈ centerSubalgebraSupAdjoin D.C D.d0 := (D.mem_pullbackSubalgebra_iff.1 f.2).2

theorem mem_targetField_of_mem_centerRing {y : Ω} (hy : y ∈ D.C.R) : y ∈ D.F := MonomialElements.mem_of_mem_centerRing D.C hy

theorem norm_le_one_of_mem_centerRing : ∀ y ∈ D.C.R, ‖y‖ ≤ 1 := Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves.norm_le_one_of_mem_centerRing D.C

theorem exists_extendedEmbedding_eq_of_mem {y : Ω} (hy : y ∈ centerSubalgebraSupAdjoin D.C D.d0) : ∃ x, D.extendedEmbedding x = y := by
  have hle : D.C.R ⊔ Algebra.adjoin k (Set.range D.d0) ≤ D.extendedEmbedding.fieldRange.toSubalgebra := by
    refine sup_le (fun z hz => ?_) (Algebra.adjoin_le ?_)
    · obtain ⟨x, hx⟩ := D.hFσ z (D.mem_targetField_of_mem_centerRing hz)
      exact AlgHom.mem_fieldRange.2
        ⟨IntermediateField.inclusion le_sup_left x, by rw [← hx]; exact D.extendedEmbedding_apply_of_eq_coe x _ rfl⟩
    · rintro _ ⟨i, rfl⟩
      exact AlgHom.mem_fieldRange.2 ⟨⟨D.d i, PushedPoint.mem_adjoinTuple D.L₁ D.d i⟩, D.extendedEmbedding_apply_of_eq_gaussVars i _ rfl⟩
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hy
  exact AlgHom.mem_fieldRange.1 (div_mem (hle hg) (hle hh))

theorem norm_evalAlongAlgHom_lt_one_of_norm_aeval_lt_one (q : MvPolynomial (Fin D.M) D.B₀) (h : ‖aevalOverSubalgebra D.B₀ D.d q‖ < 1) :
    ‖evalAlongAlgHom D.embeddingOnBase D.d0 q‖ < 1 :=
  norm_evalAlongAlgHom_lt_one (fun i => (D.norm_targetGaussVars i).le) D.embeddingOnBase q fun α =>
    (D.hσB ⟨_, D.hB₀L _ (q.coeff α).2⟩ (q.coeff α).2).2
      (lt_of_le_of_lt (norm_coeff_le_norm_aevalOverSubalgebra D.hB₀L D.hGd q α) h)

theorem norm_evalAlongAlgHom_le_one (q : MvPolynomial (Fin D.M) D.B₀) : ‖evalAlongAlgHom D.embeddingOnBase D.d0 q‖ ≤ 1 :=
  Desingularization.LogResolution.AdditiveWords.EvaluationAlongAlgHom.norm_evalAlongAlgHom_le_one (fun i => (D.norm_targetGaussVars i).le) D.embeddingOnBase q fun α =>
    (D.hσB ⟨_, D.hB₀L _ (q.coeff α).2⟩ (q.coeff α).2).1

theorem norm_aeval_eq_one_of_norm_evalAlongAlgHom_eq_one (q : MvPolynomial (Fin D.M) D.B₀) (h : ‖evalAlongAlgHom D.embeddingOnBase D.d0 q‖ = 1) :
    ‖aevalOverSubalgebra D.B₀ D.d q‖ = 1 :=
  le_antisymm (norm_aevalOverSubalgebra_le_one D.norm_gaussVars D.hB₀1 q) (not_lt.1 fun hl => by
    have := D.norm_evalAlongAlgHom_lt_one_of_norm_aeval_lt_one q hl
    rw [h] at this
    exact lt_irrefl _ this)

theorem ne_zero_of_norm_eq_one {z : Ω} (h : ‖z‖ = 1) : z ≠ 0 := fun h0 => by
  rw [h0, norm_zero] at h
  exact zero_ne_one h

theorem exists_fraction_of_extendedEmbedding_mem (x : adjoinTuple D.L₁ D.d) (hx : D.extendedEmbedding x ∈ centerSubalgebraSupAdjoin D.C D.d0) : ∃ p q : MvPolynomial (Fin D.M) D.B₀,
    ‖evalAlongAlgHom D.embeddingOnBase D.d0 q‖ = 1 ∧ (x : Ω) = aevalOverSubalgebra D.B₀ D.d p / aevalOverSubalgebra D.B₀ D.d q ∧
      D.extendedEmbedding x = evalAlongAlgHom D.embeddingOnBase D.d0 p / evalAlongAlgHom D.embeddingOnBase D.d0 q := by
  obtain ⟨pg, ph, hh, he⟩ := exists_eq_div_aevalOverSubalgebra hx
  have hc : ∀ (pp : MvPolynomial (Fin D.M) D.C.R) α, ∃ g h : D.B₀, ‖D.embeddingOnBase h‖ = 1 ∧
      ((pp.coeff α : D.C.R) : Ω) = D.embeddingOnBase g / D.embeddingOnBase h := by
    intro pp α
    obtain ⟨g, h, hg, hh, h1, e⟩ := D.hCR _ (pp.coeff α).2
    exact ⟨⟨g, hg⟩, ⟨h, hh⟩, h1, e⟩
  obtain ⟨e1, p, he1, hp⟩ := exists_clear_denominators D.d0 D.embeddingOnBase pg (hc pg)
  obtain ⟨e2, q, he2, hq⟩ := exists_clear_denominators D.d0 D.embeddingOnBase ph (hc ph)
  have hq' : evalAlongAlgHom D.embeddingOnBase D.d0 (q * MvPolynomial.C e1) = D.embeddingOnBase e2 * aevalOverSubalgebra D.C.R D.d0 ph * D.embeddingOnBase e1 := by
    rw [map_mul, hq, evalAlongAlgHom_C]
  have hp' : evalAlongAlgHom D.embeddingOnBase D.d0 (p * MvPolynomial.C e2) = D.embeddingOnBase e1 * aevalOverSubalgebra D.C.R D.d0 pg * D.embeddingOnBase e2 := by
    rw [map_mul, hp, evalAlongAlgHom_C]
  have hn : ‖evalAlongAlgHom D.embeddingOnBase D.d0 (q * MvPolynomial.C e1)‖ = 1 := by
    rw [hq', norm_mul, norm_mul, he1, he2, hh]
    simp
  have hΨ : D.extendedEmbedding x = evalAlongAlgHom D.embeddingOnBase D.d0 (p * MvPolynomial.C e2) /
      evalAlongAlgHom D.embeddingOnBase D.d0 (q * MvPolynomial.C e1) := by
    rw [hp', hq', he]
    have := ne_zero_of_norm_eq_one he1
    have := ne_zero_of_norm_eq_one he2
    have := ne_zero_of_norm_eq_one hh
    field_simp
  refine ⟨p * MvPolynomial.C e2, q * MvPolynomial.C e1, hn, ?_, hΨ⟩
  have hA : D.extendedEmbedding (x * D.evalGaussVars (q * MvPolynomial.C e1)) = D.extendedEmbedding (D.evalGaussVars (p * MvPolynomial.C e2)) := by
    rw [map_mul, extendedEmbedding_evalGaussVars, extendedEmbedding_evalGaussVars, hΨ, div_mul_cancel₀ _ (ne_zero_of_norm_eq_one hn)]
  have hA' := congrArg (fun z : adjoinTuple D.L₁ D.d => (z : Ω)) (D.extendedEmbedding_injective hA)
  simp only [MulMemClass.coe_mul, coe_evalGaussVars] at hA'
  have h0 : aevalOverSubalgebra D.B₀ D.d (q * MvPolynomial.C e1) ≠ 0 := ne_zero_of_norm_eq_one (D.norm_aeval_eq_one_of_norm_evalAlongAlgHom_eq_one _ hn)
  rw [eq_div_iff h0]
  exact hA'

end ExtensionData
end
end EvaluationAlongAlgHom
end Desingularization.LogResolution.AdditiveWords

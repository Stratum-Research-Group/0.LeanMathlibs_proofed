import Desingularization.LogResolution.HahnFieldEmbeddings.PullbackSubalgebra
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves
namespace EvaluationAlongAlgHom
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem normValuation_eq_one_of_norm_eq_one {z : Ω} (h : ‖z‖ = 1) : normValuation Ω z = 1 := NNReal.eq (by simpa using h)

theorem norm_eq_one_of_normValuation_eq_one {z : Ω} (h : normValuation Ω z = 1) : ‖z‖ = 1 := by
  have := congrArg NNReal.toReal h
  simpa using this

theorem aevalOverSubalgebra_mem_sup_adjoin {B : Subalgebra k Ω} {N : ℕ} (a : Fin N → Ω) (p : MvPolynomial (Fin N) B) :
    aevalOverSubalgebra B a p ∈ B ⊔ Algebra.adjoin k (Set.range a) := by
  rw [aevalOverSubalgebra_eq_sum]
  refine Subalgebra.sum_mem _ fun d _ => Subalgebra.mul_mem _ (Algebra.mem_sup_left (p.coeff d).2) ?_
  exact Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _
    (Algebra.mem_sup_right (Algebra.subset_adjoin (Set.mem_range_self i))) _

theorem evalAlongAlgHom_mem_sup_adjoin {B S : Subalgebra k Ω} {N : ℕ} (a : Fin N → Ω) (φ : B →ₐ[k] Ω) (hφ : ∀ b, φ b ∈ S)
    (p : MvPolynomial (Fin N) B) : evalAlongAlgHom φ a p ∈ S ⊔ Algebra.adjoin k (Set.range a) := by
  rw [evalAlongAlgHom_eq_sum]
  refine Subalgebra.sum_mem _ fun d _ => Subalgebra.mul_mem _ (Algebra.mem_sup_left (hφ _)) ?_
  exact Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _
    (Algebra.mem_sup_right (Algebra.subset_adjoin (Set.mem_range_self i))) _

theorem div_mem_centerRing {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {x y : Ω} (hx : x ∈ C.R) (hy : y ∈ C.R)
    (h1 : ‖y‖ = 1) : x / y ∈ C.R := by
  obtain ⟨_, B, -, hR⟩ := C.aff
  have hx' : x ∈ centerLocalization (normValuation Ω) B := by rw [← hR]; exact hx
  have hy' : y ∈ centerLocalization (normValuation Ω) B := by rw [← hR]; exact hy
  obtain ⟨g1, hg1, h1', hh1, w1, rfl⟩ := hx'
  obtain ⟨g2, hg2, h2, hh2, w2, rfl⟩ := hy'
  have n1 := norm_eq_one_of_normValuation_eq_one w1
  have n2 := norm_eq_one_of_normValuation_eq_one w2
  have hh10 : h1' ≠ 0 := fun h => by rw [h, norm_zero] at n1; exact zero_ne_one n1
  have hh20 : h2 ≠ 0 := fun h => by rw [h, norm_zero] at n2; exact zero_ne_one n2
  have ng2 : ‖g2‖ = 1 := by rw [norm_div, n2, div_one] at h1; exact h1
  have hg20 : g2 ≠ 0 := fun h => by rw [h, norm_zero] at ng2; exact zero_ne_one ng2
  have : (g1 / h1') / (g2 / h2) ∈ centerLocalization (normValuation Ω) B :=
    ⟨g1 * h2, Subalgebra.mul_mem _ hg1 hh2, h1' * g2, Subalgebra.mul_mem _ hh1 hg2,
      normValuation_eq_one_of_norm_eq_one (by rw [norm_mul, n1, ng2, one_mul]), by field_simp⟩
  rw [← hR] at this
  exact this

namespace ExtensionData
variable (D : ExtensionData k Ω)

theorem div_mem_centerSubalgebraAdjoin {g h : Ω} (hg : g ∈ D.C.R ⊔ Algebra.adjoin k (Set.range D.d0))
    (hh : h ∈ D.C.R ⊔ Algebra.adjoin k (Set.range D.d0)) (h1 : ‖h‖ = 1) : g / h ∈ centerSubalgebraSupAdjoin D.C D.d0 :=
  ⟨g, hg, h, hh, normValuation_eq_one_of_norm_eq_one h1, rfl⟩

theorem pullbackSubalgebra_le_centerSubalgebra (R : Subalgebra k Ω) (hBR : D.B₀ ≤ R) : D.pullbackSubalgebra ≤ centerSubalgebra (normValuation Ω) (R ⊔ Algebra.adjoin k (Set.range D.d)) := by
  intro x hx
  obtain ⟨h, hΨ⟩ := D.mem_pullbackSubalgebra_iff.1 hx
  obtain ⟨p, q, hn, hxe, -⟩ := D.exists_fraction_of_extendedEmbedding_mem ⟨x, h⟩ hΨ
  have hsub : D.B₀ ⊔ Algebra.adjoin k (Set.range D.d) ≤ R ⊔ Algebra.adjoin k (Set.range D.d) :=
    sup_le_sup_right hBR _
  exact ⟨_, hsub (aevalOverSubalgebra_mem_sup_adjoin D.d p), _, hsub (aevalOverSubalgebra_mem_sup_adjoin D.d q), normValuation_eq_one_of_norm_eq_one (D.norm_aeval_eq_one_of_norm_evalAlongAlgHom_eq_one q hn), hxe⟩

theorem norm_evalAlongAlgHom_eq_one (q : MvPolynomial (Fin D.M) D.B₀) (hq : ‖aevalOverSubalgebra D.B₀ D.d q‖ = 1)
    (hpres : ∀ α, ‖D.embeddingOnBase (q.coeff α)‖ = ‖((q.coeff α : D.B₀) : Ω)‖) : ‖evalAlongAlgHom D.embeddingOnBase D.d0 q‖ = 1 := by
  obtain ⟨α, hα⟩ := exists_norm_coeff_eq_one_of_norm_aeval_eq_one (fun i => (D.norm_gaussVars i).le) D.hB₀1 q hq
  refine le_antisymm (D.norm_evalAlongAlgHom_le_one q) ?_
  have := norm_coeff_le_norm_evalAlongAlgHom D.hGd0 D.embeddingOnBase (fun b => D.hσF _) q α
  rw [hpres, hα] at this
  exact this

theorem extendedEmbedding_apply_of_eq_div (p q : MvPolynomial (Fin D.M) D.B₀) (y : adjoinTuple D.L₁ D.d)
    (hy : (y : Ω) = aevalOverSubalgebra D.B₀ D.d p / aevalOverSubalgebra D.B₀ D.d q) : D.extendedEmbedding y = evalAlongAlgHom D.embeddingOnBase D.d0 p / evalAlongAlgHom D.embeddingOnBase D.d0 q := by
  have : y = D.evalGaussVars p / D.evalGaussVars q := Subtype.ext (by rw [hy]; simp [coe_evalGaussVars])
  rw [this, map_div₀, extendedEmbedding_evalGaussVars, extendedEmbedding_evalGaussVars]

theorem div_mem_pullbackSubalgebra (p q : MvPolynomial (Fin D.M) D.B₀) (hq : ‖aevalOverSubalgebra D.B₀ D.d q‖ = 1)
    (hpres : ∀ α, ‖D.embeddingOnBase (q.coeff α)‖ = ‖((q.coeff α : D.B₀) : Ω)‖) :
    aevalOverSubalgebra D.B₀ D.d p / aevalOverSubalgebra D.B₀ D.d q ∈ D.pullbackSubalgebra := by
  refine D.mem_pullbackSubalgebra_iff.2 ⟨?_, ?_⟩
  · rw [← coe_evalGaussVars, ← coe_evalGaussVars]
    exact ((D.evalGaussVars p) / (D.evalGaussVars q)).2
  · rw [D.extendedEmbedding_apply_of_eq_div p q _ rfl]
    exact D.div_mem_centerSubalgebraAdjoin (evalAlongAlgHom_mem_sup_adjoin _ _ (fun b => D.hCB ⟨(b : Ω), D.hB₀L _ b.2⟩ b.2) p)
      (evalAlongAlgHom_mem_sup_adjoin _ _ (fun b => D.hCB ⟨(b : Ω), D.hB₀L _ b.2⟩ b.2) q)
      (D.norm_evalAlongAlgHom_eq_one q hq hpres)

theorem norm_embeddingOnPullback_eq_one_of_eq_div (p q : MvPolynomial (Fin D.M) D.B₀) (hq : ‖aevalOverSubalgebra D.B₀ D.d q‖ = 1)
    (hpres : ∀ α, ‖D.embeddingOnBase (q.coeff α)‖ = ‖((q.coeff α : D.B₀) : Ω)‖ ∧ ‖D.embeddingOnBase (p.coeff α)‖ = ‖((p.coeff α : D.B₀) : Ω)‖)
    (f : D.pullbackSubalgebra) (hf : (f : Ω) = aevalOverSubalgebra D.B₀ D.d p / aevalOverSubalgebra D.B₀ D.d q) (h1 : ‖(f : Ω)‖ = 1) : ‖D.embeddingOnPullback f‖ = 1 := by
  rw [embeddingOnPullback_apply, D.extendedEmbedding_apply_of_eq_div p q _ hf, norm_div, D.norm_evalAlongAlgHom_eq_one q hq fun α => (hpres α).1, div_one]
  have hp : ‖aevalOverSubalgebra D.B₀ D.d p‖ = 1 := by
    rw [hf, norm_div, hq, div_one] at h1
    exact h1
  exact D.norm_evalAlongAlgHom_eq_one p hp fun α => (hpres α).2

theorem gaussVars_mem_pullbackSubalgebra (i) : D.d i ∈ D.pullbackSubalgebra :=
  D.mem_pullbackSubalgebra_iff.2 ⟨PushedPoint.mem_adjoinTuple D.L₁ D.d i, by
    rw [D.extendedEmbedding_apply_of_eq_gaussVars i _ rfl]
    exact le_centerSubalgebra _ (Algebra.mem_sup_right (Algebra.subset_adjoin ⟨i, rfl⟩))⟩

theorem mem_pullbackSubalgebra_of_mem_baseSubalgebra (x : D.L₁) (hx : (x : Ω) ∈ D.B₀) : (x : Ω) ∈ D.pullbackSubalgebra :=
  D.mem_pullbackSubalgebra_iff.2 ⟨(le_sup_left : D.L₁ ≤ adjoinTuple D.L₁ D.d) x.2, by
    rw [D.extendedEmbedding_apply_of_eq_coe x _ rfl]
    exact le_centerSubalgebra _ (Algebra.mem_sup_left (D.hCB x hx))⟩

theorem embeddingOnPullback_apply_of_eq_coe (x : D.L₁) (f : D.pullbackSubalgebra) (h : (f : Ω) = x) : D.embeddingOnPullback f = D.σ x := D.extendedEmbedding_apply_of_eq_coe x _ h

theorem embeddingOnPullback_apply_of_eq_gaussVars (i) (f : D.pullbackSubalgebra) (h : (f : Ω) = D.d i) : D.embeddingOnPullback f = D.d0 i := D.extendedEmbedding_apply_of_eq_gaussVars i _ h

theorem inv_mem_pullbackSubalgebra (f : D.pullbackSubalgebra) (h1 : ‖D.embeddingOnPullback f‖ = 1) : (f : Ω)⁻¹ ∈ D.pullbackSubalgebra := by
  have hf : (f : Ω) ∈ adjoinTuple D.L₁ D.d := D.pullbackSubalgebra_le_adjoinTuple f.2
  refine D.mem_pullbackSubalgebra_iff.2 ⟨IntermediateField.inv_mem _ hf, ?_⟩
  have e : (⟨(f : Ω)⁻¹, IntermediateField.inv_mem _ hf⟩ : adjoinTuple D.L₁ D.d) = (⟨f, hf⟩ : adjoinTuple D.L₁ D.d)⁻¹ := rfl
  rw [e, map_inv₀]
  obtain ⟨g, hg, h, hh, hh1, e2⟩ := D.embeddingOnPullback_mem_centerSubalgebraAdjoin f
  have e3 : D.extendedEmbedding ⟨f, hf⟩ = g / h := e2
  rw [e3, inv_div]
  have nh := norm_eq_one_of_normValuation_eq_one hh1
  have ng : ‖g‖ = 1 := by
    rw [embeddingOnPullback_apply, e3, norm_div, nh, div_one] at h1
    exact h1
  exact ⟨h, hh, g, hg, normValuation_eq_one_of_norm_eq_one ng, rfl⟩

theorem norm_embeddingOnPullback_le_one (f : D.pullbackSubalgebra) : ‖D.embeddingOnPullback f‖ ≤ 1 := norm_le_one_of_mem_centerSubalgebra_sup_adjoin D.norm_targetGaussVars D.norm_le_one_of_mem_centerRing (D.embeddingOnPullback_mem_centerSubalgebraAdjoin f)

theorem isAdmissible_normLtOneIdeal : Desingularization.HenselianFunctions.IsAdmissible (IdentityPrinciple.normLtOneIdeal D.pullbackSubalgebra) (D.embeddingOnPullback : D.pullbackSubalgebra →+* Ω) := by
  refine ⟨D.norm_embeddingOnPullback_le_one, fun f hf => ?_⟩
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, hΨ⟩ := D.mem_pullbackSubalgebra_iff.1 x.2
    obtain ⟨p, q, hn, hxe, hΨe⟩ := D.exists_fraction_of_extendedEmbedding_mem ⟨x, h⟩ hΨ
    have hq := D.norm_aeval_eq_one_of_norm_evalAlongAlgHom_eq_one q hn
    have hp : ‖aevalOverSubalgebra D.B₀ D.d p‖ < 1 := by
      have hx' : ‖(x : Ω)‖ < 1 := hx
      rw [hxe, norm_div, hq, div_one] at hx'
      exact hx'
    show ‖D.extendedEmbedding ⟨x, h⟩‖ < 1
    rw [hΨe, norm_div, hn, div_one]
    exact D.norm_evalAlongAlgHom_lt_one_of_norm_aeval_lt_one p hp
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
  | smul a x _ hx =>
    rw [smul_eq_mul, map_mul, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (D.norm_embeddingOnPullback_le_one a)) hx

end ExtensionData
end
end EvaluationAlongAlgHom
end Desingularization.LogResolution.AdditiveWords

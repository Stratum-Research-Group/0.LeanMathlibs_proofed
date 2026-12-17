import Desingularization.SemistableReduction.EquivariantFamilies.PullbackRing
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.UnitBallLifting
namespace ChartExtension
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem normValuation_eq_one_of_norm_eq_one {z : Ω} (h : ‖z‖ = 1) : normValuation Ω z = 1 := NNReal.eq (by simpa using h)

theorem norm_eq_one_of_normValuation_eq_one {z : Ω} (h : normValuation Ω z = 1) : ‖z‖ = 1 := by
  have := congrArg NNReal.toReal h
  simpa using this

theorem evalAt_mem_sup_adjoin_range {B : Subalgebra k Ω} {N : ℕ} (a : Fin N → Ω) (p : MvPolynomial (Fin N) B) :
    evalAt B a p ∈ B ⊔ Algebra.adjoin k (Set.range a) := by
  rw [evalAt_eq_sum]
  refine Subalgebra.sum_mem _ fun d _ => Subalgebra.mul_mem _ (Algebra.mem_sup_left (p.coeff d).2) ?_
  exact Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _
    (Algebra.mem_sup_right (Algebra.subset_adjoin (Set.mem_range_self i))) _

theorem evalMapped_mem_sup_adjoin_range {B S : Subalgebra k Ω} {N : ℕ} (a : Fin N → Ω) (φ : B →ₐ[k] Ω) (hφ : ∀ b, φ b ∈ S)
    (p : MvPolynomial (Fin N) B) : evalMapped φ a p ∈ S ⊔ Algebra.adjoin k (Set.range a) := by
  rw [evalMapped_eq_sum]
  refine Subalgebra.sum_mem _ fun d _ => Subalgebra.mul_mem _ (Algebra.mem_sup_left (hφ _)) ?_
  exact Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _
    (Algebra.mem_sup_right (Algebra.subset_adjoin (Set.mem_range_self i))) _

theorem div_mem_localRing_of_norm_eq_one {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L) {x y : Ω} (hx : x ∈ C.R) (hy : y ∈ C.R)
    (h1 : ‖y‖ = 1) : x / y ∈ C.R := by
  obtain ⟨B, -, hR⟩ := C.aff
  have hx' : x ∈ localizationSetAtCenter (normValuation Ω) B := by rw [← hR]; exact hx
  have hy' : y ∈ localizationSetAtCenter (normValuation Ω) B := by rw [← hR]; exact hy
  obtain ⟨g1, hg1, h1', hh1, w1, rfl⟩ := hx'
  obtain ⟨g2, hg2, h2, hh2, w2, rfl⟩ := hy'
  have n1 := norm_eq_one_of_normValuation_eq_one w1
  have n2 := norm_eq_one_of_normValuation_eq_one w2
  have hh10 : h1' ≠ 0 := fun h => by rw [h, norm_zero] at n1; exact zero_ne_one n1
  have hh20 : h2 ≠ 0 := fun h => by rw [h, norm_zero] at n2; exact zero_ne_one n2
  have ng2 : ‖g2‖ = 1 := by rw [norm_div, n2, div_one] at h1; exact h1
  have hg20 : g2 ≠ 0 := fun h => by rw [h, norm_zero] at ng2; exact zero_ne_one ng2
  have : (g1 / h1') / (g2 / h2) ∈ localizationSetAtCenter (normValuation Ω) B :=
    ⟨g1 * h2, Subalgebra.mul_mem _ hg1 hh2, h1' * g2, Subalgebra.mul_mem _ hh1 hg2,
      normValuation_eq_one_of_norm_eq_one (by rw [norm_mul, n1, ng2, one_mul]), by field_simp⟩
  rw [← hR] at this
  exact this

namespace ChartExtensionData
variable (D : ChartExtensionData k Ω)

theorem div_mem_productChartRing {g h : Ω} (hg : g ∈ D.C.R ⊔ Algebra.adjoin k (Set.range D.d0))
    (hh : h ∈ D.C.R ⊔ Algebra.adjoin k (Set.range D.d0)) (h1 : ‖h‖ = 1) : g / h ∈ productChartRing D.C D.d0 :=
  ⟨g, hg, h, hh, normValuation_eq_one_of_norm_eq_one h1, rfl⟩

theorem pullbackRing_le_centerSubalgebra (R : Subalgebra k Ω) (hBR : D.B₀ ≤ R) : D.pullbackRing ≤ localizationAtCenterSubalgebra (normValuation Ω) (R ⊔ Algebra.adjoin k (Set.range D.d)) := by
  intro x hx
  obtain ⟨h, hΨ⟩ := D.mem_pullbackRing_iff.1 hx
  obtain ⟨p, q, hn, hxe, -⟩ := D.exists_fraction_repr_of_extendedMap_mem ⟨x, h⟩ hΨ
  have hsub : D.B₀ ⊔ Algebra.adjoin k (Set.range D.d) ≤ R ⊔ Algebra.adjoin k (Set.range D.d) :=
    sup_le_sup_right hBR _
  exact ⟨_, hsub (evalAt_mem_sup_adjoin_range D.d p), _, hsub (evalAt_mem_sup_adjoin_range D.d q), normValuation_eq_one_of_norm_eq_one (D.norm_evalAt_eq_one_of_norm_evalMapped_eq_one q hn), hxe⟩

theorem norm_evalMapped_eq_one (q : MvPolynomial (Fin D.M) D.B₀) (hq : ‖evalAt D.B₀ D.d q‖ = 1)
    (hpres : ∀ α, ‖D.restrictEmbedding (q.coeff α)‖ = ‖((q.coeff α : D.B₀) : Ω)‖) : ‖evalMapped D.restrictEmbedding D.d0 q‖ = 1 := by
  obtain ⟨α, hα⟩ := exists_norm_coeff_eq_one_of_norm_evalAt_eq_one (fun i => (D.norm_gaussParameters i).le) D.hB₀1 q hq
  refine le_antisymm (D.norm_evalMapped_le_one q) ?_
  have := norm_coeff_le_norm_evalMapped D.hGd0 D.restrictEmbedding (fun b => D.hσF _) q α
  rw [hpres, hα] at this
  exact this

theorem extendedMap_eq_evalMapped_div (p q : MvPolynomial (Fin D.M) D.B₀) (y : adjoinTuple D.L₁ D.d)
    (hy : (y : Ω) = evalAt D.B₀ D.d p / evalAt D.B₀ D.d q) : D.extendedMap y = evalMapped D.restrictEmbedding D.d0 p / evalMapped D.restrictEmbedding D.d0 q := by
  have : y = D.evalGaussParameters p / D.evalGaussParameters q := Subtype.ext (by rw [hy]; simp [coe_evalGaussParameters])
  rw [this, map_div₀, extendedMap_evalGaussParameters, extendedMap_evalGaussParameters]

theorem evalAt_div_mem_pullbackRing (p q : MvPolynomial (Fin D.M) D.B₀) (hq : ‖evalAt D.B₀ D.d q‖ = 1)
    (hpres : ∀ α, ‖D.restrictEmbedding (q.coeff α)‖ = ‖((q.coeff α : D.B₀) : Ω)‖) :
    evalAt D.B₀ D.d p / evalAt D.B₀ D.d q ∈ D.pullbackRing := by
  refine D.mem_pullbackRing_iff.2 ⟨?_, ?_⟩
  · rw [← coe_evalGaussParameters, ← coe_evalGaussParameters]
    exact ((D.evalGaussParameters p) / (D.evalGaussParameters q)).2
  · rw [D.extendedMap_eq_evalMapped_div p q _ rfl]
    exact D.div_mem_productChartRing (evalMapped_mem_sup_adjoin_range _ _ (fun b => D.hCB ⟨(b : Ω), D.hB₀L _ b.2⟩ b.2) p)
      (evalMapped_mem_sup_adjoin_range _ _ (fun b => D.hCB ⟨(b : Ω), D.hB₀L _ b.2⟩ b.2) q)
      (D.norm_evalMapped_eq_one q hq hpres)

theorem norm_restrictExtendedMap_eq_one_of_norm_eq_one (p q : MvPolynomial (Fin D.M) D.B₀) (hq : ‖evalAt D.B₀ D.d q‖ = 1)
    (hpres : ∀ α, ‖D.restrictEmbedding (q.coeff α)‖ = ‖((q.coeff α : D.B₀) : Ω)‖ ∧ ‖D.restrictEmbedding (p.coeff α)‖ = ‖((p.coeff α : D.B₀) : Ω)‖)
    (f : D.pullbackRing) (hf : (f : Ω) = evalAt D.B₀ D.d p / evalAt D.B₀ D.d q) (h1 : ‖(f : Ω)‖ = 1) : ‖D.restrictExtendedMap f‖ = 1 := by
  rw [restrictExtendedMap_apply, D.extendedMap_eq_evalMapped_div p q _ hf, norm_div, D.norm_evalMapped_eq_one q hq fun α => (hpres α).1, div_one]
  have hp : ‖evalAt D.B₀ D.d p‖ = 1 := by
    rw [hf, norm_div, hq, div_one] at h1
    exact h1
  exact D.norm_evalMapped_eq_one p hp fun α => (hpres α).2

theorem gaussParameters_mem_pullbackRing (i) : D.d i ∈ D.pullbackRing :=
  D.mem_pullbackRing_iff.2 ⟨PushedEmbedding.mem_adjoinTuple D.L₁ D.d i, by
    rw [D.extendedMap_eq_targetGaussParameters i _ rfl]
    exact le_localizationAtCenterSubalgebra _ (Algebra.mem_sup_right (Algebra.subset_adjoin ⟨i, rfl⟩))⟩

theorem mem_pullbackRing_of_mem_integralSubalgebra (x : D.L₁) (hx : (x : Ω) ∈ D.B₀) : (x : Ω) ∈ D.pullbackRing :=
  D.mem_pullbackRing_iff.2 ⟨(le_sup_left : D.L₁ ≤ adjoinTuple D.L₁ D.d) x.2, by
    rw [D.extendedMap_eq_embedding x _ rfl]
    exact le_localizationAtCenterSubalgebra _ (Algebra.mem_sup_left (D.hCB x hx))⟩

theorem restrictExtendedMap_eq_embedding (x : D.L₁) (f : D.pullbackRing) (h : (f : Ω) = x) : D.restrictExtendedMap f = D.σ x := D.extendedMap_eq_embedding x _ h

theorem restrictExtendedMap_eq_targetGaussParameters (i) (f : D.pullbackRing) (h : (f : Ω) = D.d i) : D.restrictExtendedMap f = D.d0 i := D.extendedMap_eq_targetGaussParameters i _ h

theorem inv_mem_pullbackRing (f : D.pullbackRing) (h1 : ‖D.restrictExtendedMap f‖ = 1) : (f : Ω)⁻¹ ∈ D.pullbackRing := by
  have hf : (f : Ω) ∈ adjoinTuple D.L₁ D.d := D.pullbackRing_le_adjoinTuple f.2
  refine D.mem_pullbackRing_iff.2 ⟨IntermediateField.inv_mem _ hf, ?_⟩
  have e : (⟨(f : Ω)⁻¹, IntermediateField.inv_mem _ hf⟩ : adjoinTuple D.L₁ D.d) = (⟨f, hf⟩ : adjoinTuple D.L₁ D.d)⁻¹ := rfl
  rw [e, map_inv₀]
  obtain ⟨g, hg, h, hh, hh1, e2⟩ := D.restrictExtendedMap_mem_productChartRing f
  have e3 : D.extendedMap ⟨f, hf⟩ = g / h := e2
  rw [e3, inv_div]
  have nh := norm_eq_one_of_normValuation_eq_one hh1
  have ng : ‖g‖ = 1 := by
    rw [restrictExtendedMap_apply, e3, norm_div, nh, div_one] at h1
    exact h1
  exact ⟨h, hh, g, hg, normValuation_eq_one_of_norm_eq_one ng, rfl⟩

theorem norm_restrictExtendedMap_le_one (f : D.pullbackRing) : ‖D.restrictExtendedMap f‖ ≤ 1 := norm_le_one_of_mem_sup_adjoin D.norm_targetGaussParameters D.norm_le_one_of_mem_localRing (D.restrictExtendedMap_mem_productChartRing f)

theorem isAdmissible_restrictExtendedMap : Desingularization.HenselianFunctions.IsAdmissible (HenselianRepresentation.idealNormLtOne D.pullbackRing) (D.restrictExtendedMap : D.pullbackRing →+* Ω) := by
  refine ⟨D.norm_restrictExtendedMap_le_one, fun f hf => ?_⟩
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, hΨ⟩ := D.mem_pullbackRing_iff.1 x.2
    obtain ⟨p, q, hn, hxe, hΨe⟩ := D.exists_fraction_repr_of_extendedMap_mem ⟨x, h⟩ hΨ
    have hq := D.norm_evalAt_eq_one_of_norm_evalMapped_eq_one q hn
    have hp : ‖evalAt D.B₀ D.d p‖ < 1 := by
      have hx' : ‖(x : Ω)‖ < 1 := hx
      rw [hxe, norm_div, hq, div_one] at hx'
      exact hx'
    show ‖D.extendedMap ⟨x, h⟩‖ < 1
    rw [hΨe, norm_div, hn, div_one]
    exact D.norm_evalMapped_lt_one_of_norm_evalAt_lt_one p hp
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
  | smul a x _ hx =>
    rw [smul_eq_mul, map_mul, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (D.norm_restrictExtendedMap_le_one a)) hx

end ChartExtensionData
end
end ChartExtension
end Desingularization.SemistableReduction.EquivariantActions

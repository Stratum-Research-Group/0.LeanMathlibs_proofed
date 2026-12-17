import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.StableCharts.BoundaryParameters
open scoped NNReal
open MvPolynomial Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts
universe u
namespace Desingularization.SemistableReduction.OneParameterFlows.BallPoints
open Desingularization.SemistableReduction.FormalFlows Desingularization.SemistableReduction.FormalFlows.UnitBallMonomials

theorem isAlgClosed_residueField_valuationSubring {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0) :
    IsAlgClosed (IsLocalRing.ResidueField w.valuationSubring) := by
  set O := w.valuationSubring
  refine IsAlgClosed.of_exists_root _ (fun q hq hirr => ?_)
  have hl : q ∈ Polynomial.lifts (IsLocalRing.residue O) :=
    (Polynomial.lifts_iff_coeff_lifts q).2 (fun n => IsLocalRing.residue_surjective _)
  obtain ⟨q0, hmap, hdeg, hmon⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hq
  have hinj : Function.Injective O.subtype := fun a b h => Subtype.ext h
  have hdeg1 : (q0.map O.subtype).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective hinj, hdeg]
    exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg1
  have hint : IsIntegral O x := ⟨q0, hmon, by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map] at hx; exact hx⟩
  have hx1 : w x ≤ 1 := (Valuation.valuationSubring.integers w).isIntegral_iff_v_le_one.1 hint
  refine ⟨IsLocalRing.residue O ⟨x, (w.mem_valuationSubring_iff _).2 hx1⟩, ?_⟩
  have h0 : q0.eval (⟨x, (w.mem_valuationSubring_iff _).2 hx1⟩ : O) = 0 := by
    apply hinj
    rw [map_zero, ← Polynomial.eval₂_hom, ← Polynomial.eval_map]
    exact hx
  rw [← hmap, Polynomial.eval_map, Polynomial.eval₂_hom, h0, map_zero]

theorem exists_valuation_eval_eq_one_of_isAlgClosed {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} {σ : Type*}
    (p : MvPolynomial σ Ω) (hp : ∀ β, w (p.coeff β) ≤ 1) (β₀ : σ →₀ ℕ) (hβ : w (p.coeff β₀) = 1) :
    ∃ v : σ → Ω, (∀ j, w (v j) ≤ 1) ∧ w (eval v p) = 1 := by
  classical
  set O := w.valuationSubring
  have := isAlgClosed_residueField_valuationSubring w
  obtain ⟨q, hq⟩ : p ∈ Set.range (MvPolynomial.map O.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨β, -, rfl⟩ := (MvPolynomial.mem_coeffs_iff).1 hc
    exact ⟨⟨_, (w.mem_valuationSubring_iff _).2 (hp β)⟩, rfl⟩
  set qb := q.map (IsLocalRing.residue O)
  have hunit : IsUnit (q.coeff β₀) := by
    have hval : w ((q.coeff β₀ : O) : Ω) = 1 := by
      rw [← hβ, ← hq, MvPolynomial.coeff_map]; rfl
    have hne : ((q.coeff β₀ : O) : Ω) ≠ 0 := by
      intro h; rw [h, map_zero] at hval; exact zero_ne_one hval
    refine isUnit_iff_exists_inv.2 ⟨⟨((q.coeff β₀ : O) : Ω)⁻¹, ?_⟩, ?_⟩
    · rw [w.mem_valuationSubring_iff, map_inv₀, hval, inv_one]
    · exact Subtype.ext (by simp [hne])
  have hqb : qb ≠ 0 := by
    intro h0
    have hc : (IsLocalRing.residue O) (q.coeff β₀) = 0 := by
      rw [← MvPolynomial.coeff_map]
      change qb.coeff β₀ = 0
      rw [h0, MvPolynomial.coeff_zero_apply]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hunit hc
  obtain ⟨r, hr⟩ : ∃ r : σ → IsLocalRing.ResidueField O, eval r qb ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hqb (MvPolynomial.funext fun x => by rw [hall x, map_zero])
  choose a ha using fun i => IsLocalRing.residue_surjective (R := O) (r i)
  have hra : r = fun i => IsLocalRing.residue O (a i) := funext fun i => (ha i).symm
  refine ⟨fun i => (a i : Ω), fun i => (w.mem_valuationSubring_iff _).1 (a i).2, ?_⟩
  have e1 : eval r qb = IsLocalRing.residue O (eval a q) := by
    rw [hra]
    simp only [qb, MvPolynomial.eval_map]
    rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂]
    rfl
  have e2 : eval (fun i => (a i : Ω)) p = ((eval a q : O) : Ω) := by
    rw [← hq, MvPolynomial.eval_map, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
    change _ = O.subtype (eval₂ (RingHom.id O) a q)
    rw [MvPolynomial.hom_eval₂]
    rfl
  rw [e2]
  apply valuation_eq_one_of_isUnit
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, ← e1]
  exact hr

theorem valuation_eval_sub_eval_lt_one {Ω : Type*} [Field Ω] (w : Valuation Ω ℝ≥0) {σ : Type*}
    (p p' : MvPolynomial σ Ω) (h : ∀ β, w (p'.coeff β - p.coeff β) < 1) (v : σ → Ω)
    (hv : ∀ j, w (v j) ≤ 1) : w (eval v p' - eval v p) < 1 := by
  classical
  rw [← map_sub, MvPolynomial.eval_eq]
  refine w.map_sum_lt one_ne_zero fun d _ => ?_
  rw [map_mul, AddMonoidAlgebra.coeff_sub_apply]
  refine lt_of_le_of_lt (mul_le_of_le_one_right' ?_) (h d)
  rw [map_prod]
  exact Finset.prod_le_one₀ (fun _ _ => zero_le) (fun i _ => by
    rw [map_pow]; exact pow_le_one₀ zero_le (hv i))

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

theorem exists_algHom_inUnitBall_nonBoundaryParam_eq_mul [IsAlgClosed Ω] (hP : ExistsUniquePointOfCoordinates k Ω w) (C : MonomialChart w K) (τ : Ω) (hτ : w τ < 1)
    (v : Fin C.c → Ω) (hv1 : ∀ j, w (v j) ≤ 1) :
    ∃ Q : C.R →ₐ[k] Ω, InUnitBall w C.R C.x Q ∧ (∀ i, Q (boundaryParam C i) = C.x i) ∧
      (∀ j, Q (nonBoundaryParam C j) = τ * v j) := by
  have hv : ∀ j, w (τ * v j) < 1 := fun j => by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (hv1 j)) hτ
  set T : C.CoordinateIndex → Ω := Sum.elim C.x (Sum.elim (fun j => τ * v j) C.W)
  have hcent : IsCentred w C C.R.val := fun f => ⟨valuation_le_one C f, id⟩
  obtain ⟨Q, ⟨hQt, hQ⟩, -⟩ := hP K C Ω w C.R.val hcent T (by
    intro i f hf
    rcases i with i | j | l
    · simp [T, hf, MonomialChart.coordinates]
    · simp only [Subalgebra.coe_val, T, Sum.elim_inr, Sum.elim_inl]
      rw [hf]
      simp only [MonomialChart.coordinates, Sum.elim_inr, Sum.elim_inl]
      refine lt_of_le_of_lt (w.map_sub _ _) (max_lt (hv j) (C.y_mem j).2)
    · simp [T, hf, MonomialChart.coordinates])
  refine ⟨Q, ⟨fun f => by simpa using hQ f, fun i f hf => ?_⟩, fun i => hQt (Sum.inl i) _ rfl,
    fun j => hQt (Sum.inr (Sum.inl j)) _ rfl⟩
  rw [hQt (Sum.inl i) f hf]
  simp only [T, Sum.elim_inl, hf, sub_self, map_zero]
  exact (Valuation.pos_iff w).2 (monomialCoordinates_ne_zero C i)

end Desingularization.SemistableReduction.OneParameterFlows.BallPoints

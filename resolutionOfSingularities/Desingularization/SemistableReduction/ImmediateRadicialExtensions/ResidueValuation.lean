import Desingularization.SemistableReduction.ImmediateRadicialExtensions.ResidueSeminorm
open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ : ℝ≥0} {A : Subalgebra k K} {W : K}

theorem residueSeminorm_zero : residueSeminorm v θ ρ A W 0 = 0 := by
  simpa using residueSeminorm_divisor_mul (A := A) (W := W) (v := v) (θ := θ) (ρ := ρ) A.zero_mem

def residueZeroIdeal (h : DivisionHypotheses v θ ρ A W) : Ideal A where
  carrier := {g | residueSeminorm v θ ρ A W (g : K) = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, Subalgebra.coe_add] at *
    exact le_antisymm ((residueSeminorm_add_le_max h a.2 b.2).trans (by rw [ha, hb, max_self])) zero_le
  zero_mem' := by simp only [Set.mem_setOf_eq, ZeroMemClass.coe_zero]; exact residueSeminorm_zero
  smul_mem' c g hg := by
    simp only [Set.mem_setOf_eq, smul_eq_mul, Subalgebra.coe_mul] at *
    rw [mul_comm]; exact le_antisymm ((residueSeminorm_mul_le h g.2 c.2).trans (by rw [hg, zero_mul])) zero_le

theorem residueZeroIdeal_isMaximal (h : DivisionHypotheses v θ ρ A W) : (residueZeroIdeal h).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 => ?_, fun J x hle hx hxJ => ?_⟩
  · have h1' : residueSeminorm v θ ρ A W (1 : K) = 0 := h1
    rw [residueSeminorm_of_isIndexZero h A.one_mem isIndexZero_one, map_one] at h1'; exact one_ne_zero h1'
  · rcases residueSeminorm_eq_zero_or_exists_isIndexZero h x.2 with h0 | ⟨γ, hγA, hγ, y, hy, hxy⟩
    · exact absurd h0 hx
    have hinv := h.unit γ hγA hγ
    let g : A := ⟨γ⁻¹, hinv⟩
    let w : A := ⟨W * (y * γ⁻¹), A.mul_mem h.WA (A.mul_mem hy hinv)⟩
    have hw : w ∈ residueZeroIdeal h := residueSeminorm_divisor_mul (A.mul_mem hy hinv)
    have e : (1 : A) = x * g - w := by
      apply Subtype.ext
      change (1 : K) = (x : K) * γ⁻¹ - W * (y * γ⁻¹)
      rw [hxy, add_mul, mul_inv_cancel₀ hγ.1]; ring
    rw [e]; exact J.sub_mem (J.mul_mem_right g hxJ) (hle hw)

noncomputable abbrev fieldQuotient (h : DivisionHypotheses v θ ρ A W) : Field (A ⧸ residueZeroIdeal h) :=
  @Ideal.Quotient.field _ _ (residueZeroIdeal h) (residueZeroIdeal_isMaximal h)

noncomputable def residueValuationFun (h : DivisionHypotheses v θ ρ A W) (y : A ⧸ residueZeroIdeal h) : ℝ≥0 :=
  residueSeminorm v θ ρ A W ((Function.surjInv (Ideal.Quotient.mk_surjective (I := residueZeroIdeal h)) y : A) : K)

theorem residueValuationFun_mk (h : DivisionHypotheses v θ ρ A W) (g : A) : residueValuationFun h (Ideal.Quotient.mk (residueZeroIdeal h) g) = residueSeminorm v θ ρ A W g := by
  unfold residueValuationFun
  have e : Ideal.Quotient.mk (residueZeroIdeal h) (Function.surjInv (Ideal.Quotient.mk_surjective (I := residueZeroIdeal h))
      (Ideal.Quotient.mk (residueZeroIdeal h) g)) = Ideal.Quotient.mk (residueZeroIdeal h) g := Function.surjInv_eq _ _
  rw [Ideal.Quotient.eq] at e
  exact residueSeminorm_eq_of_sub_eq_zero h (Subtype.prop _) g.2 e

noncomputable def residueValuation (h : DivisionHypotheses v θ ρ A W) : Valuation (A ⧸ residueZeroIdeal h) ℝ≥0 where
  toFun := residueValuationFun h
  map_zero' := by rw [← map_zero (Ideal.Quotient.mk (residueZeroIdeal h)), residueValuationFun_mk]; exact residueSeminorm_zero
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk (residueZeroIdeal h)), residueValuationFun_mk, OneMemClass.coe_one, residueSeminorm_of_isIndexZero h A.one_mem isIndexZero_one,
      map_one]
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, residueValuationFun_mk, residueValuationFun_mk, residueValuationFun_mk, Subalgebra.coe_mul]; exact residueSeminorm_mul h a.2 b.2
  map_add_le_max' x y := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_add, residueValuationFun_mk, residueValuationFun_mk, residueValuationFun_mk, Subalgebra.coe_add]; exact residueSeminorm_add_le_max h a.2 b.2

theorem residueValuation_mk (h : DivisionHypotheses v θ ρ A W) (g : A) : residueValuation h (Ideal.Quotient.mk (residueZeroIdeal h) g) = residueSeminorm v θ ρ A W g :=
  residueValuationFun_mk h g

theorem mk_eq_zero_iff_residueSeminorm_eq_zero (h : DivisionHypotheses v θ ρ A W) (g : A) :
    Ideal.Quotient.mk (residueZeroIdeal h) g = 0 ↔ residueSeminorm v θ ρ A W g = 0 := Ideal.Quotient.eq_zero_iff_mem

theorem exists_isIndexZero_mk_eq (h : DivisionHypotheses v θ ρ A W) (y : A ⧸ residueZeroIdeal h) (hy : y ≠ 0) :
    ∃ γ : A, IsIndexZero v θ ρ γ ∧ Ideal.Quotient.mk (residueZeroIdeal h) γ = y := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  rcases residueSeminorm_eq_zero_or_exists_isIndexZero h g.2 with h0 | ⟨γ, hγA, hγ, x, hx, hgx⟩
  · exact absurd ((mk_eq_zero_iff_residueSeminorm_eq_zero h g).2 h0) hy
  refine ⟨⟨γ, hγA⟩, hγ, ?_⟩
  rw [Ideal.Quotient.eq]
  change residueSeminorm v θ ρ A W ((γ : K) - g) = 0
  rw [hgx, show γ - (γ + W * x) = W * (-x) by ring]; exact residueSeminorm_divisor_mul (A.neg_mem hx)

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ : ℝ≥0} {A : Subalgebra k K} {W : K}

set_option synthInstance.maxHeartbeats 400000 in
theorem exists_derivation_expansion (h : DivisionHypotheses v θ ρ A W) (hD : HasBoundedDualDerivations v θ ρ A) : ∃ (n : ℕ) (τ : Fin n → A)
    (d : Fin n → A → A) (C : ℝ≥0), (∀ j (g : A), Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ (d j g : K) ≤ C * Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ (g : K)) ∧
    ∀ (D : Derivation k (A ⧸ residueZeroIdeal h) (A ⧸ residueZeroIdeal h)) (g : A), D (Ideal.Quotient.mk (residueZeroIdeal h) g) =
      ∑ j, Ideal.Quotient.mk (residueZeroIdeal h) (d j g) * D (Ideal.Quotient.mk (residueZeroIdeal h) (τ j)) := by
  obtain ⟨-, -, n, τ, d, C, hK, hd⟩ := hD
  refine ⟨n, τ, d, C, hd, fun D g => ?_⟩
  let D' : Derivation k A (A ⧸ residueZeroIdeal h) := D.compAlgebraMap A
  have h1 : D'.liftKaehlerDifferential (KaehlerDifferential.D k A g) = D' g :=
    D'.liftKaehlerDifferential_comp_D g
  rw [hK g, map_sum] at h1
  rw [← show D' g = D (Ideal.Quotient.mk (residueZeroIdeal h) g) from rfl, ← h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Algebra.smul_def, Derivation.liftKaehlerDifferential_comp_D]
  rfl

theorem hasBoundedDerivations_quotient (h : DivisionHypotheses v θ ρ A W) (hD : HasBoundedDualDerivations v θ ρ A) :
    letI := fieldQuotient h; HasBoundedDerivations k (residueValuation h) := by
  let _ := fieldQuotient h
  obtain ⟨n, τ, d, C, hd, key⟩ := exists_derivation_expansion h hD
  intro D
  refine ⟨C * ∑ j, residueValuation h (D (Ideal.Quotient.mk (residueZeroIdeal h) (τ j))), fun y => ?_⟩
  by_cases hy : y = 0
  · rw [hy, map_zero, map_zero]; exact zero_le
  obtain ⟨γ, hγ, rfl⟩ := exists_isIndexZero_mk_eq h y hy
  rw [key D γ, residueValuation_mk, residueSeminorm_of_isIndexZero h γ.2 hγ]
  refine (residueValuation h).map_sum_le fun j _ => ?_
  rw [map_mul, residueValuation_mk]
  calc residueSeminorm v θ ρ A W (d j γ : K) * residueValuation h (D (Ideal.Quotient.mk (residueZeroIdeal h) (τ j)))
      ≤ (C * v γ) * ∑ j, residueValuation h (D (Ideal.Quotient.mk (residueZeroIdeal h) (τ j))) :=
        mul_le_mul' (residueSeminorm_apply_le_gaussNorm_apply.trans ((hd j γ).trans (by rw [gaussNorm_of_isIndexZero h.const le_rfl hγ])))
          (Finset.single_le_sum (f := fun j => residueValuation h (D (Ideal.Quotient.mk (residueZeroIdeal h) (τ j))))
            (fun _ _ => zero_le) (Finset.mem_univ j))
    _ = C * (∑ j, residueValuation h (D (Ideal.Quotient.mk (residueZeroIdeal h) (τ j)))) * v γ := by ring

theorem essFiniteType_quotient_residueZeroIdeal (h : DivisionHypotheses v θ ρ A W) (hD : HasBoundedDualDerivations v θ ρ A) : Algebra.EssFiniteType k (A ⧸ residueZeroIdeal h) := by
  have := hD.1
  exact Algebra.EssFiniteType.of_surjective (Ideal.Quotient.mkₐ k (residueZeroIdeal h))
    (Ideal.Quotient.mkₐ_surjective k (residueZeroIdeal h))

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields

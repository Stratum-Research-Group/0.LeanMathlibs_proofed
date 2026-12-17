import Desingularization.LogResolution.UniformizationStates.ResidueSeminorm
open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ : ℝ≥0} {A : Subalgebra k K} {W : K}

theorem residueSeminorm_zero : residueSeminorm v θ ρ A W 0 = 0 := by
  simpa using residueSeminorm_W_mul_eq_zero (A := A) (W := W) (v := v) (θ := θ) (ρ := ρ) A.zero_mem

def residueZeroIdeal (h : WeierstrassDivisionData v θ ρ A W) : Ideal A where
  carrier := {g | residueSeminorm v θ ρ A W (g : K) = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, Subalgebra.coe_add] at *
    exact le_antisymm ((residueSeminorm_add_le h a.2 b.2).trans (by rw [ha, hb, max_self])) zero_le
  zero_mem' := by simp only [Set.mem_setOf_eq, ZeroMemClass.coe_zero]; exact residueSeminorm_zero
  smul_mem' c g hg := by
    simp only [Set.mem_setOf_eq, smul_eq_mul, Subalgebra.coe_mul] at *
    rw [mul_comm]; exact le_antisymm ((residueSeminorm_mul_le h g.2 c.2).trans (by rw [hg, zero_mul])) zero_le

theorem residueZeroIdeal_isMaximal (h : WeierstrassDivisionData v θ ρ A W) : (residueZeroIdeal h).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 => ?_, fun J x hle hx hxJ => ?_⟩
  · have h1' : residueSeminorm v θ ρ A W (1 : K) = 0 := h1
    rw [residueSeminorm_eq_valuation_of_isIndexZero h A.one_mem isIndexZero_one, map_one] at h1'; exact one_ne_zero h1'
  · rcases residueSeminorm_eq_zero_or_exists_isIndexZero h x.2 with h0 | ⟨γ, hγA, hγ, y, hy, hxy⟩
    · exact absurd h0 hx
    have hinv := h.unit γ hγA hγ
    let g : A := ⟨γ⁻¹, hinv⟩
    let w : A := ⟨W * (y * γ⁻¹), A.mul_mem h.WA (A.mul_mem hy hinv)⟩
    have hw : w ∈ residueZeroIdeal h := residueSeminorm_W_mul_eq_zero (A.mul_mem hy hinv)
    have e : (1 : A) = x * g - w := by
      apply Subtype.ext
      change (1 : K) = (x : K) * γ⁻¹ - W * (y * γ⁻¹)
      rw [hxy, add_mul, mul_inv_cancel₀ hγ.1]; ring
    rw [e]; exact J.sub_mem (J.mul_mem_right g hxJ) (hle hw)

noncomputable abbrev fieldQuotient (h : WeierstrassDivisionData v θ ρ A W) : Field (A ⧸ residueZeroIdeal h) :=
  @Ideal.Quotient.field _ _ (residueZeroIdeal h) (residueZeroIdeal_isMaximal h)

noncomputable def residueSeminormQuotient (h : WeierstrassDivisionData v θ ρ A W) (y : A ⧸ residueZeroIdeal h) : ℝ≥0 :=
  residueSeminorm v θ ρ A W ((Function.surjInv (Ideal.Quotient.mk_surjective (I := residueZeroIdeal h)) y : A) : K)

theorem residueSeminormQuotient_mk (h : WeierstrassDivisionData v θ ρ A W) (g : A) : residueSeminormQuotient h (Ideal.Quotient.mk (residueZeroIdeal h) g) = residueSeminorm v θ ρ A W g := by
  unfold residueSeminormQuotient
  have e : Ideal.Quotient.mk (residueZeroIdeal h) (Function.surjInv (Ideal.Quotient.mk_surjective (I := residueZeroIdeal h))
      (Ideal.Quotient.mk (residueZeroIdeal h) g)) = Ideal.Quotient.mk (residueZeroIdeal h) g := Function.surjInv_eq _ _
  rw [Ideal.Quotient.eq] at e
  exact residueSeminorm_congr_of_sub h (Subtype.prop _) g.2 e

noncomputable def residueValuation (h : WeierstrassDivisionData v θ ρ A W) : Valuation (A ⧸ residueZeroIdeal h) ℝ≥0 where
  toFun := residueSeminormQuotient h
  map_zero' := by rw [← map_zero (Ideal.Quotient.mk (residueZeroIdeal h)), residueSeminormQuotient_mk]; exact residueSeminorm_zero
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk (residueZeroIdeal h)), residueSeminormQuotient_mk, OneMemClass.coe_one, residueSeminorm_eq_valuation_of_isIndexZero h A.one_mem isIndexZero_one,
      map_one]
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, residueSeminormQuotient_mk, residueSeminormQuotient_mk, residueSeminormQuotient_mk, Subalgebra.coe_mul]; exact residueSeminorm_mul h a.2 b.2
  map_add_le_max' x y := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_add, residueSeminormQuotient_mk, residueSeminormQuotient_mk, residueSeminormQuotient_mk, Subalgebra.coe_add]; exact residueSeminorm_add_le h a.2 b.2

theorem residueValuation_mk (h : WeierstrassDivisionData v θ ρ A W) (g : A) : residueValuation h (Ideal.Quotient.mk (residueZeroIdeal h) g) = residueSeminorm v θ ρ A W g :=
  residueSeminormQuotient_mk h g

theorem mk_eq_zero_iff_residueSeminorm_eq_zero (h : WeierstrassDivisionData v θ ρ A W) (g : A) :
    Ideal.Quotient.mk (residueZeroIdeal h) g = 0 ↔ residueSeminorm v θ ρ A W g = 0 := Ideal.Quotient.eq_zero_iff_mem

theorem exists_isIndexZero_mk_eq (h : WeierstrassDivisionData v θ ρ A W) (y : A ⧸ residueZeroIdeal h) (hy : y ≠ 0) :
    ∃ γ : A, IsIndexZero v θ ρ γ ∧ Ideal.Quotient.mk (residueZeroIdeal h) γ = y := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  rcases residueSeminorm_eq_zero_or_exists_isIndexZero h g.2 with h0 | ⟨γ, hγA, hγ, x, hx, hgx⟩
  · exact absurd ((mk_eq_zero_iff_residueSeminorm_eq_zero h g).2 h0) hy
  refine ⟨⟨γ, hγA⟩, hγ, ?_⟩
  rw [Ideal.Quotient.eq]
  change residueSeminorm v θ ρ A W ((γ : K) - g) = 0
  rw [hgx, show γ - (γ + W * x) = W * (-x) by ring]; exact residueSeminorm_W_mul_eq_zero (A.neg_mem hx)

end

end Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

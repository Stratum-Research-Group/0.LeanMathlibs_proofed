import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.QuotientNorm
open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CoefficientBounds

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ : ℝ≥0} {A : Subalgebra k K} {W : K}

theorem bound_zero : Q v θ ρ A W 0 = 0 := by
  simpa using quot_X (A := A) (W := W) (v := v) (θ := θ) (ρ := ρ) A.zero_mem

def primePow (h : CoefficientHypotheses v θ ρ A W) : Ideal A where
  carrier := {g | Q v θ ρ A W (g : K) = 0}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, Subalgebra.coe_add] at *
    exact le_antisymm ((quot_add_le h a.2 b.2).trans (by rw [ha, hb, max_self])) zero_le
  zero_mem' := by simp only [Set.mem_setOf_eq, ZeroMemClass.coe_zero]; exact bound_zero
  smul_mem' c g hg := by
    simp only [Set.mem_setOf_eq, smul_eq_mul, Subalgebra.coe_mul] at *
    rw [mul_comm]; exact le_antisymm ((quot_mul_le h g.2 c.2).trans (by rw [hg, zero_mul])) zero_le

theorem powIdeal_le_maximalIdeal (h : CoefficientHypotheses v θ ρ A W) : (primePow h).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 => ?_, fun J x hle hx hxJ => ?_⟩
  · have h1' : Q v θ ρ A W (1 : K) = 0 := h1
    rw [quot_minIndex_eq h A.one_mem constantCoeff_one, map_one] at h1'
    exact one_ne_zero h1'
  · rcases quot_mk h x.2 with h0 | ⟨γ, hγA, hγ, y, hy, hxy⟩
    · exact absurd h0 hx
    have hinv := h.unit γ hγA hγ
    let g : A := ⟨γ⁻¹, hinv⟩
    let w : A := ⟨W * (y * γ⁻¹), A.mul_mem h.WA (A.mul_mem hy hinv)⟩
    have hw : w ∈ primePow h := quot_X (A.mul_mem hy hinv)
    have e : (1 : A) = x * g - w := by
      apply Subtype.ext
      change (1 : K) = (x : K) * γ⁻¹ - W * (y * γ⁻¹)
      rw [hxy, add_mul, mul_inv_cancel₀ hγ.1]; ring
    rw [e]
    exact J.sub_mem (J.mul_mem_right g hxJ) (hle hw)

noncomputable abbrev fieldH (h : CoefficientHypotheses v θ ρ A W) : Field (A ⧸ primePow h) :=
  @Ideal.Quotient.field _ _ (primePow h) (powIdeal_le_maximalIdeal h)

noncomputable def fractionField (h : CoefficientHypotheses v θ ρ A W) (y : A ⧸ primePow h) : ℝ≥0 :=
  Q v θ ρ A W ((Function.surjInv (Ideal.Quotient.mk_surjective (I := primePow h)) y : A) : K)

theorem fractionRing_mk (h : CoefficientHypotheses v θ ρ A W) (g : A) : fractionField h (Ideal.Quotient.mk (primePow h) g) = Q v θ ρ A W g := by
  unfold fractionField
  have e : Ideal.Quotient.mk (primePow h) (Function.surjInv (Ideal.Quotient.mk_surjective (I := primePow h))
      (Ideal.Quotient.mk (primePow h) g)) = Ideal.Quotient.mk (primePow h) g := Function.surjInv_eq _ _
  rw [Ideal.Quotient.eq] at e
  exact quot_congr h (Subtype.prop _) g.2 e

noncomputable def valuationH (h : CoefficientHypotheses v θ ρ A W) : Valuation (A ⧸ primePow h) ℝ≥0 where
  toFun := fractionField h
  map_zero' := by rw [← map_zero (Ideal.Quotient.mk (primePow h)), fractionRing_mk]; exact bound_zero
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk (primePow h)), fractionRing_mk, OneMemClass.coe_one, quot_minIndex_eq h A.one_mem constantCoeff_one,
      map_one]
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, fractionRing_mk, fractionRing_mk, fractionRing_mk, Subalgebra.coe_mul]; exact quot_mul h a.2 b.2
  map_add_le_max' x y := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_add, fractionRing_mk, fractionRing_mk, fractionRing_mk, Subalgebra.coe_add]; exact quot_add_le h a.2 b.2

theorem valuation_mk (h : CoefficientHypotheses v θ ρ A W) (g : A) : valuationH h (Ideal.Quotient.mk (primePow h) g) = Q v θ ρ A W g :=
  fractionRing_mk h g

theorem mk_eq_zero (h : CoefficientHypotheses v θ ρ A W) (g : A) :
    Ideal.Quotient.mk (primePow h) g = 0 ↔ Q v θ ρ A W g = 0 := Ideal.Quotient.eq_zero_iff_mem

theorem exists_constantCoeff (h : CoefficientHypotheses v θ ρ A W) (y : A ⧸ primePow h) (hy : y ≠ 0) :
    ∃ γ : A, initialIndex v θ ρ γ ∧ Ideal.Quotient.mk (primePow h) γ = y := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  rcases quot_mk h g.2 with h0 | ⟨γ, hγA, hγ, x, hx, hgx⟩
  · exact absurd ((mk_eq_zero h g).2 h0) hy
  refine ⟨⟨γ, hγA⟩, hγ, ?_⟩
  rw [Ideal.Quotient.eq]
  change Q v θ ρ A W ((γ : K) - g) = 0
  rw [hgx, show γ - (γ + W * x) = W * (-x) by ring]
  exact quot_X (A.neg_mem hx)

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ : ℝ≥0} {A : Subalgebra k K} {W : K}

set_option synthInstance.maxHeartbeats 400000 in
theorem kaehlerDifferential_eq_sum (h : CoefficientHypotheses v θ ρ A W) (hD : DerivationData v θ ρ A) : ∃ (n : ℕ) (τ : Fin n → A)
    (d : Fin n → A → A) (C : ℝ≥0), (∀ j (g : A), generator v θ ρ (d j g : K) ≤ C * generator v θ ρ (g : K)) ∧
    ∀ (D : Derivation k (A ⧸ primePow h) (A ⧸ primePow h)) (g : A), D (Ideal.Quotient.mk (primePow h) g) =
      ∑ j, Ideal.Quotient.mk (primePow h) (d j g) * D (Ideal.Quotient.mk (primePow h) (τ j)) := by
  obtain ⟨-, -, n, τ, d, C, hK, hd⟩ := hD
  refine ⟨n, τ, d, C, hd, fun D g => ?_⟩
  let D' : Derivation k A (A ⧸ primePow h) := D.compAlgebraMap A
  have h1 : D'.liftKaehlerDifferential (KaehlerDifferential.D k A g) = D' g :=
    D'.liftKaehlerDifferential_comp_D g
  rw [hK g, map_sum] at h1
  rw [← show D' g = D (Ideal.Quotient.mk (primePow h) g) from rfl, ← h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Algebra.smul_def, Derivation.liftKaehlerDifferential_comp_D]
  rfl

theorem isBroad_fieldH (h : CoefficientHypotheses v θ ρ A W) (hD : DerivationData v θ ρ A) :
    letI := fieldH h; IsBroad k (valuationH h) := by
  let _ := fieldH h
  obtain ⟨n, τ, d, C, hd, key⟩ := kaehlerDifferential_eq_sum h hD
  intro D
  refine ⟨C * ∑ j, valuationH h (D (Ideal.Quotient.mk (primePow h) (τ j))), fun y => ?_⟩
  by_cases hy : y = 0
  · rw [hy, map_zero, map_zero]; exact zero_le
  obtain ⟨γ, hγ, rfl⟩ := exists_constantCoeff h y hy
  rw [key D γ, valuation_mk, quot_minIndex_eq h γ.2 hγ]
  refine (valuationH h).map_sum_le fun j _ => ?_
  rw [map_mul, valuation_mk]
  calc Q v θ ρ A W (d j γ : K) * valuationH h (D (Ideal.Quotient.mk (primePow h) (τ j)))
      ≤ (C * v γ) * ∑ j, valuationH h (D (Ideal.Quotient.mk (primePow h) (τ j))) :=
        mul_le_mul' (norm_le_of_bound.trans ((hd j γ).trans (by rw [generatorBound_minIndex h.const le_rfl hγ])))
          (Finset.single_le_sum (f := fun j => valuationH h (D (Ideal.Quotient.mk (primePow h) (τ j))))
            (fun _ _ => zero_le) (Finset.mem_univ j))
    _ = C * (∑ j, valuationH h (D (Ideal.Quotient.mk (primePow h) (τ j)))) * v γ := by ring

theorem isEssFiniteType (h : CoefficientHypotheses v θ ρ A W) (hD : DerivationData v θ ρ A) : Algebra.EssFiniteType k (A ⧸ primePow h) := by
  have := hD.1
  exact Algebra.EssFiniteType.of_surjective (Ideal.Quotient.mkₐ k (primePow h))
    (Ideal.Quotient.mkₐ_surjective k (primePow h))

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.CoefficientBounds

import LargeCharacteristic.LimitLemma.ExpansionContinuity
import LargeCharacteristic.SeriesParameters

noncomputable section

namespace LargeCharacteristic

namespace CoefficientDescent

open MvPowerSeries

private theorem mem_map_pow_of_lowOrder {n : ℕ} {k k₁ : Type*} [Field k] [Field k₁]
    [Algebra k k₁] :
    ∀ (N : ℕ) (g : MvPowerSeries (Fin n) k₁), ExpansionContinuity.LowOrder N g →
      g ∈ Ideal.map (MvPowerSeries.map (algebraMap k k₁)) (seriesMaximalIdeal (Fin n) k ^ N) := by
  intro N
  induction N with
  | zero =>
    intro g _
    rw [pow_zero, Ideal.one_eq_top, Ideal.map_top]
    exact Submodule.mem_top
  | succ N ih =>
    intro g hg
    have h0 : constantCoeff g = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply]
      exact hg 0 (by simp)
    rw [ExpansionContinuity.eq_sum_X_mul_part h0, pow_succ', Ideal.map_mul]
    refine Ideal.sum_mem _ fun i _ =>
      Ideal.mul_mem_mul ?_ (ih _ (ExpansionContinuity.lowOrder_part hg i))
    have hX : (X i : MvPowerSeries (Fin n) k₁) = MvPowerSeries.map (algebraMap k k₁) (X i) := by
      rw [MvPowerSeries.map_X]
    rw [hX]
    exact Ideal.mem_map_of_mem _ (X_mem_seriesMaximalIdeal i)

theorem mem_map_of_forall_linear {n : ℕ} {k k₁ : Type*} [Field k] [Field k₁] [Algebra k k₁]
    (J : Ideal (MvPowerSeries (Fin n) k)) {N : ℕ} (hN : seriesMaximalIdeal (Fin n) k ^ N ≤ J)
    (h : MvPowerSeries (Fin n) k₁)
    (hh : ∀ ℓ : k₁ →ₗ[k] k, (fun e => ℓ (coeff e h) : MvPowerSeries (Fin n) k) ∈ J) :
    h ∈ Ideal.map (MvPowerSeries.map (algebraMap k k₁)) J := by
  classical
  let b := Module.Basis.ofVectorSpace k k₁
  let G : (k₁ →ₗ[k] k) → MvPowerSeries (Fin n) k := fun ℓ e => ℓ (coeff e h)
  let T := (Finsupp.finite_of_degree_lt (σ := Fin n) N).toFinset
  let B := T.biUnion fun e => (b.repr (coeff e h)).support
  let H : MvPowerSeries (Fin n) k₁ :=
    ∑ β ∈ B, C (b β) * MvPowerSeries.map (algebraMap k k₁) (G (b.coord β))
  have hH : H ∈ Ideal.map (MvPowerSeries.map (algebraMap k k₁)) J :=
    Ideal.sum_mem _ fun β _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hh (b.coord β)))
  have hlow : ExpansionContinuity.LowOrder N (h - H) := by
    intro e he
    have heT : e ∈ T := (Set.Finite.mem_toFinset _).2 he
    have hsub : (b.repr (coeff e h)).support ⊆ B :=
      Finset.subset_biUnion_of_mem (fun e => (b.repr (coeff e h)).support) heT
    have hterm : ∀ β, coeff e (C (b β) * MvPowerSeries.map (algebraMap k k₁) (G (b.coord β))) =
        b.repr (coeff e h) β • b β := by
      intro β
      rw [coeff_C_mul, coeff_map, Algebra.smul_def, mul_comm]
      rfl
    rw [map_sub, map_sum, sub_eq_zero, Finset.sum_congr rfl fun β _ => hterm β]
    conv_lhs => rw [← b.linearCombination_repr (coeff e h)]
    rw [Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ hsub (fun i a => a • b i) (fun i _ => zero_smul _ _)]
  have hmem := Ideal.map_mono hN (mem_map_pow_of_lowOrder N _ hlow)
  have hsum := Ideal.add_mem _ hmem hH
  rwa [sub_add_cancel] at hsum

theorem exists_pow_le_span_pow {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (𝔞 : Ideal R) (h𝔞 : 𝔞 ≤ IsLocalRing.maximalIdeal R) {t : R} (ht : t ≠ 0) :
    ∃ κ : ℕ, ∀ m : ℕ, 𝔞 ^ (κ * m) ≤ Ideal.span {t ^ m} := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨b, hb⟩ := IsDiscreteValuationRing.associated_pow_irreducible ht hϖ
  refine ⟨b, fun m => ?_⟩
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have hspan : Ideal.span {t ^ m} = Ideal.span {ϖ ^ (b * m)} := by
    rw [Ideal.span_singleton_eq_span_singleton, pow_mul]
    exact hb.pow_pow
  calc 𝔞 ^ (b * m) ≤ IsLocalRing.maximalIdeal R ^ (b * m) := Ideal.pow_right_mono h𝔞 _
    _ = Ideal.span {t ^ m} := by rw [hspan, hmax, Ideal.span_singleton_pow]

end CoefficientDescent

end LargeCharacteristic

end

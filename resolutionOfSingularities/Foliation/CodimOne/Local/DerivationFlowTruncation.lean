import Foliation.CodimOne.Local.SlicingStatementsWithoutForm

set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false

universe u

namespace Foliation.CodimOne.Local

noncomputable section

open PowerSeries Statement Local Curves.Local.Derivations IsLocalRing

variable {k Ω : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem le_finsupp_sum_id {σ : Type*} (m : σ →₀ ℕ) (v : σ) : m v ≤ m.sum (fun _ e => e) := by
  classical
  by_cases hv : v ∈ m.support
  · exact Finset.single_le_sum (f := fun i => m i) (fun i _ => Nat.zero_le _) hv
  · rw [Finsupp.notMem_support_iff.1 hv]; exact Nat.zero_le _

def truncFlow {D : UniformizationData k Ω} {C : ChartData D} (Vh : Derivation k (ChartCompletion C) (ChartCompletion C)) (v : ParamIndex C) (N : ℕ)
    (f : ChartCompletion C) : ChartCompletion C :=
  ∑ j ∈ Finset.range (N + 1), ((Nat.factorial j : k))⁻¹ • ((-MvPowerSeries.X v) ^ j * (⇑Vh)^[j] f)

theorem coeff_negX_pow_mul_eq_zero {σ κ : Type*} [CommRing κ] (v : σ) (j : ℕ) (g : MvPowerSeries σ κ)
    (m : σ →₀ ℕ) (hm : m v < j) : MvPowerSeries.coeff m ((-MvPowerSeries.X v) ^ j * g) = 0 := by
  have : (MvPowerSeries.X v : MvPowerSeries σ κ) ^ j ∣ (-MvPowerSeries.X v) ^ j * g :=
    ⟨(-1) ^ j * g, by rw [neg_pow]; ring⟩
  exact MvPowerSeries.X_pow_dvd_iff.1 this m hm

theorem flowRetraction_sub_truncFlow_mem {D : UniformizationData k Ω} {C : ChartData D} (Vh : Derivation k (ChartCompletion C) (ChartCompletion C))
    (v : ParamIndex C) (N : ℕ) (f : ChartCompletion C) :
    flowRetraction Vh v f - truncFlow Vh v N f ∈ Ideal.span {(MvPowerSeries.X v : ChartCompletion C)} ^ (N + 1) := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, MvPowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [map_sub, sub_eq_zero]
  have hfac : ∀ j : ℕ, ((Nat.factorial j : C.κ))⁻¹ = algebraMap k C.κ ((Nat.factorial j : k))⁻¹ := by
    intro j; rw [map_inv₀, map_natCast]
  have hL : MvPowerSeries.coeff m (flowRetraction Vh v f) =
      ∑ j ∈ Finset.range (m v + 1), ((Nat.factorial j : C.κ))⁻¹ *
        MvPowerSeries.coeff m ((-MvPowerSeries.X v) ^ j * (⇑Vh)^[j] f) := by
    show (∑ j ∈ Finset.range (m.sum (fun _ e => e) + 1), ((Nat.factorial j : C.κ))⁻¹ *
        MvPowerSeries.coeff m ((-MvPowerSeries.X v) ^ j * (⇑Vh)^[j] f)) = _
    symm
    apply Finset.sum_subset
    · intro j hj
      simp only [Finset.mem_range] at hj ⊢
      have := le_finsupp_sum_id m v
      omega
    · intro j _ hj
      simp only [Finset.mem_range, not_lt] at hj
      rw [coeff_negX_pow_mul_eq_zero v j _ m (by omega), mul_zero]
  have hR : MvPowerSeries.coeff m (truncFlow Vh v N f) =
      ∑ j ∈ Finset.range (m v + 1), ((Nat.factorial j : C.κ))⁻¹ *
        MvPowerSeries.coeff m ((-MvPowerSeries.X v) ^ j * (⇑Vh)^[j] f) := by
    unfold truncFlow
    rw [map_sum]
    have h1 : ∀ j ∈ Finset.range (N + 1), MvPowerSeries.coeff m
        (((Nat.factorial j : k))⁻¹ • ((-MvPowerSeries.X v) ^ j * (⇑Vh)^[j] f)) =
        ((Nat.factorial j : C.κ))⁻¹ * MvPowerSeries.coeff m ((-MvPowerSeries.X v) ^ j * (⇑Vh)^[j] f) := by
      intro j _
      rw [Algebra.smul_def, MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C_mul, hfac]
    rw [Finset.sum_congr rfl h1]
    symm
    apply Finset.sum_subset
    · intro j hj
      simp only [Finset.mem_range] at hj ⊢
      omega
    · intro j _ hj
      simp only [Finset.mem_range, not_lt] at hj
      rw [coeff_negX_pow_mul_eq_zero v j _ m (by omega), mul_zero]
  rw [hL, hR]

theorem truncFlow_zero {D : UniformizationData k Ω} {C : ChartData D} (Vh : Derivation k (ChartCompletion C) (ChartCompletion C)) (v : ParamIndex C)
    (f : ChartCompletion C) : truncFlow Vh v 0 f = f := by
  simp [truncFlow]

theorem flowRetraction_sub_self_mem {D : UniformizationData k Ω} {C : ChartData D} (Vh : Derivation k (ChartCompletion C) (ChartCompletion C))
    (v : ParamIndex C) (f : ChartCompletion C) : flowRetraction Vh v f - f ∈ Ideal.span {(MvPowerSeries.X v : ChartCompletion C)} := by
  have := flowRetraction_sub_truncFlow_mem Vh v 0 f
  rwa [truncFlow_zero, zero_add, pow_one] at this

theorem flowRetraction_algebraMap {D : UniformizationData k Ω} {C : ChartData D} (Vh : Derivation k (ChartCompletion C) (ChartCompletion C))
    (v : ParamIndex C) (a : k) : flowRetraction Vh v (algebraMap k (ChartCompletion C) a) = algebraMap k (ChartCompletion C) a := by
  ext m
  show (∑ j ∈ Finset.range (m.sum (fun _ e => e) + 1), ((Nat.factorial j : C.κ))⁻¹ *
      MvPowerSeries.coeff m ((-MvPowerSeries.X v) ^ j * (⇑Vh)^[j] (algebraMap k (ChartCompletion C) a))) = _
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [Function.iterate_succ_apply, Derivation.map_algebraMap, Function.iterate_fixed (map_zero Vh)]
    simp
  · intro h; simp at h

section Chart

variable {D : UniformizationData k Ω} (C : ChartData D)

theorem completionMap_algebraMap_scalar (cmp : C.R →ₐ[C.κ] ChartCompletion C) (a : k) :
    cmp (algebraMap k C.R a) = algebraMap k (ChartCompletion C) a := by
  rw [IsScalarTower.algebraMap_apply k C.κ C.R, cmp.commutes, ← IsScalarTower.algebraMap_apply]

theorem completionMap_smul_scalar (cmp : C.R →ₐ[C.κ] ChartCompletion C) (a : k) (z : C.R) : cmp (a • z) = a • cmp z := by
  rw [Algebra.smul_def, map_mul, completionMap_algebraMap_scalar, ← Algebra.smul_def]

theorem completionMap_derivation_iterate (cmp : C.R →ₐ[C.κ] ChartCompletion C) (W : Derivation k C.R C.R) (Wh : Derivation k (ChartCompletion C) (ChartCompletion C))
    (hext : IsDerivationExtension cmp.toRingHom W Wh) (j : ℕ) (z : C.R) : cmp ((⇑W)^[j] z) = (⇑Wh)^[j] (cmp z) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    exact (hext _).symm

theorem completionMap_truncatedFlowRetraction (hc : 0 < C.c) (V : logDerivations k C.R C.boundary) (cmp : C.R →ₐ[C.κ] ChartCompletion C)
    (Vh : Derivation k (ChartCompletion C) (ChartCompletion C)) (hcmp : IsChartCompletionMap C cmp)
    (hext : IsDerivationExtension cmp.toRingHom (V : Derivation k C.R C.R) Vh) (N : ℕ) (z : C.R) :
    cmp (truncatedFlowRetraction C hc V N z) = truncFlow Vh (firstFreeParamIndex C hc) N (cmp z) := by
  unfold truncatedFlowRetraction truncFlow
  rw [map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [completionMap_smul_scalar, map_mul, map_pow, map_neg, completionMap_derivation_iterate C cmp _ Vh hext]
  have : cmp (C.freeParam ⟨0, hc⟩) = MvPowerSeries.X (firstFreeParamIndex C hc) := hcmp (firstFreeParamIndex C hc)
  rw [this]

theorem truncatedFlowRetraction_sub_mem (hc : 0 < C.c) (V : logDerivations k C.R C.boundary) (N : ℕ) (f : C.R) :
    truncatedFlowRetraction C hc V N f - f ∈ Ideal.span {C.freeParam ⟨0, hc⟩} := by
  unfold truncatedFlowRetraction
  rw [Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Function.iterate_zero, id_eq, Nat.factorial_zero, Nat.cast_one, inv_one,
    one_smul, add_sub_cancel_right]
  refine Ideal.sum_mem _ (fun i _ => ?_)
  rw [Algebra.smul_def]
  apply Ideal.mul_mem_left
  rw [pow_succ]
  apply Ideal.mul_mem_right
  apply Ideal.mul_mem_left
  exact (Ideal.neg_mem_iff _).2 (Ideal.mem_span_singleton_self _)

theorem truncatedFlowRetraction_firstParameter_mem (hc : 0 < C.c) (V : logDerivations k C.R C.boundary)
    (hV : (V : Derivation k C.R C.R) (C.freeParam ⟨0, hc⟩) = 1) (N : ℕ) :
    truncatedFlowRetraction C hc V N (C.freeParam ⟨0, hc⟩) ∈ Ideal.span {C.freeParam ⟨0, hc⟩} ^ (N + 1) := by
  rcases N with _ | N
  · simp [truncatedFlowRetraction]
  · have h2 : ∀ i, (⇑(V : Derivation k C.R C.R))^[i + 2] (C.freeParam ⟨0, hc⟩) = 0 := by
      intro i
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hV, Derivation.map_one_eq_zero,
        Function.iterate_fixed (map_zero _)]
    have : truncatedFlowRetraction C hc V (N + 1) (C.freeParam ⟨0, hc⟩) = 0 := by
      unfold truncatedFlowRetraction
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have h3 : ∀ i ∈ Finset.range N, ((Nat.factorial (i + 1 + 1) : k))⁻¹ •
          ((-C.freeParam ⟨0, hc⟩) ^ (i + 1 + 1) * (⇑(V : Derivation k C.R C.R))^[i + 1 + 1] (C.freeParam ⟨0, hc⟩)) = 0 := by
        intro i _
        rw [h2 i, mul_zero, smul_zero]
      rw [Finset.sum_eq_zero h3]
      simp [hV]
    rw [this]; exact Ideal.zero_mem _

end Chart

end

end Foliation.CodimOne.Local

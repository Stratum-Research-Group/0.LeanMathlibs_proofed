import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.ResidueLift
open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields

theorem exists_one_lt_cube_mul_lt_one {ϑ : ℝ≥0} (h0 : 0 < ϑ) (h1 : ϑ < 1) : ∃ c : ℝ≥0, 1 < c ∧ c ^ 3 * ϑ < 1 := by
  have hi : 1 < ϑ⁻¹ := by rw [one_lt_inv₀ h0]; exact h1
  set y : ℝ≥0 := (1 + ϑ⁻¹) / 2
  have hy1 : 1 < y := by
    rw [← NNReal.coe_lt_coe]; simp only [y, NNReal.coe_div, NNReal.coe_add, NNReal.coe_one,
      NNReal.coe_ofNat]
    have := NNReal.coe_lt_coe.2 hi; simp only [NNReal.coe_one] at this; linarith
  have hy2 : y < ϑ⁻¹ := by
    rw [← NNReal.coe_lt_coe]; simp only [y, NNReal.coe_div, NNReal.coe_add, NNReal.coe_one,
      NNReal.coe_ofNat]
    have := NNReal.coe_lt_coe.2 hi; simp only [NNReal.coe_one] at this; linarith
  refine ⟨y ^ (((3 : ℕ) : ℝ)⁻¹), NNReal.one_lt_rpow hy1 (by positivity), ?_⟩
  rw [NNReal.rpow_inv_natCast_pow y (by norm_num)]
  calc y * ϑ < ϑ⁻¹ * ϑ := mul_lt_mul_of_pos_right hy2 h0
    _ = 1 := inv_mul_cancel₀ h0.ne'

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ c0 : ℝ≥0} {A : Subalgebra k K} {W : K}
  {F : Type*} [NormedField F] [CompleteSpace F] [IsUltrametricDist F]

structure IsResidueLift (h : DivisionHypotheses v θ ρ A W) (σ0 : K →+* F) (ρ' : ℝ≥0) (jH : A ⧸ residueZeroIdeal h →+* F) : Prop where
  iso : ∀ y, ‖jH y‖₊ = residueValuation h y
  close : ∀ s : A, IsIndexZero v θ ρ s → ‖jH (Ideal.Quotient.mk (residueZeroIdeal h) s) - σ0 s‖₊ < v s
  seq : ∀ y, ∀ δ : ℝ≥0, 0 < δ → ∃ a : A, Ideal.Quotient.mk (residueZeroIdeal h) a = y ∧
    ‖jH y - σ0 a‖₊ ≤ δ ∧ Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ' a ≤ residueValuation h y
  rle : ρ' ≤ ρ
  rpos : 0 < ρ'
  Wlt : v W < Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ' W

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ c0 : ℝ≥0} {A : Subalgebra k K} {W : K}
  {F : Type*} [NormedField F] [CompleteSpace F] [IsUltrametricDist F]

theorem basisMonomial_single {H : Type*} [Field H] {p : ℕ} [Fact p.Prime] {n : ℕ} (u : Fin n → H) (i : Fin n) :
    basisMonomial u (Pi.single i ⟨1, (Fact.out : p.Prime).one_lt⟩ : Fin n → Fin p) = u i := by
  rw [basisMonomial, Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp)
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, pow_one]

theorem monomialProd_single {B : Type*} [CommRing B] {p : ℕ} [Fact p.Prime] {n : ℕ} (ut : Fin n → B) (i : Fin n) :
    monomialProd p ut (Pi.single i ⟨1, (Fact.out : p.Prime).one_lt⟩ : Fin n → Fin p) = ut i := by
  rw [monomialProd, Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp)
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, pow_one]

set_option maxHeartbeats 400000 in
theorem exists_ringHom_isResidueLift [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] (hO : ExistsAlmostOrthogonalPBasis k p)
    (hS : IsConvergentStableFamily v θ ρ A c0) (hD : HasBoundedDualDerivations v θ ρ A) (hDv : IsWeierstrassDivisor v θ ρ A W) [CharP F p]
    (hv : ∀ a : k, a ≠ 0 → v (algebraMap k K a) = 1)
    (σ0 : K →+* F) (hσ0 : ∀ x, ‖σ0 x‖₊ = v x) :
    ∃ (h : DivisionHypotheses v θ ρ A W) (ρ' : ℝ≥0) (jH : A ⧸ residueZeroIdeal h →+* F), IsResidueLift h σ0 ρ' jH ∧
      (∀ a : k, jH (algebraMap k (A ⧸ residueZeroIdeal h) a) = σ0 (algebraMap k K a)) ∧
      letI := fieldQuotient h; ∃ (n : ℕ) (u : Fin n → A ⧸ residueZeroIdeal h), IsSeparatingTranscendenceBasis k u ∧
        ∀ i, ∃ a : A, Ideal.Quotient.mk (residueZeroIdeal h) a = u i ∧ jH (u i) = σ0 a := by
  have h := divisionHypotheses_of_isWeierstrassDivisor hS hDv
  obtain ⟨ρ', ϑ0, hρ'0, hρ'le, hϑ0, hWlt', hWx⟩ := exists_radius_le_gaussNorm_mul_le h hS hDv
  set ϑ : ℝ≥0 := max ϑ0 (1 / 2) with hϑdef
  have hϑ1 : ϑ < 1 := max_lt hϑ0 (by norm_num)
  have hϑpos : 0 < ϑ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  obtain ⟨c, hc1, hc3⟩ := exists_one_lt_cube_mul_lt_one hϑpos hϑ1
  letI := fieldQuotient h
  obtain ⟨n, u, hu, hsep⟩ := hO (A ⧸ residueZeroIdeal h) (residueValuation h) (essFiniteType_quotient_residueZeroIdeal h hD) (hasBoundedDerivations_quotient h hD) c hc1
  let e : A ⧸ residueZeroIdeal h → (Fin n → Fin p) → A ⧸ residueZeroIdeal h := fun y => (hu.2 y).choose
  have he : ∀ y, y = ∑ I, basisMonomial u I * e y I ^ p := fun y => (hu.2 y).choose_spec.1
  have hbd : ∀ y I, residueValuation h (basisMonomial u I * e y I ^ p) ≤ c * residueValuation h y := fun y => (hu.2 y).choose_spec.2
  haveI : CharP A p := charP_of_injective_algebraMap (algebraMap k A).injective p
  haveI : CharP (A ⧸ residueZeroIdeal h) p := charP_of_injective_algebraMap (algebraMap k (A ⧸ residueZeroIdeal h)).injective p
  let σ : A →+* F := σ0.comp (algebraMap A K)
  have hσa : ∀ a : A, σ a = σ0 (a : K) := fun a => rfl
  have hker : ∀ g : A, Ideal.Quotient.mk (residueZeroIdeal h) g = 0 → Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ' g ≤ ϑ * Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ g :=
    fun g hg => (gaussNorm_le_mul_of_residueSeminorm_eq_zero h hρ'le hϑ0 hWx g.2 ((mk_eq_zero_iff_residueSeminorm_eq_zero h g).1 hg)).trans
      (mul_le_mul' (le_max_left _ _) le_rfl)
  have hc1' : 1 ≤ c := hc1.le
  have hcc : c ≤ c ^ 3 := le_self_pow₀ hc1' (by norm_num)
  have hϑc : ϑ * c < 1 := lt_of_le_of_lt (by rw [mul_comm]; exact mul_le_mul' hcc le_rfl) hc3
  have hp1 : p - 1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
  have hpow : (ϑ * c) ^ (p - 1) ≤ ϑ * c := pow_le_of_le_one zero_le hϑc.le hp1
  have hr2 : c ^ 2 * (ϑ * c) ^ (p - 1) < 1 :=
    lt_of_le_of_lt (mul_le_mul' le_rfl hpow) (by rw [show c ^ 2 * (ϑ * c) = c ^ 3 * ϑ by ring]; exact hc3)
  have hr : c * (ϑ * c) ^ (p - 1) ≤ 1 :=
    (mul_le_mul' (le_self_pow₀ hc1' (by norm_num) : c ≤ c ^ 2) le_rfl).trans hr2.le
  have T : TeichmullerData (residueLift h) p u e (Ideal.Quotient.mk (residueZeroIdeal h)) (fun a : A => Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ' a)
      (fun a : A => Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ a) (residueValuation h) ϑ c :=
    { hπ := fun y => (mk_residueLift_and_isIndexZero h y).1, he := he, hbd := hbd, hν := isUltrametricSubmulSeminorm_gaussNorm h hρ'le,
      hN := isUltrametricSubmulSeminorm_gaussNorm h le_rfl, hνℓ := fun y => (gaussNorm_residueLift h hρ'le y).le,
      hNℓ := fun y => (gaussNorm_residueLift h le_rfl y).le, hker := hker, hc := hc1', hr := hr }
  have J : TeichmullerLimitData (residueLift h) p u e (Ideal.Quotient.mk (residueZeroIdeal h)) (fun a : A => Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ' a)
      (fun a : A => Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ a) (residueValuation h) ϑ c σ :=
    { T := T
      hσ := fun a => by rw [hσa, hσ0]; exact valuation_le_gaussNorm h.const ((h.conv _ a.2).mono hρ'le)
      hσℓ := fun y => by rw [hσa, hσ0]; exact apply_residueLift_eq_residueValuation h y
      h0 := residueLift_zero h, h1 := residueLift_one h, huniq := hu.1, hr2 := hr2, hϑc := hϑc }
  have closeLe : ∀ s : A, IsIndexZero v θ ρ s →
      ‖J.teichmullerLiftHom (Ideal.Quotient.mk (residueZeroIdeal h) s) - σ0 s‖₊ ≤ ϑ * c * v s := by
    intro s hs
    have hQ : residueValuation h (Ideal.Quotient.mk (residueZeroIdeal h) s) = v s := by rw [residueValuation_mk, residueSeminorm_of_isIndexZero h s.2 hs]
    have h1 := J.nnnorm_teichmullerLift_sub_le (Ideal.Quotient.mk (residueZeroIdeal h) s)
    rw [hQ] at h1
    obtain ⟨d, hd⟩ : ∃ d : A, d = residueLift h (Ideal.Quotient.mk (residueZeroIdeal h) s) - s := ⟨_, rfl⟩
    have hd0 : Ideal.Quotient.mk (residueZeroIdeal h) d = 0 := by rw [hd, map_sub, (mk_residueLift_and_isIndexZero h _).1, sub_self]
    have h2 : ‖σ d‖₊ ≤ ϑ * v s := by
      refine (J.hσ d).trans ((hker d hd0).trans (mul_le_mul' le_rfl ?_))
      have h5 := T.hN.sub_le_max (residueLift h (Ideal.Quotient.mk (residueZeroIdeal h) s)) s
      rw [← hd] at h5
      exact h5.trans (max_le ((T.hNℓ _).trans hQ.le) (gaussNorm_of_isIndexZero h.const le_rfl hs).le)
    have hσd : σ d = σ (residueLift h (Ideal.Quotient.mk (residueZeroIdeal h) s)) - σ0 s := by
      rw [hd, map_sub, hσa s]
    have e1 : J.teichmullerLiftHom (Ideal.Quotient.mk (residueZeroIdeal h) s) - σ0 s =
        (teichmullerLift (residueLift h) p u e σ (Ideal.Quotient.mk (residueZeroIdeal h) s) - σ (residueLift h (Ideal.Quotient.mk (residueZeroIdeal h) s))) +
          σ d := by
      rw [hσd, TeichmullerLimitData.teichmullerLiftHom_apply]; ring
    rw [e1]
    refine (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le h1 (h2.trans ?_))
    rw [mul_assoc]; exact mul_le_mul' le_rfl (le_mul_of_one_le_left zero_le hc1')
  refine ⟨h, ρ', J.teichmullerLiftHom, ⟨J.nnnorm_teichmullerLift, fun s hs => ?_, fun y δ hδ => ?_, hρ'le, hρ'0, hWlt'⟩, fun a => ?_,
    n, u, hsep, fun i => ⟨residueLift h (u i), (mk_residueLift_and_isIndexZero h _).1, ?_⟩⟩
  · refine lt_of_le_of_lt (closeLe s hs) ?_
    have hv : 0 < v s := IsIndexZero.valuation_pos hs
    calc ϑ * c * v s < 1 * v s := mul_lt_mul_of_pos_right hϑc hv
      _ = v s := one_mul _
  · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (J.tendsto_teichmullerApprox y) δ (by exact_mod_cast hδ)
    refine ⟨(teichmullerApprox (residueLift h) p u e N y : A), proj_teichmullerApprox _ T.hπ T.he N y, ?_, ?_⟩
    · have := hN N le_rfl
      rw [dist_comm, dist_eq_norm, ← coe_nnnorm] at this
      exact le_of_lt (by exact_mod_cast this)
    · have := T.teichmullerApprox_sub_apply_le N y
      have h3 : Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ' ((teichmullerApprox (residueLift h) p u e N y : A) : K) ≤
          max (Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ' ((teichmullerApprox (residueLift h) p u e N y - residueLift h y : A) : K)) (Desingularization.SemistableReduction.AlgClosedValuedFields.gaussNorm v θ ρ' (residueLift h y : K)) := by
        have := T.hν.add (teichmullerApprox (residueLift h) p u e N y - residueLift h y) (residueLift h y)
        rwa [sub_add_cancel] at this
      refine h3.trans (max_le (this.trans ?_) (gaussNorm_residueLift h hρ'le y).le)
      exact mul_le_of_le_one_left zero_le hϑc.le
  · by_cases ha : a = 0
    · simp [ha]
    have hb : ∀ m : ℕ, ‖J.teichmullerLiftHom (algebraMap k (A ⧸ residueZeroIdeal h) a) - σ0 (algebraMap k K a)‖₊ ≤
        (ϑ * c) ^ (p ^ m) := by
      intro m
      have hpm : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
      obtain ⟨d, hd⟩ := Desingularization.PerfectBaseField.exists_pow_prime_pow_eq k p m a
      have hd0 : d ≠ 0 := by rintro rfl; rw [zero_pow hpm.ne'] at hd; exact ha hd.symm
      have hcoe : ((algebraMap k A d : A) : K) = algebraMap k K d := rfl
      have hs : IsIndexZero v θ ρ ((algebraMap k A d : A) : K) := by rw [hcoe]; exact isIndexZero_algebraMap (hv d hd0)
      have h1 := closeLe (algebraMap k A d) hs
      rw [Ideal.Quotient.mk_algebraMap, hcoe, hv d hd0, mul_one] at h1
      calc ‖J.teichmullerLiftHom (algebraMap k (A ⧸ residueZeroIdeal h) a) - σ0 (algebraMap k K a)‖₊
          = ‖(J.teichmullerLiftHom (algebraMap k (A ⧸ residueZeroIdeal h) d) - σ0 (algebraMap k K d)) ^ (p ^ m)‖₊ := by
            rw [sub_pow_char_pow, ← map_pow, ← map_pow, ← map_pow, ← map_pow, hd]
        _ = ‖J.teichmullerLiftHom (algebraMap k (A ⧸ residueZeroIdeal h) d) - σ0 (algebraMap k K d)‖₊ ^ (p ^ m) := nnnorm_pow _ _
        _ ≤ (ϑ * c) ^ (p ^ m) := pow_le_pow_left₀ zero_le h1 _
    have ht : Tendsto (fun m : ℕ => (ϑ * c) ^ (p ^ m)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one zero_le hϑc).comp
        (tendsto_atTop_mono (fun m => (m.lt_pow_self (Fact.out : p.Prime).one_lt).le) tendsto_id)
    exact eq_of_sub_eq_zero (nnnorm_eq_zero.1 (le_antisymm (ge_of_tendsto' ht hb) zero_le))
  · have := J.teichmullerLift_basisMonomial (Pi.single i ⟨1, (Fact.out : p.Prime).one_lt⟩)
    rwa [basisMonomial_single, monomialProd_single] at this

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.CoefficientFields

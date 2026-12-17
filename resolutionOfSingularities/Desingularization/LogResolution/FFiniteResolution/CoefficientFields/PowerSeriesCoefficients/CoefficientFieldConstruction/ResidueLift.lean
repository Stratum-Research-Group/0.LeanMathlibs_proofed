import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.CoefficientFieldConstruction.PrimeFieldSubalgebra
open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoefficientFields
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

variable {p : ℕ} [Fact p.Prime]

theorem weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero {K : Type u} [Field K] [CharP K p] {v : Valuation K ℝ≥0} {θ : K →+* PowerSeries K} {ρ c0 : ℝ≥0}
    {A : Subring K} {W : K} (hS : IsAlmostIterativeAtRadius v θ ρ A c0) (hDv : DividesUpToIndexZero v θ ρ A W) :
    WeierstrassDivisionData v (primeFieldAlgHom p θ) ρ (subalgebraOfSubring p A) W :=
  weierstrassDivisionData_of_isDivisionData (taylorCoeffBound_primeFieldAlgHom_subalgebraOfSubring p v θ ρ hS) (isDivisionData_of_dividesUpToIndexZero p v θ ρ hDv)

def HasBoundedPBasisDecomposition {H : Type u} [Field H] (vH : Valuation H ℝ≥0) : Prop :=
  ∀ c : ℝ≥0, 1 < c → ∃ (n : ℕ) (u : Fin n → H), ThickLocalUniformization.IsPBasis p u ∧
    ∀ g : H, ∃ a : (Fin n → Fin p) → H, g = ∑ I, (∏ i, u i ^ (I i : ℕ)) * a I ^ p ∧
      ∀ I, vH ((∏ i, u i ^ (I i : ℕ)) * a I ^ p) ≤ c * vH g

set_option maxHeartbeats 400000 in
theorem exists_isResidueLift {K : Type u} [Field K] [CharP K p] {v : Valuation K ℝ≥0} {θ : K →+* PowerSeries K} {ρ c0 : ℝ≥0}
    {A : Subring K} {W : K} (hS : IsAlmostIterativeAtRadius v θ ρ A c0) (hDv : DividesUpToIndexZero v θ ρ A W)
    {F : Type*} [NormedField F] [CompleteSpace F] [IsUltrametricDist F] [CharP F p]
    (σ0 : K →+* F) (hσ0 : ∀ x, ‖σ0 x‖₊ = v x)
    (hO : letI := fieldQuotient (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv); HasBoundedPBasisDecomposition (p := p) (residueValuation (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv))) :
    ∃ (ρ' t : ℝ≥0) (jH : subalgebraOfSubring p A ⧸ residueZeroIdeal (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv) →+* F), t < 1 ∧ IsResidueLift (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv) σ0 ρ' jH ∧
      (∀ s : subalgebraOfSubring p A, IsConstantTermDominant v θ ρ s →
        ‖jH (Ideal.Quotient.mk (residueZeroIdeal (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv)) s) - σ0 s‖₊ ≤ t * v s) ∧
      letI := fieldQuotient (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv); ∃ (n : ℕ) (u : Fin n → subalgebraOfSubring p A ⧸ residueZeroIdeal (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv)), ThickLocalUniformization.IsPBasis p u ∧
        ∀ i, ∃ a : subalgebraOfSubring p A, Ideal.Quotient.mk (residueZeroIdeal (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv)) a = u i ∧ jH (u i) = σ0 a := by
  have h := weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv
  obtain ⟨ρ', ϑ0, hρ'0, hρ'le, hϑ0, hWlt', hWx⟩ := exists_radius_gaussNorm_mul_le_mul h (taylorCoeffBound_primeFieldAlgHom_subalgebraOfSubring p v θ ρ hS) (isDivisionData_of_dividesUpToIndexZero p v θ ρ hDv)
  set ϑ : ℝ≥0 := max ϑ0 (1 / 2) with hϑdef
  have hϑ1 : ϑ < 1 := max_lt hϑ0 (by norm_num)
  have hϑpos : 0 < ϑ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  obtain ⟨c, hc1, hc3⟩ := exists_one_lt_pow_three_mul_lt_one hϑpos hϑ1
  letI := fieldQuotient h
  obtain ⟨n, u, hPB, hdec⟩ := hO c hc1
  let e : subalgebraOfSubring p A ⧸ residueZeroIdeal h → (Fin n → Fin p) → subalgebraOfSubring p A ⧸ residueZeroIdeal h := fun y => (hdec y).choose
  have he : ∀ y, y = ∑ I, evalMonomial u I * e y I ^ p := fun y => (hdec y).choose_spec.1
  have hbd : ∀ y I, residueValuation h (evalMonomial u I * e y I ^ p) ≤ c * residueValuation h y := fun y => (hdec y).choose_spec.2
  have huniq : ∀ a : (Fin n → Fin p) → subalgebraOfSubring p A ⧸ residueZeroIdeal h, ∑ I, evalMonomial u I * a I ^ p = 0 → a = 0 := by
    intro a ha
    have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    refine (hPB 0).unique (y₁ := a) (y₂ := 0) ha.symm ?_
    simp [zero_pow hp0]
  haveI : CharP (subalgebraOfSubring p A) p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (Subtype.ext (by simp))
  haveI : CharP (subalgebraOfSubring p A ⧸ residueZeroIdeal h) p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
      rw [← map_natCast (Ideal.Quotient.mk (residueZeroIdeal h)) p, CharP.cast_eq_zero, map_zero])
  let σ : subalgebraOfSubring p A →+* F := σ0.comp (algebraMap (subalgebraOfSubring p A) K)
  have hσa : ∀ a : subalgebraOfSubring p A, σ a = σ0 (a : K) := fun a => rfl
  have hker : ∀ g : subalgebraOfSubring p A, Ideal.Quotient.mk (residueZeroIdeal h) g = 0 → gaussNorm v (primeFieldAlgHom p θ) ρ' g ≤ ϑ * gaussNorm v (primeFieldAlgHom p θ) ρ g :=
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
  have T : TeichmullerData (residueLift h) p u e (Ideal.Quotient.mk (residueZeroIdeal h)) (fun a : subalgebraOfSubring p A => gaussNorm v (primeFieldAlgHom p θ) ρ' a)
      (fun a : subalgebraOfSubring p A => gaussNorm v (primeFieldAlgHom p θ) ρ a) (residueValuation h) ϑ c :=
    { hπ := fun y => (mk_residueLift_and_isIndexZero h y).1, he := he, hbd := hbd, hν := isUltrametricSubmultiplicative_gaussNorm h hρ'le,
      hN := isUltrametricSubmultiplicative_gaussNorm h le_rfl, hνℓ := fun y => (gaussNorm_residueLift h hρ'le y).le,
      hNℓ := fun y => (gaussNorm_residueLift h le_rfl y).le, hker := hker, hc := hc1', hr := hr }
  have J : TeichmullerLimitData (residueLift h) p u e (Ideal.Quotient.mk (residueZeroIdeal h)) (fun a : subalgebraOfSubring p A => gaussNorm v (primeFieldAlgHom p θ) ρ' a)
      (fun a : subalgebraOfSubring p A => gaussNorm v (primeFieldAlgHom p θ) ρ a) (residueValuation h) ϑ c σ :=
    { T := T
      hσ := fun a => by rw [hσa, hσ0]; exact valuation_le_gaussNorm h.const ((h.conv _ a.2).mono hρ'le)
      hσℓ := fun y => by rw [hσa, hσ0]; exact valuation_residueLift h y
      h0 := residueLift_zero h, h1 := residueLift_one h, huniq := huniq, hr2 := hr2, hϑc := hϑc }
  have closeLe : ∀ s : subalgebraOfSubring p A, IsConstantTermDominant v θ ρ s →
      ‖J.liftRingHom (Ideal.Quotient.mk (residueZeroIdeal h) s) - σ0 s‖₊ ≤ ϑ * c * v s := by
    intro s hs
    have hQ : residueValuation h (Ideal.Quotient.mk (residueZeroIdeal h) s) = v s := by rw [residueValuation_mk, residueSeminorm_eq_valuation_of_isIndexZero h s.2 hs]
    have h1 := J.nnnorm_teichmullerLift_sub_le (Ideal.Quotient.mk (residueZeroIdeal h) s)
    rw [hQ] at h1
    obtain ⟨d, hd⟩ : ∃ d : subalgebraOfSubring p A, d = residueLift h (Ideal.Quotient.mk (residueZeroIdeal h) s) - s := ⟨_, rfl⟩
    have hd0 : Ideal.Quotient.mk (residueZeroIdeal h) d = 0 := by rw [hd, map_sub, (mk_residueLift_and_isIndexZero h _).1, sub_self]
    have h2 : ‖σ d‖₊ ≤ ϑ * v s := by
      refine (J.hσ d).trans ((hker d hd0).trans (mul_le_mul' le_rfl ?_))
      have h5 := T.hN.apply_sub_le (residueLift h (Ideal.Quotient.mk (residueZeroIdeal h) s)) s
      rw [← hd] at h5
      exact h5.trans (max_le ((T.hNℓ _).trans hQ.le) (gaussNorm_eq_valuation_of_isIndexZero h.const le_rfl hs).le)
    have hσd : σ d = σ (residueLift h (Ideal.Quotient.mk (residueZeroIdeal h) s)) - σ0 s := by
      rw [hd, map_sub, hσa s]
    have e1 : J.liftRingHom (Ideal.Quotient.mk (residueZeroIdeal h) s) - σ0 s =
        (teichmullerLift (residueLift h) p u e σ (Ideal.Quotient.mk (residueZeroIdeal h) s) - σ (residueLift h (Ideal.Quotient.mk (residueZeroIdeal h) s))) +
          σ d := by
      rw [hσd, TeichmullerLimitData.liftRingHom_apply]; ring
    rw [e1]
    refine (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le h1 (h2.trans ?_))
    rw [mul_assoc]; exact mul_le_mul' le_rfl (le_mul_of_one_le_left zero_le hc1')
  refine ⟨ρ', ϑ * c, J.liftRingHom, hϑc, ⟨J.nnnorm_teichmullerLift, fun s hs => ?_, fun y δ hδ => ?_, hρ'le, hρ'0, hWlt'⟩, closeLe,
    n, u, hPB, fun i => ⟨residueLift h (u i), (mk_residueLift_and_isIndexZero h _).1, ?_⟩⟩
  · refine lt_of_le_of_lt (closeLe s hs) ?_
    have hv : 0 < v s := IndexZero.valuation_pos hs
    calc ϑ * c * v s < 1 * v s := mul_lt_mul_of_pos_right hϑc hv
      _ = v s := one_mul _
  · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (J.tendsto_teichmullerLift y) δ (by exact_mod_cast hδ)
    refine ⟨(teichmullerApprox (residueLift h) p u e N y : subalgebraOfSubring p A), map_teichmullerApprox _ T.hπ T.he N y, ?_, ?_⟩
    · have := hN N le_rfl
      rw [dist_comm, dist_eq_norm, ← coe_nnnorm] at this
      exact le_of_lt (by exact_mod_cast this)
    · have := T.teichmullerApprox_sub_le N y
      have h3 : gaussNorm v (primeFieldAlgHom p θ) ρ' ((teichmullerApprox (residueLift h) p u e N y : subalgebraOfSubring p A) : K) ≤
          max (gaussNorm v (primeFieldAlgHom p θ) ρ' ((teichmullerApprox (residueLift h) p u e N y - residueLift h y : subalgebraOfSubring p A) : K))
            (gaussNorm v (primeFieldAlgHom p θ) ρ' (residueLift h y : K)) := by
        have := T.hν.add (teichmullerApprox (residueLift h) p u e N y - residueLift h y) (residueLift h y)
        rwa [sub_add_cancel] at this
      refine h3.trans (max_le (this.trans ?_) (gaussNorm_residueLift h hρ'le y).le)
      exact mul_le_of_le_one_left zero_le hϑc.le
  · have := J.teichmullerLift_evalMonomial (Pi.single i ⟨1, (Fact.out : p.Prime).one_lt⟩)
    rwa [evalMonomial_single, ringMonomial_single] at this

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoefficientFields

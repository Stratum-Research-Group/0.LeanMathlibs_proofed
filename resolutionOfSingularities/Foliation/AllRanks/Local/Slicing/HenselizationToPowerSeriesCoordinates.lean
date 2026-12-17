import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
import Foliation.CodimOne.Local.DerivationExponentialFlowOnCompletion
import Foliation.CodimOne.PowerSeries.FormalInverseFunction
import Foliation.Curves.Local.Derivations.MvPowerSeriesHenselian

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries CodimOne.Local

variable {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A] [IsLocalRing A] {V : Type} [Fintype V]
  {K : Type u} [Field K] {W : Type} [Fintype W] (ι : A →+* MvPowerSeries W K)

noncomputable def coeffResidueHom : κ →+* K := (constantCoeff (σ := W) (R := K)).comp (ι.comp (algebraMap κ A))

theorem map_algebraMap_sub_C_coeffResidueHom_mem (c : κ) : ι (algebraMap κ A c) - MvPowerSeries.C (coeffResidueHom ι c) ∈ varsIdeal W K := by
  apply Curves.Local.Derivations.mvPowerSeries_mem_span_X_of_constantCoeff_eq_zero
  simp [coeffResidueHom]

theorem prod_map_pow_mem_pow_degree {y : V → A} (hyι : ∀ v, ι (y v) ∈ varsIdeal W K) (d : V →₀ ℕ) :
    ∏ i, ι (y i) ^ d i ∈ varsIdeal W K ^ d.degree := by
  have h1 : ∏ i, ι (y i) ^ d i ∈ ∏ i, varsIdeal W K ^ d i :=
    Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (hyι i) _
  rw [Finset.prod_pow_eq_pow_sum] at h1
  rwa [Finsupp.degree_eq_sum]

theorem map_aeval_sub_lowestDegreePart_mem_pow {y : V → A} (hyι : ∀ v, ι (y v) ∈ varsIdeal W K) (j : ℕ) (q : MvPolynomial V κ)
    (hq : ∀ d, q.coeff d ≠ 0 → j ≤ d.degree) :
    ι (MvPolynomial.aeval y q) -
      MvPolynomial.eval₂ ((MvPowerSeries.C (σ := W)).comp (coeffResidueHom ι)) (fun v => ι (y v))
        (MvPolynomial.homogeneousComponent j q) ∈ varsIdeal W K ^ (j + 1) := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq']
  have hsub : (MvPolynomial.homogeneousComponent j q).support ⊆ q.support := by
    intro d hd
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hd
    split_ifs at hd
    · exact MvPolynomial.mem_support_iff.2 hd
    · exact absurd rfl hd
  rw [Finset.sum_subset hsub (fun d _ hd => by rw [MvPolynomial.notMem_support_iff.1 hd]; simp),
    ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun d _ => ?_
  rw [MvPolynomial.coeff_homogeneousComponent]
  simp only [Function.comp_apply, RingHom.coe_comp]
  by_cases hd0 : q.coeff d = 0
  · simp [hd0]
  have hjd := hq d hd0
  split_ifs with hdeg
  · rw [← sub_mul, pow_succ']
    have := prod_map_pow_mem_pow_degree ι hyι d
    rw [hdeg] at this
    exact Ideal.mul_mem_mul (map_algebraMap_sub_C_coeffResidueHom_mem ι _) this
  · rw [map_zero, map_zero, MulZeroClass.zero_mul, sub_zero]
    refine Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right ?_ (prod_map_pow_mem_pow_degree ι hyι d))
    omega

theorem coeff_mapDomain_eval_X_comp_equiv (r : κ →+* K) (e : V ≃ W) (p : MvPolynomial V κ) (d : V →₀ ℕ) :
    coeff (d.mapDomain e) (MvPolynomial.eval₂ ((MvPowerSeries.C (σ := W)).comp r) (fun v => (X (e v) : MvPowerSeries W K)) p)
      = r (p.coeff d) := by
  classical
  have h : MvPolynomial.eval₂ ((MvPowerSeries.C (σ := W)).comp r) (fun v => (X (e v) : MvPowerSeries W K)) p =
      ((MvPolynomial.rename e (MvPolynomial.map r p) : MvPolynomial W K) : MvPowerSeries W K) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [MvPolynomial.eval₂_add, hp, hq, map_add, map_add, MvPolynomial.coe_add]
    | mul_X p i hp =>
      rw [MvPolynomial.eval₂_mul, hp, MvPolynomial.eval₂_X, map_mul, map_mul, MvPolynomial.coe_mul,
        MvPolynomial.map_X, MvPolynomial.rename_X, MvPolynomial.coe_X]
  rw [h, MvPolynomial.coeff_coe, MvPolynomial.coeff_rename_mapDomain _ e.injective, MvPolynomial.coeff_map]

theorem degree_mapDomain_equiv (e : V ≃ W) (d : V →₀ ℕ) : (d.mapDomain e).degree = d.degree := by
  classical
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
  simp only [Finsupp.mapDomain_equiv_apply]
  exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

variable {y : V → A}

theorem mem_maximalIdeal_pow_of_map_mem_pow (φ0 : A →ₐ[κ] κ) (hy : ∀ v, y v ∈ maximalIdeal A)
    (hspan : Ideal.span (Set.range y) = maximalIdeal A) (e : V ≃ W)
    (hco : Ideal.span (Set.range fun v => ι (y v)) = varsIdeal W K) (z : A) (n : ℕ) (hz : ι z ∈ varsIdeal W K ^ n) :
    z ∈ maximalIdeal A ^ n := by
  classical
  have hyι : ∀ v, ι (y v) ∈ varsIdeal W K := fun v => hco ▸ Ideal.subset_span ⟨v, rfl⟩
  have hpow : ∀ (a : A) (n : ℕ), a ∈ maximalIdeal A ^ n → ι a ∈ varsIdeal W K ^ n := by
    have h1 : maximalIdeal A ≤ Ideal.comap ι (varsIdeal W K) := by
      rw [← hspan, Ideal.span_le]; rintro _ ⟨v, rfl⟩; exact hyι v
    intro a n ha
    exact (le_trans (Ideal.pow_right_mono h1 n) (Ideal.le_comap_pow _ n)) ha
  let z' : W → MvPowerSeries W K := fun w => ι (y (e.symm w))
  have hz' : CodimOne.PowerSeries.IsFormalCoordinateSystem z' := by
    unfold CodimOne.PowerSeries.IsFormalCoordinateSystem
    rw [Curves.Local.Derivations.mvPowerSeries_maximalIdeal_eq_span_X]
    have : Set.range z' = Set.range fun v => ι (y v) := by
      ext x; constructor
      · rintro ⟨w, rfl⟩; exact ⟨e.symm w, rfl⟩
      · rintro ⟨v, rfl⟩; exact ⟨e v, by simp [z']⟩
    rw [this, hco]; rfl
  obtain ⟨S, -, hS⟩ := CodimOne.PowerSeries.coordSubstIsAutomorphism K W z' hz'
  have hSy : ∀ v, S.symm (ι (y v)) = X (e v) := by
    intro v; rw [AlgEquiv.symm_apply_eq, hS]; simp [z']
  have hSm1 : varsIdeal W K ≤ Ideal.comap S.symm.toRingHom (varsIdeal W K) := by
    intro f hf
    show S.symm f ∈ varsIdeal W K
    have hmax : varsIdeal W K = maximalIdeal (MvPowerSeries W K) := Curves.Local.Derivations.mvPowerSeries_maximalIdeal_eq_span_X.symm
    rw [hmax] at hf ⊢
    rw [mem_maximalIdeal, mem_nonunits_iff] at hf ⊢
    intro hu; apply hf
    have := hu.map S
    simpa using this
  have hSm : ∀ (f : MvPowerSeries W K) (n : ℕ), f ∈ varsIdeal W K ^ n → S.symm f ∈ varsIdeal W K ^ n := fun f n hf =>
    (le_trans (Ideal.pow_right_mono hSm1 n) (Ideal.le_comap_pow _ n)) hf
  obtain ⟨q, hq⟩ := exists_polynomial_approximation_mod_maximalIdeal_pow φ0 hy hspan n z
  have hιq : ι (MvPolynomial.aeval y q) ∈ varsIdeal W K ^ n := by
    have e1 : ι (MvPolynomial.aeval y q) = ι z - ι (z - MvPolynomial.aeval y q) := by rw [map_sub]; ring
    rw [e1]; exact sub_mem hz (hpow _ n hq)
  have hrr : Function.Injective (coeffResidueHom (κ := κ) (A := A) ι) := RingHom.injective _
  have hcomp : ∀ j, j < n → MvPolynomial.homogeneousComponent j q = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      have hqj : ∀ d, q.coeff d ≠ 0 → j ≤ d.degree := by
        intro d hd
        by_contra hlt
        push Not at hlt
        have h0 := ih d.degree hlt (by omega)
        have hc := congrArg (MvPolynomial.coeff d) h0
        rw [MvPolynomial.coeff_homogeneousComponent, if_pos rfl, MvPolynomial.coeff_zero_apply] at hc
        exact hd hc
      have h1 := map_aeval_sub_lowestDegreePart_mem_pow ι hyι j q hqj
      have h2 : MvPolynomial.eval₂ ((MvPowerSeries.C (σ := W)).comp (coeffResidueHom ι)) (fun v => ι (y v))
          (MvPolynomial.homogeneousComponent j q) ∈ varsIdeal W K ^ (j + 1) := by
        have e2 : MvPolynomial.eval₂ ((MvPowerSeries.C (σ := W)).comp (coeffResidueHom ι)) (fun v => ι (y v))
            (MvPolynomial.homogeneousComponent j q) = ι (MvPolynomial.aeval y q) - (ι (MvPolynomial.aeval y q) -
            MvPolynomial.eval₂ ((MvPowerSeries.C (σ := W)).comp (coeffResidueHom ι)) (fun v => ι (y v))
              (MvPolynomial.homogeneousComponent j q)) := by ring
        rw [e2]; exact sub_mem (varsIdeal_pow_antitone (by omega) hιq) h1
      have h3 := hSm _ _ h2
      have e3 : S.symm (MvPolynomial.eval₂ ((MvPowerSeries.C (σ := W)).comp (coeffResidueHom ι)) (fun v => ι (y v))
          (MvPolynomial.homogeneousComponent j q)) = MvPolynomial.eval₂ ((MvPowerSeries.C (σ := W)).comp (coeffResidueHom ι))
            (fun v => (X (e v) : MvPowerSeries W K)) (MvPolynomial.homogeneousComponent j q) := by
        have := MvPolynomial.eval₂_comp_left S.symm.toRingHom ((MvPowerSeries.C (σ := W)).comp (coeffResidueHom ι))
          (fun v => ι (y v)) (MvPolynomial.homogeneousComponent j q)
        rw [show (S.symm.toRingHom : MvPowerSeries W K →+* MvPowerSeries W K) _ = S.symm _ from rfl] at this
        rw [this]
        congr 1
        · ext c : 1
          show S.symm (MvPowerSeries.C (coeffResidueHom ι c)) = MvPowerSeries.C (coeffResidueHom ι c)
          exact S.symm.commutes (coeffResidueHom ι c)
        · funext v; exact hSy v
      rw [e3] at h3
      ext d
      rw [MvPolynomial.coeff_zero_apply]
      by_cases hdeg : d.degree = j
      · apply hrr
        rw [map_zero, ← coeff_mapDomain_eval_X_comp_equiv (coeffResidueHom ι) e]
        exact (mem_varsIdeal_pow_iff (j + 1) _).1 h3 _ (by rw [degree_mapDomain_equiv]; omega)
      · rw [MvPolynomial.coeff_homogeneousComponent, if_neg hdeg]
  have hqm : MvPolynomial.aeval y q ∈ maximalIdeal A ^ n := by
    apply aeval_mem_maximalIdeal_pow_of_low_coeff_eq_zero hy n q
    intro d hd
    have := congrArg (MvPolynomial.coeff d) (hcomp d.degree hd)
    rwa [MvPolynomial.coeff_homogeneousComponent, if_pos rfl, MvPolynomial.coeff_zero_apply] at this
  have e4 : z = (z - MvPolynomial.aeval y q) + MvPolynomial.aeval y q := by ring
  rw [e4]; exact add_mem hq hqm

end Foliation.AllRanks.Local.Slicing

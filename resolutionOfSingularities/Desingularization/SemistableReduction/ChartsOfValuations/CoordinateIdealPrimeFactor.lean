import Desingularization.SemistableReduction.ChartsOfValuations.CoordinateIdeal
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts.CoordinateIdeal
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {σ : Type} [Finite σ] {t : σ → Ω} {θ : Ω} {ι : Type} [Fintype ι] (e : ι → σ)

theorem evalCenter_eq_zero_of_evalCoords_eq_zero {G : (MvPolynomial σ k)[X]} (hG0 : evalCoords k t θ G = 0) : evalCenter k w t θ G = 0 :=
  Subtype.ext hG0

theorem exists_prime_factor_evalCenter_mem_maximalIdeal (hR1 : ∀ f ∈ centerLocalization k w t θ, w f ≤ 1) (he : ∀ i, w (t (e i)) < 1)
    {G : (MvPolynomial σ k)[X]} (hGm : G.Monic) (hG0 : evalCoords k t θ G = 0)
    (hG1 : w (evalCoords k t θ (derivative G)) = 1) :
    ∃ G1 G2, Prime G1 ∧ mapEvalZeroOnRange k e G = G1 * G2 ∧ evalCenter k w t θ G1 ∈ maximalIdeal hR1 ∧
      evalCenter k w t θ G2 ∉ maximalIdeal hR1 := by
  have hle := coordinateIdeal_le_maximalIdeal k w t θ e hR1 he
  have hsub : ∀ H, evalCenter k w t θ H ∈ maximalIdeal hR1 → evalCenter k w t θ (mapEvalZeroOnRange k e H) ∈ maximalIdeal hR1 := fun H hH => by
    have := hle (evalCenter_mapEvalZeroOnRange_sub_mem_coordinateIdeal k w t θ e H)
    simpa using (maximalIdeal hR1).add_mem this hH
  have hsub' : ∀ H, evalCenter k w t θ (mapEvalZeroOnRange k e H) ∈ maximalIdeal hR1 → evalCenter k w t θ H ∈ maximalIdeal hR1 := fun H hH => by
    have := hle (evalCenter_mapEvalZeroOnRange_sub_mem_coordinateIdeal k w t θ e H)
    simpa using (maximalIdeal hR1).sub_mem hH this
  have hM := maximalIdeal_isPrime hR1
  let n := (maximalIdeal hR1).comap (evalCenter k w t θ)
  have hn : n.IsPrime := Ideal.IsPrime.comap _
  have hπG : mapEvalZeroOnRange k e G ∈ n := hsub G (by rw [evalCenter_eq_zero_of_evalCoords_eq_zero hG0]; exact zero_mem _)
  have hne : mapEvalZeroOnRange k e G ≠ 0 := (hGm.map (evalZeroOnRange k e)).ne_zero
  have hprod : (UniqueFactorizationMonoid.factors (mapEvalZeroOnRange k e G)).prod ∈ n := by
    obtain ⟨u, hu⟩ := (UniqueFactorizationMonoid.factors_prod hne)
    rw [← mul_one (UniqueFactorizationMonoid.factors (mapEvalZeroOnRange k e G)).prod, ← u.mul_inv, ← mul_assoc, hu]
    exact n.mul_mem_right _ hπG
  obtain ⟨p, hp, hpn⟩ := (hn.multiset_prod_mem_iff_exists_mem _).1 hprod
  have hpd : p ∣ mapEvalZeroOnRange k e G :=
    (Multiset.dvd_prod hp).trans (UniqueFactorizationMonoid.factors_prod hne).dvd
  obtain ⟨G2, hG2⟩ := hpd
  refine ⟨p, G2, UniqueFactorizationMonoid.prime_of_factor p hp, hG2, hpn, fun h2 => ?_⟩
  have hd : derivative (mapEvalZeroOnRange k e G) ∈ n := by
    rw [hG2, derivative_mul]
    exact n.add_mem (n.mul_mem_left _ h2) (n.mul_mem_right _ hpn)
  have hd' : mapEvalZeroOnRange k e (derivative G) ∈ n := by
    simpa [mapEvalZeroOnRange, derivative_map] using hd
  have := hsub' _ hd'
  change w (evalCoords k t θ (derivative G)) < 1 at this
  rw [hG1] at this
  exact lt_irrefl _ this

theorem coord_mem_centerLocalization (j : σ) : t j ∈ centerLocalization k w t θ :=
  mem_centerLocalization_of_mem k w t θ (by simpa using evalCoords_mem_adjoinThetaCoords k t θ (Polynomial.C (MvPolynomial.X j)))

theorem memIdealSpan_coords_prime_and_not_mem (hind : AlgebraicIndependent k t) {G : (MvPolynomial σ k)[X]} (hGm : G.Monic)
    (hGi : Irreducible G) (hG0 : evalCoords k t θ G = 0) (hG1 : w (evalCoords k t θ (derivative G)) = 1)
    (hR1 : ∀ f ∈ centerLocalization k w t θ, w f ≤ 1) (he : ∀ i, w (t (e i)) < 1) :
    (∀ f ∈ centerLocalization k w t θ, ∀ g ∈ centerLocalization k w t θ, MemIdealSpan (centerLocalization k w t θ) (fun i => t (e i)) (f * g) →
      MemIdealSpan (centerLocalization k w t θ) (fun i => t (e i)) f ∨ MemIdealSpan (centerLocalization k w t θ) (fun i => t (e i)) g) ∧
    ∀ j, j ∉ Set.range e → ¬ MemIdealSpan (centerLocalization k w t θ) (fun i => t (e i)) (t j) := by
  obtain ⟨G1, G2, hp, hfac, h1, h2⟩ := exists_prime_factor_evalCenter_mem_maximalIdeal e hR1 he hGm hG0 hG1
  have hle := coordinateIdeal_le_maximalIdeal k w t θ e hR1 he
  have hM := maximalIdeal_isPrime hR1
  have hI := memIdealSpan_iff_mem_coordinateIdeal k w t θ e (fun i => coord_mem_centerLocalization (e i))
  let Q := Ideal.comap (mapEvalZeroOnRange k e) (Ideal.span {G1})
  have hQ : Q.IsPrime := by
    have : (Ideal.span {G1}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
    exact Ideal.IsPrime.comap _
  have memQ : ∀ H, H ∈ Q ↔ G1 ∣ mapEvalZeroOnRange k e H := fun H => Ideal.mem_span_singleton
  have hunit2 : IsUnit (evalCenter k w t θ G2) := by
    refine isUnit_of_valuation_eq_one k w t θ _ (le_antisymm (hR1 _ (evalCenter k w t θ G2).2) (not_lt.1 h2))
  have hG1I : evalCenter k w t θ G1 ∈ coordinateIdeal k w t θ e := by
    have h := evalCenter_mapEvalZeroOnRange_sub_mem_coordinateIdeal k w t θ e G
    rw [evalCenter_eq_zero_of_evalCoords_eq_zero hG0, sub_zero, hfac, map_mul] at h
    exact (Ideal.mul_unit_mem_iff_mem _ hunit2).1 h
  have hQI : ∀ H, H ∈ Q → evalCenter k w t θ H ∈ coordinateIdeal k w t θ e := by
    intro H hH
    obtain ⟨N, hN⟩ := (memQ H).1 hH
    have h := evalCenter_mapEvalZeroOnRange_sub_mem_coordinateIdeal k w t θ e H
    have h' : evalCenter k w t θ (mapEvalZeroOnRange k e H) ∈ coordinateIdeal k w t θ e := by
      rw [hN, map_mul]; exact Ideal.mul_mem_right _ _ hG1I
    simpa using (coordinateIdeal k w t θ e).sub_mem h' h
  have hker : ∀ F, evalCoords k t θ F = 0 → F ∈ Q := by
    intro F hF
    obtain ⟨c, rfl⟩ := dvd_of_evalCoords_eq_zero hind hGm hGi hG0 hF
    rw [memQ, map_mul, hfac, mul_assoc]
    exact dvd_mul_right _ _
  have hTQ : ∀ i, Polynomial.C (MvPolynomial.X (e i)) ∈ Q := by
    intro i
    rw [memQ]
    have : mapEvalZeroOnRange k e (Polynomial.C (MvPolynomial.X (e i))) = 0 := by
      simp [mapEvalZeroOnRange, evalZeroOnRange]
    rw [this]; exact dvd_zero _
  have hnotQ : ∀ s, evalCenter k w t θ s ∉ maximalIdeal hR1 → s ∉ Q := fun s hs hQs => hs (hle (hQI s hQs))
  have hIQ : ∀ H, evalCenter k w t θ H ∈ coordinateIdeal k w t θ e → H ∈ Q := by
    let J0 : Ideal (centerLocalization k w t θ) :=
      { carrier := {f | ∃ a s, a ∈ Q ∧ evalCenter k w t θ s ∉ maximalIdeal hR1 ∧ f * evalCenter k w t θ s = evalCenter k w t θ a}
        zero_mem' := ⟨0, 1, zero_mem _, by rw [map_one]; exact (Ideal.ne_top_iff_one _).1 hM.ne_top, by simp⟩
        add_mem' := by
          rintro f g ⟨a, s, ha, hs, hf⟩ ⟨a', s', ha', hs', hg⟩
          refine ⟨a * s' + a' * s, s * s', Q.add_mem (Q.mul_mem_right _ ha) (Q.mul_mem_right _ ha'),
            ?_, ?_⟩
          · rw [map_mul]; intro h; rcases hM.mem_or_mem h with h | h <;> contradiction
          · simp only [map_add, map_mul, ← hf, ← hg]; ring
        smul_mem' := by
          rintro c f ⟨a, s, ha, hs, hf⟩
          obtain ⟨a', s', hw1, hc⟩ := exists_mul_evalCenter_eq_evalCenter k w t θ c
          have hs' : evalCenter k w t θ s' ∉ maximalIdeal hR1 := by
            change ¬ w (evalCoords k t θ s') < 1; rw [hw1]; exact lt_irrefl _
          refine ⟨a' * a, s' * s, Q.mul_mem_left _ ha, ?_, ?_⟩
          · rw [map_mul]; intro h; rcases hM.mem_or_mem h with h | h <;> contradiction
          · simp only [smul_eq_mul, map_mul, ← hf, ← hc]; ring }
    have hJ : coordinateIdeal k w t θ e ≤ J0 := by
      rw [coordinateIdeal, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨_, 1, hTQ i, by rw [map_one]; exact (Ideal.ne_top_iff_one _).1 hM.ne_top, by simp⟩
    intro H hH
    obtain ⟨a, s, ha, hs, heq⟩ := hJ hH
    have hk : H * s - a ∈ Q := hker _ (by
      have := congrArg Subtype.val heq
      simpa [sub_eq_zero] using this)
    have hHs : H * s ∈ Q := by simpa using Q.add_mem hk ha
    rcases hQ.mem_or_mem hHs with h | h
    · exact h
    · exact absurd h (hnotQ s hs)
  have hunit : ∀ s, w (evalCoords k t θ s) = 1 → IsUnit (evalCenter k w t θ s) :=
    fun s h => isUnit_of_valuation_eq_one k w t θ _ h
  refine ⟨fun f hf g hg hfg => ?_, fun j hj hjI => ?_⟩
  · obtain ⟨hfgR, hfgI⟩ := (hI _).1 hfg
    obtain ⟨a, s, hs1, hfs⟩ := exists_mul_evalCenter_eq_evalCenter k w t θ ⟨f, hf⟩
    obtain ⟨a', s', hs1', hgs⟩ := exists_mul_evalCenter_eq_evalCenter k w t θ ⟨g, hg⟩
    have haa : evalCenter k w t θ (a * a') ∈ coordinateIdeal k w t θ e := by
      rw [map_mul, ← hfs, ← hgs]
      have : (⟨f, hf⟩ : centerLocalization k w t θ) * evalCenter k w t θ s * ((⟨g, hg⟩ : centerLocalization k w t θ) * evalCenter k w t θ s') =
          (⟨f * g, mul_mem hf hg⟩ : centerLocalization k w t θ) * (evalCenter k w t θ s * evalCenter k w t θ s') := by
        apply Subtype.ext; simp only [MulMemClass.coe_mul]; ring
      rw [this]; exact Ideal.mul_mem_right _ _ hfgI
    rcases hQ.mem_or_mem (hIQ _ haa) with h | h
    · left
      refine (hI f).2 ⟨hf, ?_⟩
      have := hQI _ h
      rw [← hfs] at this
      exact (Ideal.mul_unit_mem_iff_mem _ (hunit s hs1)).1 this
    · right
      refine (hI g).2 ⟨hg, ?_⟩
      have := hQI _ h
      rw [← hgs] at this
      exact (Ideal.mul_unit_mem_iff_mem _ (hunit s' hs1')).1 this
  · obtain ⟨hjR, hjI⟩ := (hI _).1 hjI
    have h' : evalCenter k w t θ (Polynomial.C (MvPolynomial.X j)) ∈ coordinateIdeal k w t θ e := by
      have : evalCenter k w t θ (Polynomial.C (MvPolynomial.X j)) = ⟨t j, hjR⟩ := Subtype.ext (evalCoords_C_X k t θ j)
      rw [this]; exact hjI
    have hQj := (memQ _).1 (hIQ _ h')
    have hpi : mapEvalZeroOnRange k e (Polynomial.C (MvPolynomial.X j)) = Polynomial.C (MvPolynomial.X j) := by
      simp [mapEvalZeroOnRange, evalZeroOnRange, hj]
    rw [hpi] at hQj
    have hdeg : G1.natDegree = 0 := by
      have := natDegree_le_of_dvd hQj (C_ne_zero.2 (MvPolynomial.X_ne_zero j))
      simpa using this
    have hmon : (mapEvalZeroOnRange k e G).leadingCoeff = 1 := hGm.map (evalZeroOnRange k e)
    rw [hfac, eq_C_of_natDegree_eq_zero hdeg, leadingCoeff_mul, leadingCoeff_C] at hmon
    have hu : IsUnit (G1.coeff 0) := isUnit_iff_exists_inv.2 ⟨_, hmon⟩
    exact hp.not_isUnit (by rw [eq_C_of_natDegree_eq_zero hdeg]; exact hu.map Polynomial.C)

end Desingularization.SemistableReduction.Charts.CoordinateIdeal

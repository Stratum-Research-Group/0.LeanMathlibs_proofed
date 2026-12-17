import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SchwarzLemmaLinearPart

open NNReal MvPowerSeries

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem isDomain (V : PerfectCompleteValuation p O) : IsDomain O := by
  have hnt : Nontrivial O := ⟨⟨0, 1, fun h => by
    have := congrArg V.v h; simp at this⟩⟩
  exact @NoZeroDivisors.to_isDomain _ _ hnt ⟨fun {x y} hxy => by
    have := congrArg V.v hxy
    rw [map_mul, map_zero] at this
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (V.eq_zero _ h)
    · exact Or.inr (V.eq_zero _ h)⟩

theorem ne_zero_of_isDistinguished (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (h : IsDistinguished V ξ) : ξ ≠ 0 := by
  have := isDomain V
  obtain ⟨a, w, -, hw, rfl⟩ := h
  intro h0
  have h1 := congrArg (fun x : WittVector p O => x.coeff 0) h0
  simp only [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, WittVector.coeff_p_zero,
    zero_mul, add_zero, WittVector.teichmuller_coeff_zero, WittVector.zero_coeff] at h1
  subst h1
  rw [WittVector.teichmuller_zero, zero_add] at h0
  exact WittVector.p_nonzero p O ((IsUnit.mul_left_eq_zero hw).1 h0)

theorem map_distinguishedPowerSeries {n : ℕ} (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) :
    ψ (distinguishedPowerSeries π₀ h) = (p : WittVector p O) - WittVector.teichmuller p π₀ * ψ h := by
  simp [distinguishedPowerSeries, map_sub, map_mul, AlgHom.commutes]

theorem constantCoeff_algebraMap {n : ℕ} (x : WittVector p O) :
    constantCoeff (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) x) = x := by
  rw [← MvPowerSeries.c_eq_algebraMap, constantCoeff_C]

noncomputable def constantCoeffAlgHom (n : ℕ) :
    MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O :=
  { (constantCoeff : MvPowerSeries (Fin n) (WittVector p O) →+* WittVector p O) with
    commutes' := fun x => constantCoeff_algebraMap x }

theorem constantCoeffAlgHom_apply {n : ℕ} (f : MvPowerSeries (Fin n) (WittVector p O)) :
    constantCoeffAlgHom n f = constantCoeff f := rfl

theorem isOpenUnitBallPoint_constantCoeffAlgHom (V : PerfectCompleteValuation p O) (n : ℕ) : IsOpenUnitBallPoint V (0 : Fin n → O) (constantCoeffAlgHom n) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · simp only [Pi.zero_apply, map_zero]; exact zero_lt_one
  · rw [constantCoeffAlgHom_apply, constantCoeff_X, Pi.zero_apply, WittVector.teichmuller_zero]

theorem coeff_single_one_mul {n : ℕ} (i : Fin n) (F K : MvPowerSeries (Fin n) (WittVector p O)) :
    coeff (Finsupp.single i 1) (F * K) =
      constantCoeff F * coeff (Finsupp.single i 1) K +
        coeff (Finsupp.single i 1) F * constantCoeff K := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ]

theorem exists_eq_sum_X_mul_of_constantCoeff_eq_zero {R : Type*} [CommRing R] {n : ℕ} (g : MvPowerSeries (Fin n) R)
    (hg : constantCoeff g = 0) :
    ∃ G : Fin n → MvPowerSeries (Fin n) R, g = ∑ i, X i * G i ∧
      ∀ i, constantCoeff (G i) = coeff (Finsupp.single i 1) g := by
  classical
  let G : Fin n → MvPowerSeries (Fin n) R := fun i m =>
    if ∀ j < i, m j = 0 then coeff (m + Finsupp.single i 1) g else 0
  have hG : ∀ i m, coeff m (G i) =
      if ∀ j < i, m j = 0 then coeff (m + Finsupp.single i 1) g else 0 := fun i m => rfl
  refine ⟨G, ?_, fun i => ?_⟩
  · ext m
    rw [map_sum]
    simp_rw [X_def, coeff_monomial_mul, one_mul, hG]
    by_cases hm : m = 0
    · subst hm
      rw [coeff_zero_eq_constantCoeff_apply, hg]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      rw [if_neg]
      rw [Finsupp.single_le_iff]; simp
    · have hne : m.support.Nonempty := Finsupp.support_nonempty_iff.2 hm
      have hi0 : m (m.support.min' hne) ≠ 0 :=
        Finsupp.mem_support_iff.1 (m.support.min'_mem hne)
      have hlt : ∀ j < m.support.min' hne, m j = 0 := fun j hj => by
        by_contra h
        exact absurd (m.support.min'_le j (Finsupp.mem_support_iff.2 h)) (not_le.2 hj)
      rw [Finset.sum_eq_single (m.support.min' hne)]
      · have hle : Finsupp.single (m.support.min' hne) 1 ≤ m := by
          rw [Finsupp.single_le_iff]; omega
        rw [if_pos hle, if_pos, tsub_add_cancel_of_le hle]
        intro j hj
        simp [(ne_of_lt hj).symm, hlt j hj]
      · intro i _ hi
        split_ifs with h1 h2 <;> try rfl
        exfalso
        rw [Finsupp.single_le_iff] at h1
        rcases lt_or_gt_of_ne hi with h | h
        · have := hlt i h; omega
        · have := h2 _ h
          simp [(ne_of_lt h)] at this
          exact hi0 this
      · simp
  · rw [← coeff_zero_eq_constantCoeff_apply, hG]; simp

theorem untiltNorm_zero {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) :
    untiltNorm V ξ 0 = 0 := by
  obtain ⟨-, -, -, -, hz, -⟩ := hN ξ hξ
  exact (hz 0).2 (Ideal.zero_mem _)

theorem mul_untiltNorm_sum_le {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    {ι : Type*} (s : Finset ι) (x : ι → WittVector p O) (c B : ℝ≥0)
    (hx : ∀ i ∈ s, c * untiltNorm V ξ (x i) ≤ B) :
    c * untiltNorm V ξ (∑ i ∈ s, x i) ≤ B := by
  obtain ⟨-, -, hadd, -⟩ := hN ξ hξ
  refine Finset.sum_induction x (fun y => c * untiltNorm V ξ y ≤ B) (fun y z hy hz => ?_) ?_ hx
  · calc c * untiltNorm V ξ (y + z) ≤ c * max (untiltNorm V ξ y) (untiltNorm V ξ z) := by
          gcongr; exact hadd y z
      _ ≤ B := by
          rcases le_total (untiltNorm V ξ y) (untiltNorm V ξ z) with h | h
          · rw [max_eq_right h]; exact hz
          · rw [max_eq_left h]; exact hy
  · show c * untiltNorm V ξ 0 ≤ B
    rw [untiltNorm_zero hN hξ, mul_zero]; exact zero_le

theorem untiltNorm_eq_valuation_mul_of_sub_mem_span {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O}
    (hξ : IsDistinguished V ξ) {x y : WittVector p O} {a : O}
    (h : x - WittVector.teichmuller p a * y ∈ Ideal.span {ξ}) :
    untiltNorm V ξ x = V.v a * untiltNorm V ξ y := by
  obtain ⟨hT, hmul, -, -, -, -, hcong, -⟩ := hN ξ hξ
  rw [hcong x _ h, hmul, hT]

theorem exists_decomposition_with_constantCoeff_eq_zero (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) {n : ℕ}
    {P F : MvPowerSeries (Fin n) (WittVector p O)}
    {a : O} (hξ : IsDistinguished V (constantCoeff P)) (ha : a ≠ 0) (hF0 : constantCoeff F = 0)
    (hF : F ∈ Ideal.span ({algebraMap (WittVector p O) _ (WittVector.teichmuller p a), P} :
      Set (MvPowerSeries (Fin n) (WittVector p O)))) :
    ∃ g k : MvPowerSeries (Fin n) (WittVector p O),
      F = algebraMap (WittVector p O) _ (WittVector.teichmuller p a) * g + P * k ∧
      constantCoeff g = 0 ∧ constantCoeff k = 0 := by
  have := isDomain V
  obtain ⟨g, k, hgk⟩ := Ideal.mem_span_pair.1 hF
  have h0 : WittVector.teichmuller p a * constantCoeff g + constantCoeff P * constantCoeff k
      = 0 := by
    have := congrArg constantCoeff hgk
    rw [map_add, map_mul, map_mul, constantCoeff_algebraMap, hF0] at this
    rw [← this]; ring
  obtain ⟨hT, hmul, -, -, hz, -⟩ := hN _ hξ
  have hg0 : constantCoeff g ∈ Ideal.span {constantCoeff P} := by
    have h1 : WittVector.teichmuller p a * constantCoeff g ∈ Ideal.span {constantCoeff P} := by
      rw [eq_neg_of_add_eq_zero_left h0]
      exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
    have h2 := (hz _).2 h1
    rw [hmul, hT, mul_eq_zero] at h2
    rcases h2 with h2 | h2
    · exact absurd (V.eq_zero a h2) ha
    · exact (hz _).1 h2
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hg0
  have hk : constantCoeff k + WittVector.teichmuller p a * c = 0 := by
    have : constantCoeff P * (constantCoeff k + WittVector.teichmuller p a * c) = 0 := by
      rw [← h0, ← hc]; ring
    exact (mul_eq_zero.1 this).resolve_left (ne_zero_of_isDistinguished V hξ)
  refine ⟨g - P * algebraMap (WittVector p O) _ c,
    k + algebraMap (WittVector p O) _ (WittVector.teichmuller p a * c), ?_, ?_, ?_⟩
  · rw [← hgk, map_mul]; ring
  · rw [map_sub, map_mul, constantCoeff_algebraMap, ← hc]; ring
  · rw [map_add, constantCoeff_algebraMap, hk]

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SchwarzLemmaLinearPart

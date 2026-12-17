import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SupGaussRescale
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SupNormGaussNormComparison

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem untiltNorm_apply_le_pow_of_coeff_eq_zero_on_box (V : PerfectCompleteValuation p O) {n : ℕ} (hN : UntiltNormIsValuation V) (hE : ExistsBallPoint V n)
    (hU : BallPointUnique V n) (ξ : WittVector p O) (hξ : IsDistinguished V ξ) (ε : Fin n → O)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : IsOpenUnitBallPoint V ε ψ) (σ : O)
    (hσ : ∀ i, V.v (ε i) < V.v σ) (D : ℕ) (G : MvPowerSeries (Fin n) (WittVector p O))
    (hG : ∀ I, I ≤ boxIndex n D → MvPowerSeries.coeff I G = 0) :
    untiltNorm V ξ (ψ G) ≤ V.v σ ^ (D + 1) := by
  obtain ⟨hTm, hmul, -, -, -, hle1, -⟩ := hN ξ hξ
  have hdvd : ∀ i, σ ∣ ε i := fun i => V.dvd_of_le _ _ (hσ i).le
  choose γ hγ using hdvd
  have hγ1 : ∀ i, V.v (γ i) < 1 := by
    intro i
    by_contra hc; push Not at hc
    have := hσ i
    rw [hγ i, map_mul] at this
    exact absurd this (not_lt.mpr (le_mul_of_one_le_right zero_le hc))
  obtain ⟨χ, hχ⟩ := hE γ hγ1
  have hball : IsOpenUnitBallPoint V (fun i => σ * γ i) (SchwarzLemma.compScale σ χ) :=
    SchwarzLemma.isOpenUnitBallPoint_compScale V σ γ χ hχ (fun i => by rw [← hγ i]; exact hψ.1 i)
  have heq : ψ = SchwarzLemma.compScale σ χ := hU ε ψ _ hψ (by
    have : (fun i => σ * γ i) = ε := funext fun i => (hγ i).symm
    rwa [this] at hball)
  rw [heq, SchwarzLemma.compScale_apply, rescaleByTeichmuller_eq_C_mul_divTeichmullerPow σ D G hG, map_mul, SchwarzLemma.apply_C, hmul,
    show WittVector.teichmuller p σ ^ (D + 1) = WittVector.teichmuller p (σ ^ (D + 1)) from
      (map_pow _ _ _).symm, hTm, map_pow]
  exact mul_le_of_le_one_right zero_le (hle1 _)

theorem untiltNorm_le_max_pow_of_mem_span_pow (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) (ξ : WittVector p O) (hξ : IsDistinguished V ξ)
    (ϖ : O) :
    ∀ (m : ℕ) (x : WittVector p O),
      x ∈ Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ} : Set (WittVector p O)) ^ m →
      untiltNorm V ξ x ≤ max (untiltNorm V ξ (p : WittVector p O)) (V.v ϖ) ^ m := by
  obtain ⟨hTm, hmul, hadd, -, -, hle1, -⟩ := hN ξ hξ
  intro m
  induction m with
  | zero => intro x _; rw [pow_zero]; exact hle1 x
  | succ m ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on
      (C := fun x => untiltNorm V ξ x ≤ max (untiltNorm V ξ (p : WittVector p O)) (V.v ϖ) ^ (m + 1))
      hx (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.1 hb
      rw [hmul, pow_succ]
      refine mul_le_mul' (ih a ha) ?_
      refine (hadd _ _).trans (max_le ?_ ?_)
      · rw [hmul]; exact (mul_le_of_le_one_left zero_le (hle1 c)).trans (le_max_left _ _)
      · rw [hmul, hTm]; exact (mul_le_of_le_one_left zero_le (hle1 d)).trans (le_max_right _ _)
    · exact (hadd x y).trans (max_le hx hy)

theorem pow_dvd_coeff_zero_of_mem_span_pow (ϖ : O) : ∀ (m : ℕ) (x : WittVector p O),
    x ∈ Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ} : Set (WittVector p O)) ^ m →
    ϖ ^ m ∣ x.coeff 0 := by
  intro m
  induction m with
  | zero => intro x _; simp
  | succ m ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on (C := fun x : WittVector p O => ϖ ^ (m + 1) ∣ x.coeff 0)
      hx (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.1 hb
      have hb0 : ϖ ∣ (c * (p : WittVector p O) + d * WittVector.teichmuller p ϖ).coeff 0 := by
        simp only [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, WittVector.coeff_p_zero,
          WittVector.teichmuller_coeff_zero, mul_zero, zero_add]
        exact dvd_mul_left _ _
      rw [WittVector.mul_coeff_zero, pow_succ]
      exact mul_dvd_mul (ih a ha) hb0
    · rw [WittVector.add_coeff_zero]; exact dvd_add hx hy

theorem teichmuller_mem_span_pow_of_pow_dvd {ϖ c : O} (m : ℕ) (h : ϖ ^ m ∣ c) :
    WittVector.teichmuller p c ∈
      Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ} : Set (WittVector p O)) ^ m := by
  obtain ⟨t, rfl⟩ := h
  rw [map_mul, map_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) m)

theorem exists_eq_mul_add_teichmuller_pow_of_mem_span_pow (ϖ : O) : ∀ (m : ℕ) (x : WittVector p O),
    x ∈ Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ} : Set (WittVector p O)) ^ (m + 1) →
    ∃ z ∈ Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ} : Set (WittVector p O)) ^ m,
      ∃ u : WittVector p O,
      x = (p : WittVector p O) * z + WittVector.teichmuller p ϖ ^ (m + 1) * u := by
  intro m
  induction m with
  | zero =>
    intro x hx
    rw [zero_add, pow_one] at hx
    obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.1 hx
    exact ⟨c, by simp, d, by ring⟩
  | succ m ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on (C := fun x : WittVector p O =>
      ∃ z ∈ Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ} :
          Set (WittVector p O)) ^ (m + 1), ∃ u : WittVector p O,
      x = (p : WittVector p O) * z + WittVector.teichmuller p ϖ ^ (m + 1 + 1) * u)
      hx (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · obtain ⟨z, hz, u, rfl⟩ := ih a ha
      obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.1 hb
      refine ⟨z * (c * p + d * WittVector.teichmuller p ϖ) +
        WittVector.teichmuller p ϖ ^ (m + 1) * u * c, ?_, u * d, by ring⟩
      refine Ideal.add_mem _ ?_ ?_
      · rw [pow_succ]; exact Ideal.mul_mem_mul hz hb
      · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
          (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _))
    · obtain ⟨z, hz, u, rfl⟩ := hx
      obtain ⟨z', hz', u', rfl⟩ := hy
      exact ⟨z + z', Ideal.add_mem _ hz hz', u + u', by ring⟩

theorem mem_span_pow_of_natCast_mul_mem_pow_succ (V : PerfectCompleteValuation p O) (ϖ : O) (hϖ : ϖ ≠ 0) (m : ℕ) (y : WittVector p O)
    (hy : (p : WittVector p O) * y ∈
      Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ} : Set (WittVector p O)) ^ (m + 1)) :
    y ∈ Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ} : Set (WittVector p O)) ^ m := by
  have := UntiltDomain.isDomain V
  obtain ⟨z, hz, u, hzu⟩ := exists_eq_mul_add_teichmuller_pow_of_mem_span_pow ϖ m _ hy
  have hϖm : ϖ ^ (m + 1) ≠ 0 := pow_ne_zero _ hϖ
  have h : (p : WittVector p O) * (y - z) = WittVector.teichmuller p (ϖ ^ (m + 1)) * u := by
    rw [map_pow]; linear_combination hzu
  obtain ⟨t, ht⟩ := UntiltDomain.exists_eq_teichmuller_mul_of_p_mul_eq V hϖm h
  have hy' : y = z + WittVector.teichmuller p ϖ ^ m * (WittVector.teichmuller p ϖ * t) := by
    rw [map_pow] at ht; linear_combination ht
  rw [hy']
  exact Ideal.add_mem _ hz (Ideal.mul_mem_right _ _
    (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) m))

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SupNormGaussNormComparison

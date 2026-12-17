import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RescaledDecompositionNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormGenericPoint

open NNReal MvPowerSeries Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RestrictedPowerSeriesFiniteSupport

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem exists_polynomial_untiltNorm_eq_gaussNorm (V : PerfectCompleteValuation p O) {n : ℕ} (hS : SupEqGaussNorm V n) (hN : UntiltNormIsValuation V)
    (hE : ExistsBallPoint V n) (hU : BallPointUnique V n) (hP : PolynomialGaussNormLeSup V n) (hD : IsDistinguishedSubTeichmuller V)
    (π₀ ρ : O) (h f : MvPowerSeries (Fin n) (WittVector p O)) (hπ : V.v π₀ < 1) (hρ : ρ ≠ 0)
    (hρ1 : V.v ρ < 1) :
    ∃ g : MvPolynomial (Fin n) O, (∃ I, V.v (g.coeff I) = 1) ∧
      ∀ (β : Fin n → O) (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
        V.v (MvPolynomial.eval β g) = 1 → IsOpenUnitBallPoint V (fun j => ρ * β j) ψ →
        untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ f) = gaussNorm V (rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h)) (rescaleByTeichmuller ρ f) := by
  have hL := (hS π₀ ρ h f hπ hρ hρ1).1
  set S := gaussNorm V (rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h)) (rescaleByTeichmuller ρ f)
  have hub : ∀ ε ψ, IsOpenUnitBallPoint V ε ψ → ballRadius V ε ≤ V.v ρ → untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ f) ≤ S :=
    fun ε ψ hψ hr => hL.1 ⟨(ε, ψ), ⟨hψ, hr⟩, rfl⟩
  have hradβ : ∀ β : Fin n → O, ballRadius V (fun j => ρ * β j) ≤ V.v ρ := fun β =>
    Finset.sup_le fun j _ => by
      rw [map_mul]; exact mul_le_of_le_one_right zero_le (V.le_one _)
  by_cases hS0 : S = 0
  · refine ⟨1, ⟨0, by rw [MvPolynomial.coeff_zero_one, map_one]⟩, fun β ψ _ hψ => ?_⟩
    rw [hS0]
    exact le_antisymm ((hub _ ψ hψ (hradβ β)).trans hS0.le) zero_le
  have hSpos : 0 < S := pos_iff_ne_zero.2 hS0
  have hS1 : S ≤ 1 := hL.2 (by
    rintro y ⟨⟨ε, ψ⟩, ⟨hψ, -⟩, rfl⟩
    exact (hN _ (isDistinguished_and_untiltNorm_p_le V hN hD π₀ hπ h ψ).1).2.2.2.2.2.1 _)
  obtain ⟨a, ha⟩ := V.exists_val S hSpos hS1
  have ha0 : a ≠ 0 := fun h0 => by rw [h0, map_zero] at ha; exact hS0 ha.symm
  obtain ⟨r, hr1, hr2⟩ := exists_between hρ1
  obtain ⟨ρ', hρ'⟩ := V.exists_val r (lt_of_le_of_lt zero_le hr1) hr2.le
  have hρ'1 : V.v ρ' < 1 := hρ' ▸ hr2
  have hρρ' : V.v ρ < V.v ρ' := hρ' ▸ hr1
  have hapos : 0 < V.v a := ha ▸ hSpos
  obtain ⟨N, hN'⟩ := NNReal.exists_pow_lt_of_lt_one hapos hρ'1
  have hρN : V.v (ρ ^ N) ≤ V.v a := by
    rw [map_pow]; exact (pow_le_pow_left₀ zero_le hρρ'.le N).trans hN'.le
  obtain ⟨s, hs⟩ := V.dvd_of_le (ρ ^ N) a hρN
  have hR := windowLemmaOpenBall_of_windowLemmaUnitBall V n (windowLemmaUnitBall_of_untiltNormIsValuation V n hN hE hP hD) hE hU
  obtain ⟨Gp, Kp, D, hDG, hDK, hid⟩ := exists_rescaled_decomposition_of_untiltNorm_le V hR π₀ ρ h f hπ hρ hρ1 a ha0
    (fun ε ψ hψ hr => ha ▸ hub ε ψ hψ hr.le) N s hs
  have hRb : ∀ (β : Fin n → O)
      (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
      IsOpenUnitBallPoint V (fun j => ρ * β j) ψ →
      untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ (f - restrictSupport {I | totalDegree I < N} f) +
        WittVector.teichmuller p π₀ * ψ (h - restrictSupport {I | totalDegree I < N} h) *
          MvPolynomial.aeval (fun j => WittVector.teichmuller p (β j)) Kp) ≤
        V.v ρ' ^ N := by
    intro β ψ hψ
    obtain ⟨hd, -⟩ := isDistinguished_and_untiltNorm_p_le V hN hD π₀ hπ h ψ
    obtain ⟨hT, hM, hUl, hI, -, hL1, -⟩ := hN _ hd
    have hlt : ∀ j, V.v (ρ * β j) < V.v ρ' := fun j => lt_of_le_of_lt
      (by rw [map_mul]; exact mul_le_of_le_one_right zero_le (V.le_one _)) hρρ'
    have h1 : ∀ F, untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ (F - restrictSupport {I | totalDegree I < N} F)) ≤ V.v ρ' ^ N := by
      intro F
      rw [← map_pow]
      exact (hI _ _).2 (Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
        (apply_sub_restrictSupport_mem_span_pow V hE hU hρ'1 N F _ ψ hψ hlt))
    refine (hUl _ _).trans (max_le (h1 f) ?_)
    rw [hM, hM, hT]
    calc V.v π₀ * untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ (h - restrictSupport {I | totalDegree I < N} h)) *
          untiltNorm V (ψ (distinguishedPowerSeries π₀ h))
            (MvPolynomial.aeval (fun j => WittVector.teichmuller p (β j)) Kp)
        ≤ 1 * V.v ρ' ^ N * 1 :=
          mul_le_mul (mul_le_mul (V.le_one _) (h1 h) zero_le zero_le) (hL1 _) zero_le zero_le
      _ = V.v ρ' ^ N := by ring
  set g := Gp.map WittVector.constantCoeff with hgdef
  have hgs : ∀ β : Fin n → O,
      (MvPolynomial.aeval (fun j => WittVector.teichmuller p (β j)) Gp).coeff 0 =
        MvPolynomial.eval β g := by
    intro β
    rw [← WittVector.constantCoeff_apply, PowerSeriesTruncation.constantCoeff_aeval_teichmuller]
  refine ⟨g, ?_, fun β ψ hβ hψ => ?_⟩
  · by_contra hno
    push Not at hno
    set c := g.support.sup fun I => V.v (g.coeff I)
    have hc1 : c < 1 := by
      rw [Finset.sup_lt_iff zero_lt_one]
      intro I _
      exact lt_of_le_of_ne (V.le_one _) (hno I)
    have hev : ∀ β : Fin n → O, V.v (MvPolynomial.eval β g) ≤ c := by
      intro β
      rw [MvPolynomial.eval_eq]
      refine Valuation.map_sum_le _ fun I hI => ?_
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le (V.le_one _)).trans
        (Finset.le_sup (f := fun I => V.v (g.coeff I)) hI)
    have hB : max (V.v a * max c (V.v π₀)) (V.v ρ' ^ N) < V.v a :=
      max_lt (mul_lt_of_lt_one_right hapos (max_lt hc1 hπ)) hN'
    have hSLeMax : S ≤ max (V.v a * max c (V.v π₀)) (V.v ρ' ^ N) := hL.2 (by
      rintro y ⟨⟨ε, ψ⟩, ⟨hψ, hr⟩, rfl⟩
      have hdv : ∀ j, ∃ b, ε j = ρ * b := fun j => V.dvd_of_le _ _
        ((Finset.le_sup (f := fun i => V.v (ε i)) (Finset.mem_univ j)).trans hr)
      choose β hβ using hdv
      have hεβ : ε = fun j => ρ * β j := funext hβ
      subst hεβ
      obtain ⟨hd, hp⟩ := isDistinguished_and_untiltNorm_p_le V hN hD π₀ hπ h ψ
      obtain ⟨hT, hM, hUl, -⟩ := hN _ hd
      show untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ f) ≤ _
      rw [untiltNorm_eq_of_rescaled_decomposition V hN hD π₀ ρ hπ hρ h f a Gp Kp D N hDG hDK hid β ψ hψ]
      refine (hUl _ _).trans (max_le_max ?_ (hRb β ψ hψ))
      rw [hM, hT]
      have h2 := untiltNorm_le_max V hN hd
        (MvPolynomial.aeval (fun j => WittVector.teichmuller p (β j)) Gp)
      rw [hgs β] at h2
      gcongr
      exact h2.trans (max_le_max (hev β) hp))
    rw [← ha] at hSLeMax
    exact absurd (lt_of_le_of_lt hSLeMax hB) (lt_irrefl _)
  · obtain ⟨hd, hp⟩ := isDistinguished_and_untiltNorm_p_le V hN hD π₀ hπ h ψ
    obtain ⟨hT, hM, -⟩ := hN _ hd
    have h1 := untiltNorm_eq_one_of_valuation_coeff_zero V hN hd
      (MvPolynomial.aeval (fun j => WittVector.teichmuller p (β j)) Gp)
      (by rw [hgs β]; exact hβ) (lt_of_le_of_lt hp hπ)
    rw [untiltNorm_eq_of_rescaled_decomposition V hN hD π₀ ρ hπ hρ h f a Gp Kp D N hDG hDK hid β ψ hψ, untiltNorm_add_eq_of_lt V hN hd]
    · rw [hM, hT, h1, mul_one, ha]
    · rw [hM, hT, h1, mul_one]
      exact lt_of_le_of_lt (hRb β ψ hψ) hN'

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GaussNormGenericPoint

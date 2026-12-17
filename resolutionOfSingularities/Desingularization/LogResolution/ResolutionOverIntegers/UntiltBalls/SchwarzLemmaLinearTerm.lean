import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SchwarzLinearDecomposition
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SchwarzLemmaLinearPart

open NNReal MvPowerSeries

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem apply_C {n : ℕ} (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (c : WittVector p O) : ψ (C c) = c := by
  rw [MvPowerSeries.c_eq_algebraMap, AlgHom.commutes]; rfl

theorem sup_mul_le_of_forall_mul_le {n : ℕ} (x : Fin n → ℝ≥0) (r s : ℝ≥0) (h : ∀ i, x i * r ≤ s) :
    (Finset.univ.sup x) * r ≤ s := by
  rcases (Finset.univ : Finset (Fin n)).eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sup_empty, bot_eq_zero, zero_mul]; exact zero_le
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ hne x
    rw [hi]; exact h i

theorem isDistinguished_constantCoeff_distinguishedPowerSeries (V : PerfectCompleteValuation p O) (hD : IsDistinguishedSubTeichmuller V) {n : ℕ} (π₀ : O)
    (h : MvPowerSeries (Fin n) (WittVector p O))
    (hπ : V.v π₀ < 1) : IsDistinguished V (constantCoeff (distinguishedPowerSeries π₀ h)) := by
  rw [← constantCoeffAlgHom_apply, map_distinguishedPowerSeries]; exact hD _ _ hπ

theorem linearPartNorm_mul_le_of_untiltNorm_le (V : PerfectCompleteValuation p O) {n : ℕ} (hR : WindowLemmaOpenBall V n) (hN : UntiltNormIsValuation V)
    (hD : IsDistinguishedSubTeichmuller V) (π₀ ρ : O) (h f : MvPowerSeries (Fin n) (WittVector p O)) (a : O)
    (hπ : V.v π₀ < 1)
    (hf0 : constantCoeff f = 0) (ha : a ≠ 0) (hρ : ρ ≠ 0)
    (hs : ∀ ε ψ, IsOpenUnitBallPoint V ε ψ → ballRadius V ε < V.v ρ → untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ f) ≤ V.v a) :
    linearPartNorm V (constantCoeff (distinguishedPowerSeries π₀ h)) f * V.v ρ ≤ V.v a := by
  have hξ₀ := isDistinguished_constantCoeff_distinguishedPowerSeries V hD π₀ h hπ
  have hcs : ∀ F : MvPowerSeries (Fin n) (WittVector p O),
      constantCoeff (rescaleByTeichmuller ρ F) = constantCoeff F :=
    fun F => by
      rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, rescaleByTeichmuller,
        coeff_rescale]
      simp
  have hci : ∀ (F : MvPowerSeries (Fin n) (WittVector p O)) i,
      coeff (Finsupp.single i 1) (rescaleByTeichmuller ρ F) =
        WittVector.teichmuller p ρ * coeff (Finsupp.single i 1) F :=
    fun F i => by rw [rescaleByTeichmuller, coeff_rescale]; simp [Finsupp.prod_single_index]
  obtain ⟨g, k, hgk, hg0, hk0⟩ := exists_decomposition_with_constantCoeff_eq_zero V hN (by rw [hcs]; exact hξ₀) ha (by rw [hcs, hf0])
    (hR π₀ ρ h f a hπ ha hρ hs)
  obtain ⟨hT, hmul, -, -, -, hle1, -⟩ := hN _ hξ₀
  refine sup_mul_le_of_forall_mul_le _ _ _ fun i => ?_
  have hi := congrArg (coeff (Finsupp.single i 1)) hgk
  rw [map_add, coeff_single_one_mul, coeff_single_one_mul, constantCoeff_algebraMap, hg0, hk0, hcs, hci] at hi
  simp only [mul_zero, add_zero] at hi
  have h1 : untiltNorm V (constantCoeff (distinguishedPowerSeries π₀ h))
      (WittVector.teichmuller p ρ * coeff (Finsupp.single i 1) f) =
      V.v a * untiltNorm V (constantCoeff (distinguishedPowerSeries π₀ h)) (coeff (Finsupp.single i 1) g) := by
    apply untiltNorm_eq_valuation_mul_of_sub_mem_span hN hξ₀
    rw [hi, add_sub_cancel_left]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  rw [hmul, hT] at h1
  rw [mul_comm, h1]
  exact mul_le_of_le_one_right zero_le (hle1 _)

theorem untiltNorm_le_max_linearPartNorm_mul_ballRadius (V : PerfectCompleteValuation p O) {n : ℕ} (hW : WindowLemmaUnitBall V n) (hN : UntiltNormIsValuation V) (h12 : UntiltNormSymmUltrametric V)
    (hB : UntiltDistLeMulRadius V n) (hD : IsDistinguishedSubTeichmuller V) (π₀ : O) (h f : MvPowerSeries (Fin n) (WittVector p O))
    (a : O)
    (hπ : V.v π₀ < 1) (hf0 : constantCoeff f = 0) (ha : a ≠ 0)
    (hs : ∀ ε ψ, IsOpenUnitBallPoint V ε ψ → untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ f) ≤ V.v a)
    (ε : Fin n → O)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : IsOpenUnitBallPoint V ε ψ) :
    untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ f) ≤
      max (linearPartNorm V (constantCoeff (distinguishedPowerSeries π₀ h)) f * ballRadius V ε) (V.v a * ballRadius V ε ^ 2) := by
  have hξ₀ := isDistinguished_constantCoeff_distinguishedPowerSeries V hD π₀ h hπ
  have hξ : IsDistinguished V (ψ (distinguishedPowerSeries π₀ h)) := by rw [map_distinguishedPowerSeries]; exact hD _ _ hπ
  obtain ⟨g, k, hgk, hg0, hk0⟩ := exists_decomposition_with_constantCoeff_eq_zero V hN hξ₀ ha hf0 (hW π₀ h f a hπ ha hs)
  obtain ⟨G, hG, hG0⟩ := exists_eq_sum_X_mul_of_constantCoeff_eq_zero g hg0
  have hH : ∀ i, ∃ H : Fin n → MvPowerSeries (Fin n) (WittVector p O),
      G i - C (coeff (Finsupp.single i 1) g) = ∑ j, X j * H j := fun i => by
    obtain ⟨H, hH, -⟩ := exists_eq_sum_X_mul_of_constantCoeff_eq_zero (G i - C (coeff (Finsupp.single i 1) g))
      (by rw [map_sub, hG0, constantCoeff_C, sub_self])
    exact ⟨H, hH⟩
  choose H hH using hH
  set d := ballRadius V ε with hd
  set ξ₀ := constantCoeff (distinguishedPowerSeries π₀ h) with hξ₀def
  set ξ := ψ (distinguishedPowerSeries π₀ h) with hξdef
  have hfi : ∀ i, untiltNorm V ξ₀ (coeff (Finsupp.single i 1) f) =
      V.v a * untiltNorm V ξ₀ (coeff (Finsupp.single i 1) g) := fun i => by
    apply untiltNorm_eq_valuation_mul_of_sub_mem_span hN hξ₀
    rw [hgk, map_add, coeff_single_one_mul, coeff_single_one_mul, constantCoeff_algebraMap, hg0, hk0]
    simp only [mul_zero, add_zero, add_sub_cancel_left]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have hψf : untiltNorm V ξ (ψ f) = V.v a * untiltNorm V ξ (ψ g) := by
    apply untiltNorm_eq_valuation_mul_of_sub_mem_span hN hξ
    rw [hgk, map_add, map_mul, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      add_sub_cancel_left]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have hψg : ψ g = ∑ i, WittVector.teichmuller p (ε i) * ψ (G i) := by
    conv_lhs => rw [hG]
    rw [map_sum]
    simp_rw [map_mul, hψ.2]
  have hψG : ∀ i, ψ (G i) = coeff (Finsupp.single i 1) g +
      ∑ j, WittVector.teichmuller p (ε j) * ψ (H i j) := by
    intro i
    have := congrArg ψ (hH i)
    rw [map_sub, apply_C, map_sum] at this
    simp_rw [map_mul, hψ.2] at this
    rw [← this]; ring
  have hεd : ∀ i, V.v (ε i) ≤ d := fun i =>
    Finset.le_sup (f := fun i => V.v (ε i)) (Finset.mem_univ i)
  obtain ⟨hT, hmul, hadd, -, -, hle1, -⟩ := hN _ hξ
  have hξξ₀ : untiltNorm V ξ₀ ξ ≤ d := by
    rw [(h12 ξ ξ₀ hξ hξ₀).1]
    have := hB π₀ h ε ψ (constantCoeffAlgHom n) hπ hψ (isOpenUnitBallPoint_constantCoeffAlgHom V n)
    rw [constantCoeffAlgHom_apply] at this
    exact this.trans (mul_le_of_le_one_left zero_le (V.le_one _))
  have hGi : ∀ i, untiltNorm V ξ (ψ (G i)) ≤ max (untiltNorm V ξ₀ (coeff (Finsupp.single i 1) g)) d := by
    intro i
    rw [hψG]
    have h1 : untiltNorm V ξ (coeff (Finsupp.single i 1) g) ≤
        max (untiltNorm V ξ₀ (coeff (Finsupp.single i 1) g)) d :=
      ((h12 ξ ξ₀ hξ hξ₀).2 _).trans (max_le_max le_rfl hξξ₀)
    have h2 : 1 * untiltNorm V ξ (∑ j, WittVector.teichmuller p (ε j) * ψ (H i j)) ≤ d :=
      mul_untiltNorm_sum_le hN hξ _ _ _ _ fun j _ => by
        rw [one_mul, hmul, hT]
        exact mul_le_of_le_of_le_one (hεd j) (hle1 _)
    rw [one_mul] at h2
    exact (hadd _ _).trans (max_le h1 (h2.trans (le_max_right _ _)))
  have hell : ∀ i, untiltNorm V ξ₀ (coeff (Finsupp.single i 1) f) ≤ linearPartNorm V ξ₀ f := fun i =>
    Finset.le_sup (f := fun i => untiltNorm V ξ₀ (coeff (Finsupp.single i 1) f)) (Finset.mem_univ i)
  rw [hψf, hψg]
  refine mul_untiltNorm_sum_le hN hξ _ _ _ _ fun i _ => ?_
  rw [hmul, hT]
  have h1 := hGi i
  rcases le_total (untiltNorm V ξ₀ (coeff (Finsupp.single i 1) g)) d with hc | hc
  · rw [max_eq_right hc] at h1
    calc V.v a * (V.v (ε i) * untiltNorm V ξ (ψ (G i))) ≤ V.v a * (d * d) := by
          gcongr; exact hεd i
      _ = V.v a * d ^ 2 := by ring
      _ ≤ _ := le_max_right _ _
  · rw [max_eq_left hc] at h1
    calc V.v a * (V.v (ε i) * untiltNorm V ξ (ψ (G i))) ≤
          V.v a * (d * untiltNorm V ξ₀ (coeff (Finsupp.single i 1) g)) := by
          gcongr; exact hεd i
      _ = untiltNorm V ξ₀ (coeff (Finsupp.single i 1) f) * d := by rw [hfi]; ring
      _ ≤ linearPartNorm V ξ₀ f * d := by gcongr; exact hell i
      _ ≤ _ := le_max_left _ _

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SchwarzLemmaLinearPart

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal MvPowerSeries Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SchwarzLemmaLinearPart

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem schwarzLemmaLinearTerm_of_windowLemma (V : PerfectCompleteValuation p O) (n : ℕ) (hW : WindowLemmaUnitBall V n) (hR : WindowLemmaOpenBall V n)
    (hN : UntiltNormIsValuation V) (h12 : UntiltNormSymmUltrametric V) (hB : UntiltDistLeMulRadius V n) (hD : IsDistinguishedSubTeichmuller V) : SchwarzLemmaLinearTerm V n := by
  intro π₀ h f hπ hf0
  have hξ : ∀ ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O,
      IsDistinguished V (ψ (distinguishedPowerSeries π₀ h)) := fun ψ => by rw [map_distinguishedPowerSeries]; exact hD _ _ hπ
  have hle1 : ∀ ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O,
      untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ f) ≤ 1 := fun ψ => (hN _ (hξ ψ)).2.2.2.2.2.1 _
  refine ⟨fun s hs ε ψ hψ => ?_, fun r s hr hr1 hs => ?_⟩
  · rcases eq_or_ne s 0 with h0 | h0
    · exact (hs ε ψ hψ).trans (by rw [h0]; exact zero_le)
    · have hpos : 0 < min s 1 := lt_min (pos_iff_ne_zero.2 h0) one_pos
      obtain ⟨a, ha⟩ := V.exists_val (min s 1) hpos (min_le_right _ _)
      have ha0 : a ≠ 0 := by rintro rfl; rw [map_zero] at ha; exact hpos.ne ha
      refine (untiltNorm_le_max_linearPartNorm_mul_ballRadius V hW hN h12 hB hD π₀ h f a hπ hf0 ha0 (fun ε' ψ' hψ' => ?_) ε ψ hψ).trans ?_
      · rw [ha]; exact le_min (hs ε' ψ' hψ') (hle1 ψ')
      · rw [ha]; gcongr; exact min_le_left _ _
  · obtain ⟨ρ, hρ⟩ := V.exists_val r hr hr1
    have hρ0 : ρ ≠ 0 := by rintro rfl; rw [map_zero] at hρ; exact hr.ne hρ
    refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    have hpos : 0 < min c 1 := lt_min (lt_of_le_of_lt zero_le hc) one_pos
    obtain ⟨a, ha⟩ := V.exists_val _ hpos (min_le_right _ _)
    have ha0 : a ≠ 0 := by rintro rfl; rw [map_zero] at ha; exact hpos.ne ha
    have := linearPartNorm_mul_le_of_untiltNorm_le V hR hN hD π₀ ρ h f a hπ hf0 ha0 hρ0 (fun ε' ψ' hψ' hrad => by
      rw [ha]
      exact le_min ((hs ε' ψ' hψ' (by rwa [hρ] at hrad)).trans hc.le) (hle1 ψ'))
    rw [hρ, ha] at this
    exact this.trans (min_le_left _ _)

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

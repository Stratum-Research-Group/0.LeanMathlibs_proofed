import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CoefficientMembership
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SupNormGaussNormComparison

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem untiltNorm_le_of_rescale_eq_teichmuller_mul_add (V : PerfectCompleteValuation p O) {n : ℕ} (hN : UntiltNormIsValuation V) (hE : ExistsBallPoint V n)
    (hU : BallPointUnique V n) (hD : IsDistinguishedSubTeichmuller V) (π₀ ρ : O) (h f : MvPowerSeries (Fin n) (WittVector p O))
    (hπ : V.v π₀ < 1) (hρ0 : ρ ≠ 0) (hρ1 : V.v ρ < 1) (a : O)
    (g k : MvPowerSeries (Fin n) (WittVector p O))
    (hg : IsRestricted V g) (hk : IsRestricted V k)
    (hdec : rescaleByTeichmuller ρ f = algebraMap (WittVector p O) _ (WittVector.teichmuller p a) * g +
      rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h) * k)
    (ε : Fin n → O) (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : IsOpenUnitBallPoint V ε ψ)
    (hr : ballRadius V ε ≤ V.v ρ) : untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ f) ≤ V.v a := by
  have hξ : IsDistinguished V (ψ (distinguishedPowerSeries π₀ h)) := SchwarzLemma.isDistinguished_apply_distinguishedPowerSeries V hD ψ π₀ h hπ
  obtain ⟨hTm, hmul, hadd, -, -, hle1, hcong, -, -, -, hp1⟩ := hN _ hξ
  obtain ⟨r₁, hr₁a, hr₁b⟩ := exists_between hρ1
  have hr₁0 : 0 < r₁ := lt_of_le_of_lt zero_le hr₁a
  obtain ⟨ρ₁, hρ₁⟩ := V.exists_val r₁ hr₁0 hr₁b.le
  have hεσ : ∀ i, V.v (ε i) < V.v ρ₁ := fun i => by
    rw [hρ₁]; exact lt_of_le_of_lt ((SchwarzLemma.v_le_ballRadius V ε i).trans hr) hr₁a
  have hρ₁1 : V.v ρ₁ ≤ 1 := V.le_one ρ₁
  set L := max (V.v ρ₁) (max (untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (p : WittVector p O)) (V.v ρ)) with hL
  have hL1 : L < 1 := max_lt (hρ₁ ▸ hr₁b) (max_lt hp1 hρ1)
  have hdvd : ∀ i, ρ ∣ ε i := fun i => V.dvd_of_le _ _ ((SchwarzLemma.v_le_ballRadius V ε i).trans hr)
  choose β hβ using hdvd
  have hεβ : (fun i => WittVector.teichmuller p (ρ * β i)) =
      fun i => WittVector.teichmuller p (ε i) := funext fun i => by rw [← hβ i]
  have key : ∀ m : ℕ, untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ f) ≤ max (V.v a) (L ^ m) := by
    intro m
    obtain ⟨D, hmD, hDS⟩ := exists_le_boxIndex_of_finite _ ((hg ρ hρ0 hρ1 m).union (hk ρ hρ0 hρ1 m)) m
    have hscaleK : ∀ (G : MvPowerSeries (Fin n) (WittVector p O)) (N : ℕ), m ≤ N + 1 →
        ∀ I, ¬ I ≤ boxIndex n N →
        MvPowerSeries.coeff I (rescaleByTeichmuller ρ G) ∈
          Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ρ} :
            Set (WittVector p O)) ^ m := by
      intro G N hN' I hI
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (hN'.trans (succ_le_totalDegree_of_not_le_boxIndex I hI))
      rw [coeff_rescaleByTeichmuller, hj, pow_add]
      refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ ?_)
      rw [← map_pow]; exact teichmuller_mem_span_pow_of_pow_dvd m dvd_rfl
    have hgK : ∀ I, ¬ I ≤ boxIndex n D →
        MvPowerSeries.coeff I g ∈
          Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ρ} :
            Set (WittVector p O)) ^ m :=
      fun I hI => by by_contra hc; exact hI (hDS I (Or.inl hc))
    have hkK : ∀ I, ¬ I ≤ boxIndex n D →
        MvPowerSeries.coeff I k ∈
          Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ρ} :
            Set (WittVector p O)) ^ m :=
      fun I hI => by by_contra hc; exact hI (hDS I (Or.inr hc))
    set gP := MvPowerSeries.trunc' (WittVector p O) (boxIndex n D) g
    set kP := MvPowerSeries.trunc' (WittVector p O) (boxIndex n D) k
    set ΨP := MvPowerSeries.trunc' (WittVector p O) (boxIndex n D) (rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h))
    set FP := MvPowerSeries.trunc' (WittVector p O) (boxIndex n (2 * D)) (rescaleByTeichmuller ρ f)
    set Δ := FP - MvPolynomial.C (WittVector.teichmuller p a) * gP - ΨP * kP with hΔdef
    have hΔci : CoeffsMem (Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ρ} :
        Set (WittVector p O)) ^ m) (Δ : MvPowerSeries (Fin n) (WittVector p O)) := by
      have hid : (Δ : MvPowerSeries (Fin n) (WittVector p O)) =
          MvPowerSeries.C (WittVector.teichmuller p a) *
              (g - (gP : MvPowerSeries (Fin n) (WittVector p O))) +
            (rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h) - (ΨP : MvPowerSeries (Fin n) (WittVector p O))) * k +
            (ΨP : MvPowerSeries (Fin n) (WittVector p O)) *
              (k - (kP : MvPowerSeries (Fin n) (WittVector p O))) -
            (rescaleByTeichmuller ρ f - (FP : MvPowerSeries (Fin n) (WittVector p O))) := by
        have hdec' : rescaleByTeichmuller ρ f = MvPowerSeries.C (WittVector.teichmuller p a) * g +
            rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h) * k := by
          rw [hdec, MvPowerSeries.c_eq_algebraMap]
        rw [hΔdef, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_sub, map_mul,
          map_mul]
        simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C]
        linear_combination hdec'
      rw [hid]
      exact coeffsMem_sub (coeffsMem_add (coeffsMem_add (coeffsMem_mul_left _ (coeffsMem_sub_trunc D g hgK))
        (coeffsMem_mul_right k (coeffsMem_sub_trunc D _ (hscaleK _ D (by omega)))))
        (coeffsMem_mul_left _ (coeffsMem_sub_trunc D k hkK))) (coeffsMem_sub_trunc (2 * D) _ (hscaleK f (2 * D) (by omega)))
    have hΔ : ∀ d, Δ.coeff d ∈ Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ρ} :
        Set (WittVector p O)) ^ m := fun d => by
      rw [← MvPolynomial.coeff_coe]; exact hΔci d
    have hev : MvPolynomial.eval (fun i => WittVector.teichmuller p (β i)) FP =
        WittVector.teichmuller p a * MvPolynomial.eval (fun i => WittVector.teichmuller p (β i)) gP +
        MvPolynomial.eval (fun i => WittVector.teichmuller p (β i)) ΨP *
          MvPolynomial.eval (fun i => WittVector.teichmuller p (β i)) kP +
        MvPolynomial.eval (fun i => WittVector.teichmuller p (β i)) Δ := by
      rw [hΔdef, map_sub, map_sub, map_mul, map_mul, MvPolynomial.eval_C]; ring
    have hF : MvPolynomial.eval (fun i => WittVector.teichmuller p (β i)) FP =
        ψ (MvPowerSeries.trunc' (WittVector p O) (boxIndex n (2 * D)) f :
          MvPowerSeries (Fin n) (WittVector p O)) := by
      rw [apply_coe_eq_eval_of_isOpenUnitBallPoint V hψ, ← hεβ]; exact eval_trunc_rescaleByTeichmuller _ ρ β f
    have hΨ : MvPolynomial.eval (fun i => WittVector.teichmuller p (β i)) ΨP =
        ψ (MvPowerSeries.trunc' (WittVector p O) (boxIndex n D) (distinguishedPowerSeries π₀ h) :
          MvPowerSeries (Fin n) (WittVector p O)) := by
      rw [apply_coe_eq_eval_of_isOpenUnitBallPoint V hψ, ← hεβ]; exact eval_trunc_rescaleByTeichmuller _ ρ β _
    have e1 : ψ f = ψ (MvPowerSeries.trunc' (WittVector p O) (boxIndex n (2 * D)) f :
          MvPowerSeries (Fin n) (WittVector p O)) +
        ψ (f - (MvPowerSeries.trunc' (WittVector p O) (boxIndex n (2 * D)) f :
          MvPowerSeries (Fin n) (WittVector p O))) := by
      rw [map_sub]; ring
    have e2 : ψ (distinguishedPowerSeries π₀ h) =
        ψ (MvPowerSeries.trunc' (WittVector p O) (boxIndex n D) (distinguishedPowerSeries π₀ h) :
          MvPowerSeries (Fin n) (WittVector p O)) +
        ψ (distinguishedPowerSeries π₀ h - (MvPowerSeries.trunc' (WittVector p O) (boxIndex n D) (distinguishedPowerSeries π₀ h) :
          MvPowerSeries (Fin n) (WittVector p O))) := by
      rw [map_sub]; ring
    have htf : untiltNorm V (ψ (distinguishedPowerSeries π₀ h))
        (ψ (f - (MvPowerSeries.trunc' (WittVector p O) (boxIndex n (2 * D)) f :
          MvPowerSeries (Fin n) (WittVector p O)))) ≤ L ^ m := by
      refine (untiltNorm_apply_le_pow_of_coeff_eq_zero_on_box V hN hE hU _ hξ ε ψ hψ ρ₁ hεσ (2 * D) _
        (fun I hI => by rw [coeff_sub_trunc, if_pos hI])).trans ?_
      exact (pow_le_pow_of_le_one zero_le hρ₁1 (by omega)).trans
        (pow_le_pow_left₀ zero_le (le_max_left _ _) m)
    have htΦ : untiltNorm V (ψ (distinguishedPowerSeries π₀ h))
        (ψ (distinguishedPowerSeries π₀ h - (MvPowerSeries.trunc' (WittVector p O) (boxIndex n D) (distinguishedPowerSeries π₀ h) :
          MvPowerSeries (Fin n) (WittVector p O)))) ≤ L ^ m := by
      refine (untiltNorm_apply_le_pow_of_coeff_eq_zero_on_box V hN hE hU _ hξ ε ψ hψ ρ₁ hεσ D _
        (fun I hI => by rw [coeff_sub_trunc, if_pos hI])).trans ?_
      exact (pow_le_pow_of_le_one zero_le hρ₁1 (by omega)).trans
        (pow_le_pow_left₀ zero_le (le_max_left _ _) m)
    have hΔv : untiltNorm V (ψ (distinguishedPowerSeries π₀ h))
        (MvPolynomial.eval (fun i => WittVector.teichmuller p (β i)) Δ) ≤ L ^ m :=
      (untiltNorm_le_max_pow_of_mem_span_pow V hN _ hξ ρ m _ (eval_mem_of_coeff_mem _ Δ hΔ)).trans
        (pow_le_pow_left₀ zero_le (le_max_right _ _) m)
    set X := MvPolynomial.eval (fun i => WittVector.teichmuller p (β i)) gP
    set Y := MvPolynomial.eval (fun i => WittVector.teichmuller p (β i)) kP
    set tf := ψ (f - (MvPowerSeries.trunc' (WittVector p O) (boxIndex n (2 * D)) f :
      MvPowerSeries (Fin n) (WittVector p O)))
    set tΦ := ψ (distinguishedPowerSeries π₀ h - (MvPowerSeries.trunc' (WittVector p O) (boxIndex n D) (distinguishedPowerSeries π₀ h) :
      MvPowerSeries (Fin n) (WittVector p O)))
    set ev := MvPolynomial.eval (fun i => WittVector.teichmuller p (β i)) Δ
    have hψf : ψ f - (WittVector.teichmuller p a * X + (ev + tf + tΦ * -Y)) =
        Y * ψ (distinguishedPowerSeries π₀ h) := by
      linear_combination e1 - hF + hev + Y * hΨ - Y * e2
    rw [hcong _ _ (Ideal.mem_span_singleton'.2 ⟨Y, hψf.symm⟩)]
    refine (hadd _ _).trans (max_le_max ?_ ?_)
    · rw [hmul, hTm]; exact mul_le_of_le_one_right zero_le (hle1 _)
    · refine (hadd _ _).trans (max_le ((hadd _ _).trans (max_le hΔv htf)) ?_)
      rw [hmul]; exact (mul_le_of_le_one_right zero_le (hle1 _)).trans htΦ
  by_contra hcon
  push Not at hcon
  obtain ⟨m, hm⟩ := NNReal.exists_pow_lt_of_lt_one (lt_of_le_of_lt zero_le hcon) hL1
  exact absurd (key m) (not_le.mpr (max_lt hcon hm))

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SupNormGaussNormComparison

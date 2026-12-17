import Foliation.Curves.Local.NormalModule.ExponentArithmetic

namespace Foliation.Curves.Local.BoundedCase

open NormalModule

noncomputable section

def RhoMinExceedsThreshold (c2 : ℕ) (M s0 rho0 : ℝ) : Prop := rho0 < denseExponentSeqMin c2 M s0

def RhoMinDominatesPhiTau (c2 : ℕ) (M s0 C etaF phi tau : ℝ) : Prop := phi + tau + 1 ≤ denseExponentSeqMin c2 M s0 - C - etaF

def MLargeEnough (c2 : ℕ) (M s0 C etaF phi : ℝ) : Prop :=
  |phi| + |s0| * (c2 + 1) + 2 < M - lossBound c2 s0 C etaF ∧ |phi| + |s0| + 2 < denseExponentSeqMin c2 M s0 - C - etaF

structure StandingArithmeticHypotheses (c2 : ℕ) (M s0 C σ etaF phi tau rho0 : ℝ) (mg : Fin c2 → ℝ) : Prop where
  one_le_c2 : 1 ≤ c2
  C_nonneg : 0 ≤ C
  hσ0 : 0 ≤ σ
  hσ : σ ≤ etaF
  margin_pos : ∀ q, 0 < mg q
  rhoMinExceedsThreshold : RhoMinExceedsThreshold c2 M s0 rho0
  rhoMinDominatesPhiTau : RhoMinDominatesPhiTau c2 M s0 C etaF phi tau
  mLargeEnough : MLargeEnough c2 M s0 C etaF phi

theorem phiDiff_ge_phi_add_tau_add_one (c2 : ℕ) (M s0 C etaF phi tau : ℝ) (phiDiff : EReal)
    (hL6 : ((denseExponentSeqMin c2 M s0 - C - etaF : ℝ) : EReal) ≤ phiDiff) (h2 : RhoMinDominatesPhiTau c2 M s0 C etaF phi tau) :
    ((phi + tau + 1 : ℝ) : EReal) ≤ phiDiff := by
  exact le_trans (EReal.coe_le_coe_iff.mpr h2) hL6

theorem exists_mem_dense_of_large_bounds (Γ : AddSubgroup ℝ) (hΓ : Dense (Γ : Set ℝ)) (c2 : ℕ)
    (s0 C etaF phi tau rho0 : ℝ) :
    ∃ M ∈ Γ, RhoMinExceedsThreshold c2 M s0 rho0 ∧ RhoMinDominatesPhiTau c2 M s0 C etaF phi tau ∧ MLargeEnough c2 M s0 C etaF phi := by
  set m := min 0 (((c2 : ℝ) - 1) * s0) with hm
  set B := max (max (rho0 - m) (phi + tau + 1 - m + C + etaF))
    (max (|phi| + |s0| * (c2 + 1) + 2 + lossBound c2 s0 C etaF) (|phi| + |s0| + 2 - m + C + etaF)) with hB
  have h1 : rho0 - m ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2 : phi + tau + 1 - m + C + etaF ≤ B := le_trans (le_max_right _ _) (le_max_left _ _)
  have h3 : |phi| + |s0| * (c2 + 1) + 2 + lossBound c2 s0 C etaF ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have h4 : |phi| + |s0| + 2 - m + C + etaF ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨M, hMΓ, hM, -⟩ := hΓ.exists_between (lt_add_one B)
  refine ⟨M, hMΓ, ?_, ?_, ?_, ?_⟩
  · unfold RhoMinExceedsThreshold denseExponentSeqMin; rw [← hm]; linarith
  · unfold RhoMinDominatesPhiTau denseExponentSeqMin; rw [← hm]; linarith
  · linarith
  · unfold denseExponentSeqMin; rw [← hm]; linarith

example : StandingArithmeticHypotheses 1 100 0 0 0 0 0 0 0 (fun _ => 1) := by
  refine ⟨le_refl _, le_refl _, le_refl _, le_refl _, fun _ => one_pos, ?_, ?_, ?_⟩
  · unfold RhoMinExceedsThreshold denseExponentSeqMin; norm_num
  · unfold RhoMinDominatesPhiTau denseExponentSeqMin; norm_num
  · unfold MLargeEnough lossBound denseExponentSeqMin; norm_num

def ExponentLtPhi (phi : ℝ) (s : EReal) : Prop := s < phi
def PhiLeExponentAndPhiEqBaseField (phi : ℝ) (phiL0 s : EReal) : Prop := (phi : EReal) ≤ s ∧ (phi : EReal) = phiL0
def ExponentEqPhiLtBaseField (phi : ℝ) (phiL0 s : EReal) : Prop := s = phi ∧ (phi : EReal) < phiL0
def PhiLtExponentAndPhiLtBaseField (phi : ℝ) (phiL0 s : EReal) : Prop := (phi : EReal) < s ∧ (phi : EReal) < phiL0

theorem exactly_one_case (phi : ℝ) (phiL0 s : EReal) (h : (phi : EReal) ≤ phiL0) :
    (ExponentLtPhi phi s ∨ PhiLeExponentAndPhiEqBaseField phi phiL0 s ∨ ExponentEqPhiLtBaseField phi phiL0 s ∨ PhiLtExponentAndPhiLtBaseField phi phiL0 s) ∧
    ¬ (ExponentLtPhi phi s ∧ PhiLeExponentAndPhiEqBaseField phi phiL0 s) ∧ ¬ (ExponentLtPhi phi s ∧ ExponentEqPhiLtBaseField phi phiL0 s) ∧
    ¬ (ExponentLtPhi phi s ∧ PhiLtExponentAndPhiLtBaseField phi phiL0 s) ∧ ¬ (PhiLeExponentAndPhiEqBaseField phi phiL0 s ∧ ExponentEqPhiLtBaseField phi phiL0 s) ∧
    ¬ (PhiLeExponentAndPhiEqBaseField phi phiL0 s ∧ PhiLtExponentAndPhiLtBaseField phi phiL0 s) ∧ ¬ (ExponentEqPhiLtBaseField phi phiL0 s ∧ PhiLtExponentAndPhiLtBaseField phi phiL0 s) := by
  unfold ExponentLtPhi PhiLeExponentAndPhiEqBaseField ExponentEqPhiLtBaseField PhiLtExponentAndPhiLtBaseField
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases lt_trichotomy s phi with h1 | h1 | h1
    · exact Or.inl h1
    · rcases h.lt_or_eq with h2 | h2
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
      · exact Or.inr (Or.inl ⟨h1.symm.le, h2⟩)
    · rcases h.lt_or_eq with h2 | h2
      · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
      · exact Or.inr (Or.inl ⟨h1.le, h2⟩)
  · rintro ⟨h1, h2, -⟩; exact absurd h1 (not_lt.mpr h2)
  · rintro ⟨h1, h2, -⟩; rw [h2] at h1; exact lt_irrefl _ h1
  · rintro ⟨h1, h2, -⟩; exact lt_asymm h1 h2
  · rintro ⟨⟨-, h1⟩, -, h2⟩; rw [h1] at h2; exact lt_irrefl _ h2
  · rintro ⟨⟨-, h1⟩, -, h2⟩; rw [h1] at h2; exact lt_irrefl _ h2
  · rintro ⟨⟨h1, -⟩, h2, -⟩; rw [h1] at h2; exact lt_irrefl _ h2

theorem phi_eq_zero_of_eq_normalised_phiL0 (phi : ℝ) (phiL0 : EReal) (hn : phiL0 = 0 ∨ phiL0 = ⊤)
    (h : (phi : EReal) = phiL0) : phi = 0 ∧ phiL0 = 0 := by
  rcases hn with h0 | ht
  · rw [h0] at h
    exact ⟨by exact_mod_cast h, h0⟩
  · rw [ht] at h; exact absurd h (EReal.coe_ne_top phi)

theorem bounds_phiLeExponentAndPhiEqBaseField (c2 : ℕ) (M s0 C σ etaF phi tau rho0 : ℝ) (mg : Fin c2 → ℝ)
    (hstd : StandingArithmeticHypotheses c2 M s0 C σ etaF phi tau rho0 mg) (s phiL0 : EReal) (nuG : Fin c2 → EReal)
    (hphi : phi = 0) (hL0 : phiL0 = 0) (hs : (0 : EReal) ≤ s) (hs0 : s0 = 0)
    (hG : ∀ i, ((min (min phi s0 + finMin c2 hstd.one_le_c2 mg) (M - lossBound c2 s0 C etaF) : ℝ) : EReal) ≤ nuG i)
    (γ : ℝ) (hγ : γ = 0) :
    (c2 : ℝ) * |s0| < M - lossBound c2 s0 C etaF ∧ (s0 : EReal) ≤ s ∧ (∀ i, (0 : EReal) < nuG i) ∧
    (γ : EReal) ≤ phiL0 ∧ 0 < M - lossBound c2 s0 C etaF ∧
    0 < denseExponentSeqMin c2 M s0 - C - σ - γ ∧ 0 < thresholdExponent c2 M s0 C σ - γ := by
  obtain ⟨hc2, hC, hσ0, hσ, hmg, hm1, hm2, hm3a, hm3b⟩ := hstd
  have hmgpos : 0 < finMin c2 hc2 mg := (Finset.lt_inf'_iff _).mpr fun q _ => hmg q
  have hNs := sub_lossBound_le_thresholdExponent c2 M s0 C σ etaF hC hσ
  have hp : 0 ≤ (c2 : ℝ) * |s0| := mul_nonneg (Nat.cast_nonneg c2) (abs_nonneg s0)
  have hap := abs_nonneg phi
  have has := abs_nonneg s0
  have hphile := le_abs_self phi
  have hs0le := le_abs_self s0
  have hL14 : (c2 : ℝ) * |s0| < M - lossBound c2 s0 C etaF := by nlinarith
  subst phi s0 γ
  have hb : (0 : ℝ) < min (min 0 0 + finMin c2 hc2 mg) (M - lossBound c2 0 C etaF) :=
    lt_min (by rw [min_self]; linarith) (by linarith)
  refine ⟨hL14, by rw [EReal.coe_zero]; exact hs, fun i => ?_, by rw [hL0, EReal.coe_zero],
    by linarith, by linarith, by linarith⟩
  exact lt_of_lt_of_le (EReal.coe_pos.mpr hb) (hG i)

theorem bounds_exponentLtPhi (c2 : ℕ) (M s0 C σ etaF phi tau rho0 : ℝ) (mg : Fin c2 → ℝ)
    (hstd : StandingArithmeticHypotheses c2 M s0 C σ etaF phi tau rho0 mg) (s phiL0 : EReal) (nuG : Fin c2 → EReal)
    (hs : s = s0) (hsphi : s0 < phi) (hphiL0 : (phi : EReal) ≤ phiL0)
    (hG : ∀ i, ((min (min phi s0 + finMin c2 hstd.one_le_c2 mg) (M - lossBound c2 s0 C etaF) : ℝ) : EReal) ≤ nuG i)
    (γ : ℝ) (hγ : γ = s0) :
    (c2 : ℝ) * |s0| < M - lossBound c2 s0 C etaF ∧ (s0 : EReal) ≤ s ∧ s0 < phi ∧
    0 < min (finMin c2 hstd.one_le_c2 mg) (M - lossBound c2 s0 C etaF - s0) ∧
    (∀ i, ((min (finMin c2 hstd.one_le_c2 mg) (M - lossBound c2 s0 C etaF - s0) : ℝ) : EReal) ≤ nuG i - (s0 : EReal)) ∧
    (∀ i, (s0 : EReal) < nuG i) ∧ (s0 : EReal) < phiL0 ∧ 0 < M - lossBound c2 s0 C etaF - s0 ∧
    0 < denseExponentSeqMin c2 M s0 - C - σ - γ ∧ 0 < thresholdExponent c2 M s0 C σ - γ := by
  obtain ⟨hc2, hC, hσ0, hσ, hmg, hm1, hm2, hm3a, hm3b⟩ := hstd
  have hmgpos : 0 < finMin c2 hc2 mg := (Finset.lt_inf'_iff _).mpr fun q _ => hmg q
  have hNs := sub_lossBound_le_thresholdExponent c2 M s0 C σ etaF hC hσ
  have hp : 0 ≤ (c2 : ℝ) * |s0| := mul_nonneg (Nat.cast_nonneg c2) (abs_nonneg s0)
  have hap := abs_nonneg phi
  have has := abs_nonneg s0
  have hphile := le_abs_self phi
  have hs0le := le_abs_self s0
  have hL14 : (c2 : ℝ) * |s0| < M - lossBound c2 s0 C etaF := by nlinarith
  subst γ
  have hmin : min phi s0 = s0 := min_eq_right hsphi.le
  rw [hmin] at hG
  have hMs : 0 < M - lossBound c2 s0 C etaF - s0 := by linarith
  have hpos : 0 < min (finMin c2 hc2 mg) (M - lossBound c2 s0 C etaF - s0) := lt_min hmgpos hMs
  have hsub : ∀ i, ((min (finMin c2 hc2 mg) (M - lossBound c2 s0 C etaF - s0) : ℝ) : EReal) ≤ nuG i - (s0 : EReal) := by
    intro i
    refine le_trans (EReal.coe_le_coe_iff.mpr ?_) (ereal_sub_le (c := s0) (hG i))
    rw [le_sub_iff_add_le]
    exact le_min (by linarith [min_le_left (finMin c2 hc2 mg) (M - lossBound c2 s0 C etaF - s0)])
      (by linarith [min_le_right (finMin c2 hc2 mg) (M - lossBound c2 s0 C etaF - s0)])
  refine ⟨hL14, by rw [hs], hsphi, hpos, hsub, fun i => ?_,
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hsphi) hphiL0, hMs, by linarith, by linarith⟩
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ?_) (hG i)
  exact lt_min (by linarith) (by linarith)

theorem bounds_exponentEqPhiLtBaseField (c2 : ℕ) (M s0 C σ etaF phi tau rho0 : ℝ) (mg : Fin c2 → ℝ)
    (hstd : StandingArithmeticHypotheses c2 M s0 C σ etaF phi tau rho0 mg) (s phiL0 : EReal) (nuG : Fin c2 → EReal)
    (hs : s = phi) (hs0 : s0 = phi) (hL0 : (phi : EReal) < phiL0)
    (hG : ∀ i, ((min (min phi s0 + finMin c2 hstd.one_le_c2 mg) (M - lossBound c2 s0 C etaF) : ℝ) : EReal) ≤ nuG i)
    (γT : ℝ) (hγT : phi ≤ γT ∧ γT < phi + 1) (γ : ℝ) (hγ : γ = phi) :
    (c2 : ℝ) * |s0| < M - lossBound c2 s0 C etaF ∧ (s0 : EReal) ≤ s ∧ 0 ≤ γT - phi ∧ γT - phi < 1 ∧
    0 < min (finMin c2 hstd.one_le_c2 mg) (M - lossBound c2 s0 C etaF - phi) ∧
    (∀ i, ((min (finMin c2 hstd.one_le_c2 mg) (M - lossBound c2 s0 C etaF - phi) : ℝ) : EReal) ≤ nuG i - (phi : EReal)) ∧
    (∀ i, (phi : EReal) < nuG i) ∧ (phi : EReal) < phiL0 ∧ 0 < M - lossBound c2 s0 C etaF - phi ∧
    0 < denseExponentSeqMin c2 M s0 - C - σ - γ ∧ 0 < thresholdExponent c2 M s0 C σ - γ := by
  obtain ⟨hc2, hC, hσ0, hσ, hmg, hm1, hm2, hm3a, hm3b⟩ := hstd
  have hmgpos : 0 < finMin c2 hc2 mg := (Finset.lt_inf'_iff _).mpr fun q _ => hmg q
  have hNs := sub_lossBound_le_thresholdExponent c2 M s0 C σ etaF hC hσ
  have hp : 0 ≤ (c2 : ℝ) * |s0| := mul_nonneg (Nat.cast_nonneg c2) (abs_nonneg s0)
  have hap := abs_nonneg phi
  have has := abs_nonneg s0
  have hphile := le_abs_self phi
  have hs0le := le_abs_self s0
  have hL14 : (c2 : ℝ) * |s0| < M - lossBound c2 s0 C etaF := by nlinarith
  subst γ s0
  have hmin : min phi phi = phi := min_self phi
  rw [hmin] at hG
  have hMs : 0 < M - lossBound c2 phi C etaF - phi := by linarith
  have hpos : 0 < min (finMin c2 hc2 mg) (M - lossBound c2 phi C etaF - phi) := lt_min hmgpos hMs
  have hsub : ∀ i, ((min (finMin c2 hc2 mg) (M - lossBound c2 phi C etaF - phi) : ℝ) : EReal) ≤ nuG i - (phi : EReal) := by
    intro i
    refine le_trans (EReal.coe_le_coe_iff.mpr ?_) (ereal_sub_le (c := phi) (hG i))
    rw [le_sub_iff_add_le]
    exact le_min (by linarith [min_le_left (finMin c2 hc2 mg) (M - lossBound c2 phi C etaF - phi)])
      (by linarith [min_le_right (finMin c2 hc2 mg) (M - lossBound c2 phi C etaF - phi)])
  refine ⟨hL14, by rw [hs], by linarith, by linarith, hpos, hsub, fun i => ?_, hL0, hMs,
    by linarith, by linarith⟩
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ?_) (hG i)
  exact lt_min (by linarith) (by linarith)

theorem bounds_phiLtExponentAndPhiLtBaseField (c2 : ℕ) (M s0 C σ etaF phi tau rho0 : ℝ) (mg : Fin c2 → ℝ)
    (hstd : StandingArithmeticHypotheses c2 M s0 C σ etaF phi tau rho0 mg) (s phiL0 : EReal) (nuG : Fin c2 → EReal)
    (hlt : phi < s0) (hs : (s0 : EReal) ≤ s) (hL0 : (s0 : EReal) ≤ phiL0)
    (hG : ∀ i, ((min (min phi s0 + finMin c2 hstd.one_le_c2 mg) (M - lossBound c2 s0 C etaF) : ℝ) : EReal) ≤ nuG i)
    (e0 : ℝ) (he0 : e0 = min (s0 - phi) (min (finMin c2 hstd.one_le_c2 mg) 1))
    (γ : ℝ) (hγ : phi ≤ γ ∧ γ < phi + e0) :
    0 < e0 ∧ e0 ≤ 1 ∧ (c2 : ℝ) * |s0| < M - lossBound c2 s0 C etaF ∧
    (∀ i, ((phi + e0 : ℝ) : EReal) ≤ nuG i) ∧ (∀ i, (γ : EReal) < nuG i) ∧ 0 < s0 - γ ∧
    (γ : EReal) < phiL0 ∧ γ < M - lossBound c2 s0 C etaF ∧
    0 < denseExponentSeqMin c2 M s0 - C - σ - γ ∧ 0 < thresholdExponent c2 M s0 C σ - γ := by
  obtain ⟨hc2, hC, hσ0, hσ, hmg, hm1, hm2, hm3a, hm3b⟩ := hstd
  have hmgpos : 0 < finMin c2 hc2 mg := (Finset.lt_inf'_iff _).mpr fun q _ => hmg q
  have hNs := sub_lossBound_le_thresholdExponent c2 M s0 C σ etaF hC hσ
  have hp : 0 ≤ (c2 : ℝ) * |s0| := mul_nonneg (Nat.cast_nonneg c2) (abs_nonneg s0)
  have hap := abs_nonneg phi
  have has := abs_nonneg s0
  have hphile := le_abs_self phi
  have hs0le := le_abs_self s0
  have hL14 : (c2 : ℝ) * |s0| < M - lossBound c2 s0 C etaF := by nlinarith
  have hmin : min phi s0 = phi := min_eq_left hlt.le
  rw [hmin] at hG
  have he1 : e0 ≤ s0 - phi := by rw [he0]; exact min_le_left _ _
  have he2 : e0 ≤ finMin c2 hc2 mg := by rw [he0]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  have he3 : e0 ≤ 1 := by rw [he0]; exact le_trans (min_le_right _ _) (min_le_right _ _)
  have he0pos : 0 < e0 := by
    rw [he0]; exact lt_min (by linarith) (lt_min hmgpos one_pos)
  have hGe : ∀ i, ((phi + e0 : ℝ) : EReal) ≤ nuG i := fun i =>
    le_trans (EReal.coe_le_coe_iff.mpr (le_min (by linarith) (by linarith))) (hG i)
  refine ⟨he0pos, he3, hL14, hGe, fun i => lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hγ.2) (hGe i),
    by linarith, lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hL0, by linarith,
    by linarith, by linarith⟩

theorem exists_mem_dense_Ioc_ereal (Γ : AddSubgroup ℝ) (hΓ : Dense (Γ : Set ℝ)) (phi : ℝ) (m : EReal)
    (hm : (phi : EReal) < m) : ∃ s0 ∈ Γ, phi < s0 ∧ (s0 : EReal) ≤ m := by
  induction m using EReal.rec with
  | bot => exact absurd hm (not_lt.mpr bot_le)
  | top =>
    obtain ⟨s0, hs0, h1, -⟩ := hΓ.exists_between (lt_add_one phi)
    exact ⟨s0, hs0, h1, le_top⟩
  | coe m =>
    have hm' : phi < m := by exact_mod_cast hm
    obtain ⟨s0, hs0, h1, h2⟩ := hΓ.exists_between hm'
    exact ⟨s0, hs0, h1, EReal.coe_le_coe_iff.mpr h2.le⟩

end

end Foliation.Curves.Local.BoundedCase

import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SchwarzLemma

open NNReal MvPowerSeries

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem rescaleByTeichmuller_C {n : ℕ} (ρ : O) (c : WittVector p O) :
    rescaleByTeichmuller (n := n) ρ (C c) = C c := by
  ext m
  classical
  simp only [rescaleByTeichmuller, coeff_rescale, coeff_C]
  split_ifs with hm
  · subst hm; simp
  · simp

theorem apply_C {n : ℕ} (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (c : WittVector p O) : ψ (C c) = c := by
  rw [MvPowerSeries.c_eq_algebraMap, AlgHom.commutes]; rfl

theorem rescaleByTeichmuller_X {n : ℕ} (ρ : O) (i : Fin n) :
    rescaleByTeichmuller ρ (X i : MvPowerSeries (Fin n) (WittVector p O)) = C (WittVector.teichmuller p ρ) * X i := by
  ext m
  classical
  simp only [rescaleByTeichmuller, coeff_rescale, coeff_X, coeff_C_mul]
  split_ifs with hm
  · subst hm; simp [Finsupp.prod_single_index]
  · simp

noncomputable def compScale {n : ℕ} (ρ : O)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) :
    MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O :=
  { ψ.toRingHom.comp (rescaleByTeichmuller ρ) with
    commutes' := fun c => by
      show ψ (rescaleByTeichmuller ρ (algebraMap (WittVector p O) _ c)) = algebraMap (WittVector p O) (WittVector p O) c
      rw [← MvPowerSeries.c_eq_algebraMap, rescaleByTeichmuller_C, apply_C]; rfl }

theorem compScale_apply {n : ℕ} (ρ : O)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) (f) :
    compScale ρ ψ f = ψ (rescaleByTeichmuller ρ f) := rfl

theorem isOpenUnitBallPoint_compScale (V : PerfectCompleteValuation p O) {n : ℕ} (ρ : O) (β : Fin n → O)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : IsOpenUnitBallPoint V β ψ)
    (hlt : ∀ i, V.v (ρ * β i) < 1) : IsOpenUnitBallPoint V (fun i => ρ * β i) (compScale ρ ψ) := by
  refine ⟨hlt, fun i => ?_⟩
  rw [compScale_apply, rescaleByTeichmuller_X, map_mul, apply_C, hψ.2 i, map_mul]

noncomputable def divTeichmullerScale {n : ℕ} (t : O) (G : MvPowerSeries (Fin n) (WittVector p O)) :
    MvPowerSeries (Fin n) (WittVector p O) :=
  fun m => if m = 0 then 0 else (WittVector.teichmuller p t) ^ ((m.sum fun _ k => k) - 1) * coeff m G

theorem coeff_divTeichmullerScale {n : ℕ} (t : O) (G : MvPowerSeries (Fin n) (WittVector p O)) (m : Fin n →₀ ℕ) :
    coeff m (divTeichmullerScale t G) =
      if m = 0 then 0 else (WittVector.teichmuller p t) ^ ((m.sum fun _ k => k) - 1) * coeff m G :=
  rfl

theorem exists_rescaleByTeichmuller_eq_C_mul {n : ℕ} (t : O) (G : MvPowerSeries (Fin n) (WittVector p O))
    (hG : constantCoeff G = 0) :
    ∃ G' : MvPowerSeries (Fin n) (WittVector p O), rescaleByTeichmuller t G = C (WittVector.teichmuller p t) * G' := by
  classical
  refine ⟨divTeichmullerScale t G, MvPowerSeries.ext fun m => ?_⟩
  rw [rescaleByTeichmuller, coeff_rescale, coeff_C_mul, coeff_divTeichmullerScale]
  split_ifs with hm
  · subst hm; simp [coeff_zero_eq_constantCoeff_apply, hG]
  · have hprod : (m.prod fun _ k => WittVector.teichmuller p t ^ k) =
        WittVector.teichmuller p t ^ (m.sum fun _ k => k) := by
      unfold Finsupp.prod Finsupp.sum; exact Finset.prod_pow_eq_pow_sum _ _ _
    have hpos : 1 ≤ m.sum fun _ k => k := by
      obtain ⟨i, hi⟩ : ∃ i, i ∈ m.support := by
        by_contra h; push Not at h
        exact hm (Finsupp.support_eq_empty.mp (Finset.eq_empty_of_forall_notMem h))
      have h1 : 1 ≤ m i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
      exact h1.trans (Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi)
    rw [hprod, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hpos]

theorem apply_distinguishedPowerSeries {n : ℕ} (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) :
    ψ (distinguishedPowerSeries π₀ h) = (p : WittVector p O) - WittVector.teichmuller p π₀ * ψ h := by
  simp only [distinguishedPowerSeries, map_sub, map_mul, AlgHom.commutes]; rfl

theorem isDistinguished_apply_distinguishedPowerSeries (V : PerfectCompleteValuation p O) {n : ℕ} (hD : IsDistinguishedSubTeichmuller V)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) (hπ : V.v π₀ < 1) :
    IsDistinguished V (ψ (distinguishedPowerSeries π₀ h)) := by
  rw [apply_distinguishedPowerSeries]; exact hD _ _ hπ

theorem v_le_ballRadius (V : PerfectCompleteValuation p O) {n : ℕ} (ε : Fin n → O) (i : Fin n) : V.v (ε i) ≤ ballRadius V ε :=
  Finset.le_sup (f := fun i => V.v (ε i)) (Finset.mem_univ i)

theorem untiltNorm_le_ballRadius_of_constantCoeff_eq_zero (V : PerfectCompleteValuation p O) {n : ℕ} (hN : UntiltNormIsValuation V) (hE : ExistsBallPoint V n)
    (hU : BallPointUnique V n) (ξ : WittVector p O) (hξ : IsDistinguished V ξ) (β : Fin n → O)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : IsOpenUnitBallPoint V β ψ)
    (G : MvPowerSeries (Fin n) (WittVector p O)) (hG : constantCoeff G = 0) :
    untiltNorm V ξ (ψ G) ≤ ballRadius V β := by
  obtain ⟨hTm, hmul, -, -, -, hle1, -⟩ := hN ξ hξ
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx1, hx2⟩ := exists_between hcon
  have hx0 : 0 < x := lt_of_le_of_lt zero_le hx1
  have hx1' : x ≤ 1 := hx2.le.trans (hle1 _)
  obtain ⟨t, ht⟩ := V.exists_val x hx0 hx1'
  have hβ : ∀ i, V.v (β i) < x := fun i => lt_of_le_of_lt (v_le_ballRadius V β i) hx1
  have hdvd : ∀ i, t ∣ β i := fun i => V.dvd_of_le _ _ (by rw [ht]; exact (hβ i).le)
  choose γ hγ using hdvd
  have hγ1 : ∀ i, V.v (γ i) < 1 := by
    intro i
    by_contra hc; push Not at hc
    have := hβ i
    rw [hγ i, map_mul, ht] at this
    exact absurd this (not_lt.mpr (le_mul_of_one_le_right zero_le hc))
  obtain ⟨χ, hχ⟩ := hE γ hγ1
  have hball : IsOpenUnitBallPoint V (fun i => t * γ i) (compScale t χ) :=
    isOpenUnitBallPoint_compScale V t γ χ hχ (fun i => by rw [← hγ i]; exact hψ.1 i)
  have heq : ψ = compScale t χ := hU β ψ (compScale t χ) hψ (by
    have : (fun i => t * γ i) = β := funext fun i => (hγ i).symm
    rwa [this] at hball)
  obtain ⟨G', hG'⟩ := exists_rescaleByTeichmuller_eq_C_mul t G hG
  have : untiltNorm V ξ (ψ G) ≤ x := by
    rw [heq, compScale_apply, hG', map_mul, apply_C, hmul, hTm, ht]
    exact mul_le_of_le_one_right zero_le (hle1 _)
  exact absurd (this.trans_lt hx2) (lt_irrefl _)

theorem mul_ballRadius_le_ballRadius (V : PerfectCompleteValuation p O) {n : ℕ} (ρ : O) (hρ : 0 < V.v ρ) (ε β : Fin n → O)
    (hεβ : ∀ i, ε i = ρ * β i) : V.v ρ * ballRadius V β ≤ ballRadius V ε := by
  have : ballRadius V β ≤ ballRadius V ε / V.v ρ := Finset.sup_le fun i _ => by
    rw [le_div_iff₀ hρ, mul_comm, ← map_mul, ← hεβ i]; exact v_le_ballRadius V ε i
  rw [mul_comm]; exact (le_div_iff₀ hρ).mp this

theorem exists_ballPoint_untiltNorm_eq_mul (V : PerfectCompleteValuation p O) {n : ℕ} (hN : UntiltNormIsValuation V) (hD : IsDistinguishedSubTeichmuller V)
    (hE : ExistsBallPoint V n) (hU : BallPointUnique V n) (π₀ ρ a : O) (hπ : V.v π₀ < 1)
    (h f g k : MvPowerSeries (Fin n) (WittVector p O))
    (hW : g * algebraMap (WittVector p O) _ (WittVector.teichmuller p a) + k * rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h) =
      rescaleByTeichmuller ρ f)
    (ε : Fin n → O) (χ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hχ : IsOpenUnitBallPoint V ε χ)
    (hr : ballRadius V ε < V.v ρ) :
    ∃ (β : Fin n → O)
      (ψ' : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
      IsOpenUnitBallPoint V β ψ' ∧
      (∀ i, ε i = ρ * β i) ∧
      untiltNorm V (χ (distinguishedPowerSeries π₀ h)) (χ f) = untiltNorm V (χ (distinguishedPowerSeries π₀ h)) (ψ' g) * V.v a := by
  obtain ⟨hTm, hmul, -, -, -, -, hcong, -⟩ := hN _ (isDistinguished_apply_distinguishedPowerSeries V hD χ π₀ h hπ)
  have hε : ∀ i, V.v (ε i) < V.v ρ := fun i => lt_of_le_of_lt (v_le_ballRadius V ε i) hr
  have hdvd : ∀ i, ρ ∣ ε i := fun i => V.dvd_of_le _ _ (hε i).le
  choose β hβ using hdvd
  have hβ1 : ∀ i, V.v (β i) < 1 := by
    intro i
    by_contra hc; push Not at hc
    have := hε i
    rw [hβ i, map_mul] at this
    exact absurd this (not_lt.mpr (le_mul_of_one_le_right zero_le hc))
  obtain ⟨ψ', hψ'⟩ := hE β hβ1
  have hball : IsOpenUnitBallPoint V (fun i => ρ * β i) (compScale ρ ψ') :=
    isOpenUnitBallPoint_compScale V ρ β ψ' hψ' (fun i => by rw [← hβ i]; exact hχ.1 i)
  have heq : χ = compScale ρ ψ' := hU ε χ (compScale ρ ψ') hχ (by
    have : (fun i => ρ * β i) = ε := funext fun i => (hβ i).symm
    rwa [this] at hball)
  refine ⟨β, ψ', hψ', hβ, ?_⟩
  have hf : χ f = ψ' g * WittVector.teichmuller p a + ψ' k * χ (distinguishedPowerSeries π₀ h) := by
    rw [heq, compScale_apply, compScale_apply, ← hW, map_add, map_mul, map_mul,
      ← MvPowerSeries.c_eq_algebraMap, apply_C]
  rw [hcong (χ f) (ψ' g * WittVector.teichmuller p a) (by
    rw [hf, add_sub_cancel_left]; exact Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)), hmul, hTm]

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SchwarzLemma

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal MvPowerSeries Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SchwarzLemma

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem schwarzLemma_of_windowLemmaOpenBall (V : PerfectCompleteValuation p O) (n : ℕ) (hR : WindowLemmaOpenBall V n) (hN : UntiltNormIsValuation V)
    (h12 : UntiltNormSymmUltrametric V) (hB : UntiltDistLeMulRadius V n) (hD : IsDistinguishedSubTeichmuller V) (hE : ExistsBallPoint V n)
    (hU : BallPointUnique V n) : SchwarzLemma V n := by
  intro π₀ h f r s hπ hr0 hr1 hball ε ψ ψ₀ hψ hψ₀ hrad
  have dQ : IsDistinguished V (ψ (distinguishedPowerSeries π₀ h)) := isDistinguished_apply_distinguishedPowerSeries V hD ψ π₀ h hπ
  have dP : IsDistinguished V (ψ₀ (distinguishedPowerSeries π₀ h)) := isDistinguished_apply_distinguishedPowerSeries V hD ψ₀ π₀ h hπ
  obtain ⟨-, -, haddQ, -, -, -, -, -⟩ := hN _ dQ
  obtain ⟨-, -, -, -, hzeroP, -, hcongP, -⟩ := hN _ dP
  obtain ⟨ρ, hρ⟩ := V.exists_val r hr0 hr1
  have hρ0 : ρ ≠ 0 := by rintro rfl; rw [map_zero] at hρ; exact hr0.ne hρ
  have hball' : ∀ ε' ψ', IsOpenUnitBallPoint V ε' ψ' → ballRadius V ε' < r →
      untiltNorm V (ψ' (distinguishedPowerSeries π₀ h)) (ψ' f) ≤ min s 1 :=
    fun ε' ψ' h1 h2 => le_min (hball ε' ψ' h1 h2)
      ((hN _ (isDistinguished_apply_distinguishedPowerSeries V hD ψ' π₀ h hπ)).2.2.2.2.2.1 _)
  rcases (zero_le (a := min s 1)).eq_or_lt with hs0 | hs0
  · have := hball' ε ψ hψ hrad
    rw [← hs0] at this
    rw [le_zero_iff.mp this, zero_mul]; exact zero_le
  obtain ⟨a, ha⟩ := V.exists_val (min s 1) hs0 (min_le_right _ _)
  have ha0 : a ≠ 0 := by rintro rfl; rw [map_zero] at ha; exact hs0.ne ha
  have hmem := hR π₀ ρ h f a hπ ha0 hρ0
    (fun ε' ψ' h1 h2 => by rw [ha]; exact hball' ε' ψ' h1 (hρ ▸ h2))
  obtain ⟨g, k, hW⟩ := Ideal.mem_span_pair.mp hmem
  have hrad0 : ballRadius V (0 : Fin n → O) = 0 := by simp [ballRadius]
  obtain ⟨β, ψ', hψ', hβ, hQ⟩ := exists_ballPoint_untiltNorm_eq_mul V hN hD hE hU π₀ ρ a hπ h f g k hW ε ψ hψ (hρ ▸ hrad)
  obtain ⟨β₀, ψ₀', hψ₀', hβ₀, hP⟩ :=
    exists_ballPoint_untiltNorm_eq_mul V hN hD hE hU π₀ ρ a hπ h f g k hW 0 ψ₀ hψ₀ (by rw [hrad0, hρ]; exact hr0)
  have hG : constantCoeff (g - C (constantCoeff g)) = 0 := by simp
  have hsplit : ∀ χ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O,
      χ g = constantCoeff g + χ (g - C (constantCoeff g)) := by
    intro χ; rw [map_sub, apply_C]; ring
  have hβ₀r : ballRadius V β₀ ≤ 0 := by
    have := mul_ballRadius_le_ballRadius V ρ (hρ ▸ hr0) 0 β₀ hβ₀
    rw [hrad0, hρ] at this
    exact le_zero_iff.mpr ((mul_eq_zero.mp (le_zero_iff.mp this)).resolve_left hr0.ne')
  have hP0 := le_zero_iff.mp ((untiltNorm_le_ballRadius_of_constantCoeff_eq_zero V hN hE hU _ dP β₀ ψ₀' hψ₀' _ hG).trans hβ₀r)
  have hPg : untiltNorm V (ψ₀ (distinguishedPowerSeries π₀ h)) (ψ₀' g) = untiltNorm V (ψ₀ (distinguishedPowerSeries π₀ h)) (constantCoeff g) :=
    hcongP _ _ (by rw [hsplit ψ₀', add_sub_cancel_left]; exact hzeroP _ |>.mp hP0)
  have hQg : untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ' g) ≤
      max (untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (constantCoeff g)) (ballRadius V β) := by
    rw [hsplit ψ']
    exact (haddQ _ _).trans (max_le_max le_rfl (untiltNorm_le_ballRadius_of_constantCoeff_eq_zero V hN hE hU _ dQ β ψ' hψ' _ hG))
  have hg0 := (h12 _ _ dQ dP).2 (constantCoeff g)
  have hxi : untiltNorm V (ψ₀ (distinguishedPowerSeries π₀ h)) (ψ (distinguishedPowerSeries π₀ h)) ≤ ballRadius V ε := by
    rw [(h12 _ _ dQ dP).1]
    exact (hB π₀ h ε ψ ψ₀ hπ hψ hψ₀).trans (mul_le_of_le_one_left zero_le hπ.le)
  have hrβ : r * ballRadius V β ≤ ballRadius V ε := hρ ▸ mul_ballRadius_le_ballRadius V ρ (hρ ▸ hr0) ε β hβ
  rw [hQ, hP, ha, hPg]
  rcases le_max_iff.mp hQg with h1 | h1
  · rcases le_max_iff.mp (h1.trans hg0) with h2 | h2
    · exact le_max_of_le_left (mul_le_mul' (mul_le_mul' h2 le_rfl) le_rfl)
    · have := mul_le_mul' (mul_le_mul' (h2.trans hxi) (min_le_left s 1)) hr1
      rw [mul_one] at this
      exact le_max_of_le_right (this.trans_eq (mul_comm _ _))
  · have h3 := mul_le_mul' (mul_le_mul' h1 (min_le_left s 1)) (le_refl r)
    have h4 : ballRadius V β * s * r = s * (r * ballRadius V β) := by ring
    exact le_max_of_le_right (h3.trans (h4 ▸ mul_le_mul' (le_refl s) hrβ))

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

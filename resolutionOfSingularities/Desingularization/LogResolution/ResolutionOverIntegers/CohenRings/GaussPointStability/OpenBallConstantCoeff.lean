import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.BlowupChartRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SupGaussRestricted
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointExistence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesDistinguishedLocal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BallSupNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open scoped BigOperators NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallSupNorm
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.teichmuller_mem_span_teichmuller_of_le {a c : O} (h : V.v a ≤ V.v c) :
    WittVector.teichmuller p a ∈ Ideal.span {WittVector.teichmuller p c} := by
  obtain ⟨u, rfl⟩ := V.dvd_of_le a c h
  exact Ideal.mem_span_singleton.2 ⟨WittVector.teichmuller p u, by rw [map_mul]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.apply_sub_constantCoeff_mem_span_teichmuller_of_le {n : ℕ} {ε : Fin n → O}
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hψ : IsOpenUnitBallPoint V ε ψ)
    (c : O) (hc : ∀ i, V.v (ε i) ≤ V.v c) (g : MvPowerSeries (Fin n) (WittVector p O)) :
      ψ g - MvPowerSeries.constantCoeff g ∈ Ideal.span {WittVector.teichmuller p c} := by
    obtain ⟨q, hq⟩ := BallPointEvaluation.exists_eq_sum_X_pow_mul_of_coeff_eq_zero (g - algebraMap (WittVector p O) _ (MvPowerSeries.constantCoeff g)) 0
      (fun m hm => by
        have : m = 0 := Finsupp.ext fun i => by simpa using hm i
        subst this
        simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.algebraMap_apply])
    have e1 : ψ (g - algebraMap (WittVector p O) _ (MvPowerSeries.constantCoeff g)) =
        ψ g - MvPowerSeries.constantCoeff g := by
      rw [map_sub, AlgHom.commutes]; rfl
    rw [← e1, hq, map_sum]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [map_mul, map_pow, hψ.2 i, zero_add, pow_one]
    exact Ideal.mul_mem_right _ _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.teichmuller_mem_span_teichmuller_of_le V (hc i))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.exists_apply_sub_constantCoeff_mem_span_teichmuller {n : ℕ} {ε : Fin n → O}
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hψ : IsOpenUnitBallPoint V ε ψ) :
    ∃ c : O, V.v c < 1 ∧ ∀ g : MvPowerSeries (Fin n) (WittVector p O),
      ψ g - MvPowerSeries.constantCoeff g ∈ Ideal.span {WittVector.teichmuller p c} := by
  classical
  have key := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.apply_sub_constantCoeff_mem_span_teichmuller_of_le V hψ
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact ⟨0, by simp, key 0 fun i => isEmptyElim i⟩
  · obtain ⟨i₀, -, hi₀⟩ :=
      Finset.exists_max_image Finset.univ (fun i => V.v (ε i)) Finset.univ_nonempty
    exact ⟨ε i₀, hψ.1 i₀, key _ fun i => hi₀ i (Finset.mem_univ _)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.constantCoeff_teichmuller (a : O) : WittVector.constantCoeff (WittVector.teichmuller p a) = a := by
  simp [WittVector.constantCoeff, WittVector.teichmuller_coeff_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.constantCoeff_p_eq_zero : WittVector.constantCoeff (p : WittVector p O) = 0 := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_p_eq_zero

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.v_constantCoeff_apply_sub_lt_one {n : ℕ} {ε : Fin n → O}
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hψ : IsOpenUnitBallPoint V ε ψ)
    (g : MvPowerSeries (Fin n) (WittVector p O)) :
    V.v (WittVector.constantCoeff (ψ g - MvPowerSeries.constantCoeff g)) < 1 := by
  obtain ⟨c, hc, hg⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.exists_apply_sub_constantCoeff_mem_span_teichmuller V hψ
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (hg g)
  rw [hy, map_mul, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.constantCoeff_teichmuller, V.v.map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (V.le_one _)) hc

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.apply_eq_constantCoeff_of_isOpenUnitBallPoint_zero {n : ℕ}
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hψ : IsOpenUnitBallPoint V 0 ψ)
    (g : MvPowerSeries (Fin n) (WittVector p O)) : ψ g = MvPowerSeries.constantCoeff g := by
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.apply_sub_constantCoeff_mem_span_teichmuller_of_le V hψ 0 (fun i => by simp) g
  rw [WittVector.teichmuller_zero, Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot,
    sub_eq_zero] at this
  exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.v_add_lt_one_iff_of_lt_one {x y : O} (hx : V.v x < 1) : V.v (x + y) < 1 ↔ V.v y < 1 := by
  constructor
  · intro h
    have e : y = (x + y) + (-x) := by ring
    rw [e]
    exact lt_of_le_of_lt (V.v.map_add _ _) (max_lt h (by rwa [Valuation.map_neg]))
  · intro h
    exact lt_of_le_of_lt (V.v.map_add _ _) (max_lt hx h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.v_constantCoeff_mul_lt_one_of_isDistinguished {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (y : WittVector p O) :
    V.v (WittVector.constantCoeff (ξ * y)) < 1 := by
  obtain ⟨a, w, ha, -, rfl⟩ := hξ
  simp only [map_mul, map_add, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.constantCoeff_teichmuller, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.constantCoeff_p_eq_zero, zero_mul,
    add_zero, V.v.map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (V.le_one _)) ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.untiltNorm_lt_one_iff {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : WittVector p O) :
    untiltNorm V ξ x < 1 ↔ V.v (WittVector.constantCoeff x) < 1 := by
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  obtain ⟨a, w, ha, hw, hξe⟩ := hξ
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := hN.2.2.2.2.2.2.2.2.1 x
    have hmem := (hN.2.2.2.1 x c).1 hc.le
    obtain ⟨y, z, hyz⟩ := Ideal.mem_span_pair.1 hmem
    have e : WittVector.constantCoeff x =
        WittVector.constantCoeff y * c + WittVector.constantCoeff z * a := by
      rw [← hyz, hξe]
      simp only [map_add, map_mul, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.constantCoeff_teichmuller, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.constantCoeff_p_eq_zero, zero_mul,
        add_zero]
    rw [e]
    refine lt_of_le_of_lt (V.v.map_add _ _) (max_lt ?_ ?_)
    · rw [V.v.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (V.le_one _)) (hc ▸ hx)
    · rw [V.v.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (V.le_one _)) ha
  · intro hx
    obtain ⟨y, hy⟩ := PowerSeriesReductionMap.exists_eq_p_mul_of_constantCoeff_eq_zero (x - WittVector.teichmuller p (WittVector.constantCoeff x))
      (by rw [map_sub, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.constantCoeff_teichmuller, sub_self])
    obtain ⟨wi, hwi⟩ := hw.exists_right_inv
    have hp : (p : WittVector p O) = (ξ - WittVector.teichmuller p a) * wi := by
      rw [hξe, add_sub_cancel_left, mul_assoc, hwi, mul_one]
    set c := if V.v (WittVector.constantCoeff x) ≤ V.v a then a else WittVector.constantCoeff x
      with hcdef
    have hc1 : V.v c < 1 := by rw [hcdef]; split_ifs <;> assumption
    have hx1 : V.v (WittVector.constantCoeff x) ≤ V.v c := by
      rw [hcdef]; split_ifs with h <;> [exact h; exact le_rfl]
    have ha1 : V.v a ≤ V.v c := by
      rw [hcdef]; split_ifs with h <;> [exact le_rfl; exact (not_le.1 h).le]
    have hmem : x ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) := by
      have e : x = WittVector.teichmuller p (WittVector.constantCoeff x) +
          ((ξ - WittVector.teichmuller p a) * wi) * y := by
        rw [← hp, ← hy]; ring
      rw [e]
      have h1 : WittVector.teichmuller p (WittVector.constantCoeff x) ∈
          Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) :=
        Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
          (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.teichmuller_mem_span_teichmuller_of_le V hx1)
      have h2 : WittVector.teichmuller p a ∈
          Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) :=
        Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
          (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.teichmuller_mem_span_teichmuller_of_le V ha1)
      have h3 : ξ ∈ Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) :=
        Ideal.subset_span (by simp)
      exact Ideal.add_mem _ h1
        (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.sub_mem _ h3 h2)))
    exact lt_of_le_of_lt ((hN.2.2.2.1 x c).2 hmem) hc1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.untiltNorm_apply_lt_one_iff_of_isOpenUnitBallPoint {n : ℕ} {π₀ : O} (hπ : V.v π₀ < 1) {h : MvPowerSeries (Fin n) (WittVector p O)}
    {ε ε' : Fin n → O}
    {ψ ψ' : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hψ : IsOpenUnitBallPoint V ε ψ) (hψ' : IsOpenUnitBallPoint V ε' ψ')
    (g : MvPowerSeries (Fin n) (WittVector p O)) :
    untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ g) < 1 ↔ untiltNorm V (ψ' (distinguishedPowerSeries π₀ h)) (ψ' g) < 1 := by
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.untiltNorm_lt_one_iff V (OpenUnitBallEvaluation.isDistinguished_map_distinguishedPowerSeries V (isDistinguishedSubTeichmuller V) ψ π₀ h hπ),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.untiltNorm_lt_one_iff V (OpenUnitBallEvaluation.isDistinguished_map_distinguishedPowerSeries V (isDistinguishedSubTeichmuller V) ψ' π₀ h hπ)]
  have e1 : WittVector.constantCoeff (ψ g) =
      WittVector.constantCoeff (ψ g - MvPowerSeries.constantCoeff g) +
      WittVector.constantCoeff (MvPowerSeries.constantCoeff g) := by
    rw [← map_add, sub_add_cancel]
  have e2 : WittVector.constantCoeff (ψ' g) =
      WittVector.constantCoeff (ψ' g - MvPowerSeries.constantCoeff g) +
      WittVector.constantCoeff (MvPowerSeries.constantCoeff g) := by
    rw [← map_add, sub_add_cancel]
  rw [e1, e2, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.v_add_lt_one_iff_of_lt_one V (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.v_constantCoeff_apply_sub_lt_one V hψ g),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.v_add_lt_one_iff_of_lt_one V (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.v_constantCoeff_apply_sub_lt_one V hψ' g)]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.openBallSup {n : ℕ} (π₀ : O) (h g : MvPowerSeries (Fin n) (WittVector p O)) : ℝ :=
  sSup ((fun ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O =>
    (untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ g) : ℝ)) ''
    {ψ | ∃ ε, IsOpenUnitBallPoint V ε ψ})

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.openBallSup_mul {n : ℕ} (π₀ : O) (hπ : V.v π₀ < 1)
    (h g₁ g₂ : MvPowerSeries (Fin n) (WittVector p O)) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.openBallSup V π₀ h (g₁ * g₂) =
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.openBallSup V π₀ h g₁ * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.openBallSup V π₀ h g₂ := by
  set S := fun g : MvPowerSeries (Fin n) (WittVector p O) =>
    (fun ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O =>
      (untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ g) : ℝ)) ''
      {ψ | ∃ ε, IsOpenUnitBallPoint V ε ψ} with hS
  have hd : ∀ ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O,
      IsDistinguished V (ψ (distinguishedPowerSeries π₀ h)) := fun ψ =>
    OpenUnitBallEvaluation.isDistinguished_map_distinguishedPowerSeries V (isDistinguishedSubTeichmuller V) ψ π₀ h hπ
  have hne : ∀ g, (S g).Nonempty := fun g =>
    ⟨_, ⟨OpenUnitBallEvaluation.constantCoeffAlgHom n, ⟨0, OpenUnitBallEvaluation.isOpenUnitBallPoint_zero_constantCoeffAlgHom V n⟩, rfl⟩⟩
  have hbdd : ∀ g, BddAbove (S g) := fun g => ⟨1, by
    rintro _ ⟨ψ, -, rfl⟩
    exact_mod_cast (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ (hd ψ)).2.2.2.2.2.1 (ψ g)⟩
  have hnn : ∀ g, ∀ x ∈ S g, 0 ≤ x := by
    rintro g _ ⟨ψ, -, rfl⟩; exact NNReal.coe_nonneg _
  have hmul : ∀ ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O,
      untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ (g₁ * g₂)) =
      untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ g₁) * untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ g₂) := fun ψ => by
    rw [map_mul]; exact (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ (hd ψ)).2.1 _ _
  show sSup (S (g₁ * g₂)) = sSup (S g₁) * sSup (S g₂)
  apply le_antisymm
  · refine csSup_le (hne _) ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    simp only [hmul, NNReal.coe_mul]
    exact mul_le_mul (le_csSup (hbdd g₁) ⟨ψ, hψ, rfl⟩) (le_csSup (hbdd g₂) ⟨ψ, hψ, rfl⟩)
      (NNReal.coe_nonneg _) (le_trans (hnn g₁ _ ⟨ψ, hψ, rfl⟩) (le_csSup (hbdd g₁) ⟨ψ, hψ, rfl⟩))
  · refine sSup_mul_sSup_le (hne g₁) (hne g₂) (hnn g₁) (hnn g₂) (hbdd g₂) ?_
    rintro _ ⟨ψ₁, ⟨ε₁, h₁⟩, rfl⟩ _ ⟨ψ₂, ⟨ε₂, h₂⟩, rfl⟩
    have hs0 : 0 ≤ sSup (S (g₁ * g₂)) :=
      le_trans (hnn _ _ ⟨ψ₁, ⟨ε₁, h₁⟩, rfl⟩) (le_csSup (hbdd _) ⟨ψ₁, ⟨ε₁, h₁⟩, rfl⟩)
    set r : ℝ≥0 := max (max (ballRadius V ε₁) (ballRadius V ε₂)) (1 / 2) with hr
    have hr1 : r < 1 :=
      max_lt (max_lt (OpenUnitBallEvaluation.ballRadius_lt_one V h₁.1) (OpenUnitBallEvaluation.ballRadius_lt_one V h₂.1)) (by norm_num)
    have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    obtain ⟨ρ, hρ⟩ := V.exists_val r hr0 hr1.le
    have hρ0 : ρ ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hρ; exact hr0.ne' hρ.symm
    have hρ1 : V.v ρ < 1 := hρ ▸ hr1
    have hsg := fun f => (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.supEqGaussNorm V n π₀ ρ h f hπ hρ0 hρ1).1
    set G := fun f : MvPowerSeries (Fin n) (WittVector p O) =>
      gaussNorm V (rescaleByTeichmuller ρ (distinguishedPowerSeries π₀ h)) (rescaleByTeichmuller ρ f) with hG
    have hx : untiltNorm V (ψ₁ (distinguishedPowerSeries π₀ h)) (ψ₁ g₁) ≤ G g₁ :=
      (hsg g₁).1 ⟨(ε₁, ψ₁), ⟨h₁, hρ ▸ le_trans (le_max_left _ _) (le_max_left _ _)⟩, rfl⟩
    have hy : untiltNorm V (ψ₂ (distinguishedPowerSeries π₀ h)) (ψ₂ g₂) ≤ G g₂ :=
      (hsg g₂).1 ⟨(ε₂, ψ₂), ⟨h₂, hρ ▸ le_trans (le_max_right _ _) (le_max_left _ _)⟩, rfl⟩
    have hm : G (g₁ * g₂) = G g₁ * G g₂ := by
      simp only [hG, map_mul]
      exact Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.gaussNormMultiplicative V n π₀ ρ h _ _ hπ hρ0 hρ1
        (SupNormGaussNormComparison.isRestricted_rescaleByTeichmuller V ρ hρ1 g₁) (SupNormGaussNormComparison.isRestricted_rescaleByTeichmuller V ρ hρ1 g₂)
    have hle : G (g₁ * g₂) ≤ Real.toNNReal (sSup (S (g₁ * g₂))) := by
      refine (hsg (g₁ * g₂)).2 ?_
      rintro _ ⟨εψ, ⟨hb, -⟩, rfl⟩
      rw [Real.le_toNNReal_iff_coe_le hs0]
      exact le_csSup (hbdd _) ⟨εψ.2, ⟨εψ.1, hb⟩, rfl⟩
    have := mul_le_mul' hx hy
    rw [← hm] at this
    have h3 := le_trans this hle
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hs0] at h3
    exact h3

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint

import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.BallJacobianProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallLemma
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.TeichmullerSpanLifting
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 

open NNReal MvPowerSeries Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation 

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.TeichmullerSpanLifting.teichmuller_sub_mem_span_of_map_sub_mem_span {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    {n : ℕ}
    (E : Fin n → MvPowerSeries (Fin n) (WittVector p O)) {m s : ℝ≥0}
    (hm : untiltNorm V ξ (jacobianDet E) = m)
    (hsm : s < m) (hm1 : m ≤ 1) (ε' ε'' : Fin n → O)
    (ψ' ψ'' : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ' : IsOpenUnitBallPoint V ε' ψ') (hψ'' : IsOpenUnitBallPoint V ε'' ψ'') (hv' : ∀ k, V.v (ε' k) ≤ s)
    (hv'' : ∀ k, V.v (ε'' k) ≤ s) (hagree : ∀ i, ψ'' (E i) - ψ' (E i) ∈ Ideal.span {ξ}) :
    ∀ k, WittVector.teichmuller p (ε'' k) - WittVector.teichmuller p (ε' k) ∈ Ideal.span {ξ} := by
  classical
  obtain ⟨d, hd⟩ : ∃ d : Fin n → WittVector p O,
      d = fun k => WittVector.teichmuller p (ε'' k) - WittVector.teichmuller p (ε' k) :=
    ⟨_, rfl⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ≥0, δ = Finset.univ.sup fun k => untiltNorm V ξ (d k) := ⟨_, rfl⟩
  have hdδ : ∀ k, untiltNorm V ξ (d k) ≤ δ := fun k => by
    rw [hδdef]; exact Finset.le_sup (f := fun k => untiltNorm V ξ (d k)) (Finset.mem_univ k)
  have hm0 : 0 < m := lt_of_le_of_lt zero_le hsm
  have hst : s < 1 := lt_of_lt_of_le hsm hm1
  have hLd : ∀ i, untiltNorm V ξ ((linearPartMatrix E).mulVec d i) ≤ s * δ := by
    intro i
    have h1 := untiltNorm_sub_sub_linearPart_le hN hξ ψ'' ψ' (s := s) (δ := δ) hst
      (fun k => by rw [hψ''.2 k, untiltNorm_teichmuller hN hξ]; exact hv'' k)
      (fun k => by rw [hψ'.2 k, untiltNorm_teichmuller hN hξ]; exact hv' k)
      (fun k => by rw [hψ''.2 k, hψ'.2 k]; have := hdδ k; rw [hd] at this; exact this) (E i)
    simp only [hψ''.2, hψ'.2] at h1
    have e : untiltNorm V ξ ((linearPartMatrix E).mulVec d i) = untiltNorm V ξ (ψ'' (E i) - ψ' (E i) -
        ∑ k, coeff (Finsupp.single k 1) (E i) *
          (WittVector.teichmuller p (ε'' k) - WittVector.teichmuller p (ε' k))) := by
      rw [← untiltNorm_neg hN hξ ((linearPartMatrix E).mulVec d i)]
      apply untiltNorm_eq_of_sub_mem_span hN hξ
      have := (Ideal.span {ξ}).neg_mem (hagree i)
      convert this using 1
      simp only [hd, linearPartMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply]
      ring
    rw [e]; exact h1
  have hadj : ∀ k, jacobianDet E * d k =
      (Matrix.adjugate (linearPartMatrix E)).mulVec ((linearPartMatrix E).mulVec d) k := by
    intro k
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul, jacobianDet_eq_det_linearPartMatrix]
  have hmd : ∀ k, untiltNorm V ξ (d k) ≤ s * δ / m := by
    intro k
    rw [le_div_iff₀ hm0, mul_comm, ← hm, ← untiltNorm_mul hN hξ, hadj k]
    show untiltNorm V ξ (∑ j, Matrix.adjugate (linearPartMatrix E) k j * (linearPartMatrix E).mulVec d j) ≤ _
    refine untiltNorm_sum_le hN hξ _ _ _ fun j _ => ?_
    have := untiltNorm_mul_le hN hξ (untiltNorm_le_one hN hξ (Matrix.adjugate (linearPartMatrix E) k j)) (hLd j)
    rwa [one_mul] at this
  have hδ0 : δ = 0 := by
    by_contra h0
    have hpos : 0 < δ := pos_iff_ne_zero.2 h0
    have h2 : (Finset.univ.sup fun k => untiltNorm V ξ (d k)) ≤ s * δ / m :=
      Finset.sup_le fun k _ => hmd k
    rw [← hδdef, le_div_iff₀ hm0, mul_comm s δ] at h2
    exact absurd (le_of_mul_le_mul_left h2 hpos) (not_le.2 hsm)
  intro k
  rw [← untiltNorm_eq_zero_iff hN hξ]
  have := hdδ k
  rw [hδ0, hd] at this
  exact le_antisymm this zero_le

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.TeichmullerSpanLifting

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal MvPowerSeries Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.TeichmullerSpanLifting

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.existsUniqueBallPreimage_of_untiltNormIsValuation (V : PerfectCompleteValuation p O) (n : ℕ) (hS : SharpSurjectiveOfAlgClosed V) (hE : ExistsBallPoint V n)
    (hN : UntiltNormIsValuation V) (h12 : UntiltNormSymmUltrametric V) (hB : UntiltDistLeMulRadius V n) (hD : IsDistinguishedSubTeichmuller V) (hDU : IsUnitOfDistinguishedDvd V)
    (hA : WittIsAdicComplete V) : ExistsUniqueBallPreimage V n := by
  classical
  intro hAC π₀ π₀' h h' u E hπ hπ' hE0 hu hsub ε ψ hψ hr
  obtain ⟨ε', ψ', hψ', hv', hspan, hres'⟩ :=
    existsBallPointOfDistLtJacobianSq_of_sharpSurjective V n hS hE hN h12 hB hD hDU hA hAC π₀ π₀' h h' u E hπ hπ' hE0 hu hsub ε ψ hψ hr
  refine ⟨ε', ψ', hψ', hv', hspan, hres', ?_⟩
  intro ε'' ψ'' hψ'' hr'' _ hres''
  obtain ⟨ξ, hξdef⟩ : ∃ ξ : WittVector p O, ξ = ψ (distinguishedPowerSeries π₀ h) := ⟨_, rfl⟩
  obtain ⟨ξ₀, hξ₀def⟩ : ∃ ξ₀ : WittVector p O, ξ₀ = constantCoeff (distinguishedPowerSeries π₀ h) := ⟨_, rfl⟩
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ≥0, m = untiltNorm V ξ₀ (jacobianDet E) := ⟨_, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ≥0, r = ballRadius V ε := ⟨_, rfl⟩
  rw [← hξdef]
  rw [← hξdef] at hres' hres''
  rw [← hξ₀def, ← hmdef, ← hrdef] at hr hv'
  rw [← hξ₀def, ← hmdef] at hr''
  have hξ : IsDistinguished V ξ := by rw [hξdef, map_distinguishedPowerSeries]; exact hD π₀ _ hπ
  have hξ₀ : IsDistinguished V ξ₀ := by rw [hξ₀def, ← constantCoeffAlgHom_apply, map_distinguishedPowerSeries]; exact hD π₀ _ hπ
  have hd : untiltNorm V ξ ξ₀ ≤ V.v π₀ * r := by
    rw [hξdef, hξ₀def, hrdef]; exact hB π₀ h ε ψ (constantCoeffAlgHom n) hπ hψ (isOpenUnitBallPoint_constantCoeffAlgHom V n)
  have hm1 : m ≤ 1 := by rw [hmdef]; exact untiltNorm_le_one hN hξ₀ _
  have hmm : m ^ 2 ≤ m := by rw [sq]; exact mul_le_of_le_one_left zero_le hm1
  have hm0 : 0 < m := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ m) with h0 | h0
    · rw [← h0] at hr; exact absurd hr (by simp)
    · exact h0
  have hdm : untiltNorm V ξ ξ₀ < m :=
    lt_of_le_of_lt (hd.trans (mul_le_of_le_one_left zero_le (V.le_one π₀)))
      (lt_of_lt_of_le hr hmm)
  obtain ⟨hsym, hle⟩ := h12 ξ ξ₀ hξ hξ₀
  obtain ⟨-, hle'⟩ := h12 ξ₀ ξ hξ₀ hξ
  have hmξ : untiltNorm V ξ (jacobianDet E) = m := by
    apply le_antisymm
    · refine (hle _).trans (max_le hmdef.ge ?_); rw [hsym]; exact hdm.le
    · by_contra hlt
      push Not at hlt
      have := hle' (jacobianDet E)
      rw [← hmdef] at this
      rcases le_max_iff.1 this with h1 | h1
      · exact absurd h1 (not_le.2 hlt)
      · exact absurd h1 (not_le.2 hdm)
  have hrad' : ballRadius V ε' < m := by
    have h2 : ballRadius V ε' * m < m * m := lt_of_le_of_lt hv' (by rw [← sq]; exact hr)
    exact lt_of_mul_lt_mul_right h2 zero_le
  have hle_rad : ∀ (η : Fin n → O) k, V.v (η k) ≤ ballRadius V η := fun η k =>
    Finset.le_sup (f := fun i => V.v (η i)) (Finset.mem_univ k)
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.TeichmullerSpanLifting.teichmuller_sub_mem_span_of_map_sub_mem_span hN hξ E (s := max (ballRadius V ε') (ballRadius V ε'')) hmξ (max_lt hrad' hr'') hm1
    ε' ε'' ψ' ψ'' hψ' hψ''
    (fun k => (hle_rad ε' k).trans (le_max_left _ _))
    (fun k => (hle_rad ε'' k).trans (le_max_right _ _))
    (fun i => by
      have := Ideal.sub_mem _ (hres'' i) (hres' i)
      convert this using 1; ring)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

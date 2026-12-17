import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallTransportProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallTransportPropertiesSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallLemma
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.NewtonImprovement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormEstimates
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallPointUniqueness
section

open NNReal MvPowerSeries

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallPointUniqueness.eq_of_jacobianDet_norm_lt {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ)
    {n : ℕ}
    (E : Fin n → MvPowerSeries (Fin n) (WittVector p O)) {m s : ℝ≥0}
    (hm : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E) = m)
    (hsm : s < m) (hm1 : m ≤ 1) (ε' ε'' : Fin n → O)
    (ψ' ψ'' : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε' ψ') (hψ'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε'' ψ'') (hv' : ∀ k, V.v (ε' k) ≤ s)
    (hv'' : ∀ k, V.v (ε'' k) ≤ s) (hagree : ∀ i, ψ'' (E i) - ψ' (E i) ∈ Ideal.span {ξ}) :
    ∀ k, WittVector.teichmuller p (ε'' k) - WittVector.teichmuller p (ε' k) ∈ Ideal.span {ξ} := by
  classical
  obtain ⟨d, hd⟩ : ∃ d : Fin n → WittVector p O,
      d = fun k => WittVector.teichmuller p (ε'' k) - WittVector.teichmuller p (ε' k) :=
    ⟨_, rfl⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ≥0, δ = Finset.univ.sup fun k => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (d k) := ⟨_, rfl⟩
  have hdδ : ∀ k, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (d k) ≤ δ := fun k => by
    rw [hδdef]; exact Finset.le_sup (f := fun k => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (d k)) (Finset.mem_univ k)
  have hm0 : 0 < m := lt_of_le_of_lt zero_le hsm
  have hst : s < 1 := lt_of_lt_of_le hsm hm1
  have hLd : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.linearPartMatrix E).mulVec d i) ≤ s * δ := by
    intro i
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.untiltNorm_sub_sub_linearPart_le hN hξ ψ'' ψ' (s := s) (δ := δ) hst
      (fun k => by rw [hψ''.2 k, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.untiltNorm_teichmuller hN hξ]; exact hv'' k)
      (fun k => by rw [hψ'.2 k, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.untiltNorm_teichmuller hN hξ]; exact hv' k)
      (fun k => by rw [hψ''.2 k, hψ'.2 k]; have := hdδ k; rw [hd] at this; exact this) (E i)
    simp only [hψ''.2, hψ'.2] at h1
    have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.linearPartMatrix E).mulVec d i) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (ψ'' (E i) - ψ' (E i) -
        ∑ k, coeff (Finsupp.single k 1) (E i) *
          (WittVector.teichmuller p (ε'' k) - WittVector.teichmuller p (ε' k))) := by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.untiltNorm_neg hN hξ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.linearPartMatrix E).mulVec d i)]
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.untiltNorm_eq_of_sub_mem_span hN hξ
      have := (Ideal.span {ξ}).neg_mem (hagree i)
      convert this using 1
      simp only [hd, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.linearPartMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply]
      ring
    rw [e]; exact h1
  have hadj : ∀ k, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E * d k =
      (Matrix.adjugate (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.linearPartMatrix E)).mulVec ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.linearPartMatrix E).mulVec d) k := by
    intro k
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.jacobianDet_eq_det_linearPartMatrix]
  have hmd : ∀ k, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (d k) ≤ s * δ / m := by
    intro k
    rw [le_div_iff₀ hm0, mul_comm, ← hm, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.untiltNorm_mul hN hξ, hadj k]
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (∑ j, Matrix.adjugate (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.linearPartMatrix E) k j * (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.linearPartMatrix E).mulVec d j) ≤ _
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.untiltNorm_sum_le hN hξ _ _ _ fun j _ => ?_
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.untiltNorm_mul_le hN hξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.untiltNorm_le_one hN hξ (Matrix.adjugate (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.linearPartMatrix E) k j)) (hLd j)
    rwa [one_mul] at this
  have hδ0 : δ = 0 := by
    by_contra h0
    have hpos : 0 < δ := pos_iff_ne_zero.2 h0
    have h2 : (Finset.univ.sup fun k => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (d k)) ≤ s * δ / m :=
      Finset.sup_le fun k _ => hmd k
    rw [← hδdef, le_div_iff₀ hm0, mul_comm s δ] at h2
    exact absurd (le_of_mul_le_mul_left h2 hpos) (not_le.2 hsm)
  intro k
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.untiltNorm_eq_zero_iff hN hξ]
  have := hdδ k
  rw [hδ0, hd] at this
  exact le_antisymm this zero_le

end

section

open NNReal MvPowerSeries

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballPointTransport_of_axioms (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (n : ℕ) (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SharpSurjectiveOfAlgClosed V) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ExistsBallPoint V n)
    (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) (h12 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormSymmUltrametric V) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltDistLeMulRadius V n) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguishedSubTeichmuller V) (hDU : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsUnitOfDistinguishedDvd V)
    (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.WittIsAdicComplete V) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallPointTransport V n := by
  classical
  intro hAC π₀ π₀' h h' u E hπ hπ' hE0 hu hsub ε ψ hψ hr
  obtain ⟨ε', ψ', hψ', hv', hspan, hres'⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.existsBallPointOfDistLtJacobianSq_of_sharpSurjective V n hS hE hN h12 hB hD hDU hA hAC π₀ π₀' h h' u E hπ hπ' hE0 hu hsub ε ψ hψ hr
  refine ⟨ε', ψ', hψ', hv', hspan, hres', ?_⟩
  intro ε'' ψ'' hψ'' hr'' _ hres''
  obtain ⟨ξ, hξdef⟩ : ∃ ξ : WittVector p O, ξ = ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h) := ⟨_, rfl⟩
  obtain ⟨ξ₀, hξ₀def⟩ : ∃ ξ₀ : WittVector p O, ξ₀ = constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries π₀ h) := ⟨_, rfl⟩
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ≥0, m = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E) := ⟨_, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ≥0, r = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε := ⟨_, rfl⟩
  rw [← hξdef]
  rw [← hξdef] at hres' hres''
  rw [← hξ₀def, ← hmdef, ← hrdef] at hr hv'
  rw [← hξ₀def, ← hmdef] at hr''
  have hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ := by rw [hξdef, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.map_distinguishedPowerSeries]; exact hD π₀ _ hπ
  have hξ₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ₀ := by rw [hξ₀def, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.constantCoeffAlgHom_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.map_distinguishedPowerSeries]; exact hD π₀ _ hπ
  have hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ ξ₀ ≤ V.v π₀ * r := by
    rw [hξdef, hξ₀def, hrdef]; exact hB π₀ h ε ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.constantCoeffAlgHom n) hπ hψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.isOpenUnitBallPoint_constantCoeffAlgHom V n)
  have hm1 : m ≤ 1 := by rw [hmdef]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.untiltNorm_le_one hN hξ₀ _
  have hmm : m ^ 2 ≤ m := by rw [sq]; exact mul_le_of_le_one_left zero_le hm1
  have hm0 : 0 < m := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ m) with h0 | h0
    · rw [← h0] at hr; exact absurd hr (by simp)
    · exact h0
  have hdm : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ ξ₀ < m :=
    lt_of_le_of_lt (hd.trans (mul_le_of_le_one_left zero_le (V.le_one π₀)))
      (lt_of_lt_of_le hr hmm)
  obtain ⟨hsym, hle⟩ := h12 ξ ξ₀ hξ hξ₀
  obtain ⟨-, hle'⟩ := h12 ξ₀ ξ hξ₀ hξ
  have hmξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E) = m := by
    apply le_antisymm
    · refine (hle _).trans (max_le hmdef.ge ?_); rw [hsym]; exact hdm.le
    · by_contra hlt
      push Not at hlt
      have := hle' (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E)
      rw [← hmdef] at this
      rcases le_max_iff.1 this with h1 | h1
      · exact absurd h1 (not_le.2 hlt)
      · exact absurd h1 (not_le.2 hdm)
  have hrad' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε' < m := by
    have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε' * m < m * m := lt_of_le_of_lt hv' (by rw [← sq]; exact hr)
    exact lt_of_mul_lt_mul_right h2 zero_le
  have hle_rad : ∀ (η : Fin n → O) k, V.v (η k) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V η := fun η k =>
    Finset.le_sup (f := fun i => V.v (η i)) (Finset.mem_univ k)
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallPointUniqueness.eq_of_jacobianDet_norm_lt hN hξ E (s := max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε') (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε'')) hmξ (max_lt hrad' hr'') hm1
    ε' ε'' ψ' ψ'' hψ' hψ''
    (fun k => (hle_rad ε' k).trans (le_max_left _ _))
    (fun k => (hle_rad ε'' k).trans (le_max_right _ _))
    (fun i => by
      have := Ideal.sub_mem _ (hres'' i) (hres' i)
      convert this using 1; ring)

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallPointUniqueness

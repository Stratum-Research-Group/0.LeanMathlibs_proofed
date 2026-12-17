import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormEstimates
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation

open NNReal MvPowerSeries

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def linearPartMatrix {n : ℕ} (E : Fin n → MvPowerSeries (Fin n) (WittVector p O)) :
    Matrix (Fin n) (Fin n) (WittVector p O) :=
  Matrix.of fun i k => coeff (Finsupp.single k 1) (E i)

theorem jacobianDet_eq_det_linearPartMatrix {n : ℕ} (E : Fin n → MvPowerSeries (Fin n) (WittVector p O)) :
    jacobianDet E = (linearPartMatrix E).det := rfl

theorem mem_span_of_mul_mem_span_of_untiltNorm_pos {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    {d x : WittVector p O}
    (hd : 0 < untiltNorm V ξ d) (h : d * x ∈ Ideal.span {ξ}) : x ∈ Ideal.span {ξ} := by
  rw [← untiltNorm_eq_zero_iff hN hξ] at h ⊢
  rw [untiltNorm_mul hN hξ] at h
  exact (mul_eq_zero.1 h).resolve_left hd.ne'

theorem exists_newton_improvement {V : PerfectCompleteValuation p O} (hN : UntiltNormIsValuation V) {ξ : WittVector p O} (hξ : IsDistinguished V ξ)
    {n : ℕ}
    (hS : SharpSurjective V) (hE : ExistsBallPoint V n) (E : Fin n → MvPowerSeries (Fin n) (WittVector p O))
    {m S ρ : ℝ≥0} (hm : untiltNorm V ξ (jacobianDet E) = m) (hm0 : 0 < m) (hρ : ρ ≤ m)
    (hS1 : max S (ρ / m) < 1) (c : Fin n → WittVector p O) (ε' : Fin n → O)
    (ψ' : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ' : IsOpenUnitBallPoint V ε' ψ') (hε' : ∀ k, V.v (ε' k) ≤ S)
    (hres : ∀ i, untiltNorm V ξ (c i - ψ' (E i)) ≤ ρ) :
    ∃ (ε'' : Fin n → O)
      (ψ'' : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
      IsOpenUnitBallPoint V ε'' ψ'' ∧
      (∀ k, V.v (ε'' k) ≤ max S (ρ / m)) ∧
      (∀ k, untiltNorm V ξ (WittVector.teichmuller p (ε'' k) - WittVector.teichmuller p (ε' k))
        ≤ ρ / m) ∧
      ∀ i, untiltNorm V ξ (c i - ψ'' (E i)) ≤ max S (ρ / m) * (ρ / m) := by
  classical
  obtain ⟨L, hL⟩ : ∃ L, L = linearPartMatrix E := ⟨_, rfl⟩
  obtain ⟨res, hresdef⟩ : ∃ res : Fin n → WittVector p O,
      res = fun i => c i - ψ' (E i) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin n → WittVector p O,
      b = (Matrix.adjugate L).mulVec res := ⟨_, rfl⟩
  have hbρ : ∀ k, untiltNorm V ξ (b k) ≤ ρ := by
    intro k
    rw [hb]
    show untiltNorm V ξ (∑ j, Matrix.adjugate L k j * res j) ≤ ρ
    refine untiltNorm_sum_le hN hξ _ _ _ fun j _ => ?_
    have := untiltNorm_mul_le hN hξ (untiltNorm_le_one hN hξ (Matrix.adjugate L k j)) (hres j)
    rw [one_mul] at this
    rw [hresdef]; exact this
  have hdiv := (hN ξ hξ).2.2.2.2.2.2.2.1
  choose q hq using fun k => hdiv (b k) (jacobianDet E) (by rw [hm]; exact (hbρ k).trans hρ)
  have hqn : ∀ k, untiltNorm V ξ (q k) ≤ ρ / m := by
    intro k
    rw [le_div_iff₀ hm0]
    have h1 := untiltNorm_eq_of_sub_mem_span hN hξ (hq k)
    rw [untiltNorm_mul hN hξ, hm] at h1
    rw [mul_comm, ← h1]; exact hbρ k
  choose ε'' hε'' using fun k => hS ξ hξ (WittVector.teichmuller p (ε' k) + q k)
  have hdiff : ∀ k, WittVector.teichmuller p (ε'' k) - WittVector.teichmuller p (ε' k) - q k
      ∈ Ideal.span {ξ} := by
    intro k
    have := (Ideal.span {ξ}).neg_mem (hε'' k)
    convert this using 1; ring
  have hv'' : ∀ k, V.v (ε'' k) ≤ max S (ρ / m) := by
    intro k
    rw [← untiltNorm_teichmuller hN hξ (ε'' k), ← untiltNorm_eq_of_sub_mem_span hN hξ (hε'' k)]
    exact (untiltNorm_add_le_max hN hξ _ _).trans (max_le_max (by rw [untiltNorm_teichmuller hN hξ]; exact hε' k) (hqn k))
  obtain ⟨ψ'', hψ''⟩ := hE ε'' (fun k => lt_of_le_of_lt (hv'' k) hS1)
  have hδ : ∀ k, untiltNorm V ξ (WittVector.teichmuller p (ε'' k) - WittVector.teichmuller p (ε' k))
      ≤ ρ / m := by
    intro k; rw [untiltNorm_eq_of_sub_mem_span hN hξ (hdiff k)]; exact hqn k
  refine ⟨ε'', ψ'', hψ'', hv'', hδ, fun i => ?_⟩
  have hlin := untiltNorm_sub_sub_linearPart_le hN hξ ψ'' ψ' (s := max S (ρ / m)) (δ := ρ / m) hS1
    (fun k => by rw [hψ''.2 k, untiltNorm_teichmuller hN hξ]; exact hv'' k)
    (fun k => by rw [hψ'.2 k, untiltNorm_teichmuller hN hξ]; exact (hε' k).trans (le_max_left _ _))
    (fun k => by rw [hψ''.2 k, hψ'.2 k]; exact hδ k) (E i)
  simp only [hψ''.2, hψ'.2] at hlin
  have hLb : L.mulVec b i = jacobianDet E * res i := by
    rw [hb, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul, jacobianDet_eq_det_linearPartMatrix, hL]
  have hkey : jacobianDet E * (res i - ∑ k, L i k * q k) ∈ Ideal.span {ξ} := by
    have e : jacobianDet E * (res i - ∑ k, L i k * q k) = ∑ k, L i k * (b k - jacobianDet E * q k) := by
      rw [mul_sub, ← hLb, Finset.mul_sum]
      simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e]; exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hq k)
  have hResidualEq : res i - ∑ k, L i k *
      (WittVector.teichmuller p (ε'' k) - WittVector.teichmuller p (ε' k)) ∈ Ideal.span {ξ} := by
    have e : res i - ∑ k, L i k *
        (WittVector.teichmuller p (ε'' k) - WittVector.teichmuller p (ε' k)) =
        (res i - ∑ k, L i k * q k) -
        ∑ k, L i k * (WittVector.teichmuller p (ε'' k) - WittVector.teichmuller p (ε' k) - q k) := by
      simp only [mul_sub, Finset.sum_sub_distrib]; ring
    rw [e]
    exact Ideal.sub_mem _ (mem_span_of_mul_mem_span_of_untiltNorm_pos hN hξ (by rw [hm]; exact hm0) hkey)
      (Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hdiff k))
  have hc : (c i - ψ'' (E i)) - -(ψ'' (E i) - ψ' (E i) -
      ∑ k, coeff (Finsupp.single k 1) (E i) *
        (WittVector.teichmuller p (ε'' k) - WittVector.teichmuller p (ε' k))) =
      res i - ∑ k, L i k *
        (WittVector.teichmuller p (ε'' k) - WittVector.teichmuller p (ε' k)) := by
    simp only [hresdef, hL, linearPartMatrix, Matrix.of_apply]; ring
  rw [untiltNorm_eq_of_sub_mem_span hN hξ (show _ ∈ Ideal.span {ξ} by rw [hc]; exact hResidualEq), untiltNorm_neg hN hξ]
  exact hlin

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation

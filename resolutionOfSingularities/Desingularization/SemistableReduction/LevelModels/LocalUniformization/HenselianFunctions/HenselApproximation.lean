import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.JacobianAndRescaling
open MvPolynomial
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MultivariateHensel

variable {A C : Type*} [CommRing A] [CommRing C] [Algebra A C] {m : ℕ}

theorem exists_aeval_add_eq_add_sum_pderiv (J : Ideal C) (y δ : Fin m → C) (hδ : ∀ i, δ i ∈ J) (G : MvPolynomial (Fin m) A) :
    ∃ n : Fin m → C, (∀ j, n j ∈ J) ∧
      aeval (y + δ) G = aeval y G + ∑ j, (aeval y (pderiv j G) + n j) * δ j := by
  induction G using MvPolynomial.induction_on with
  | C a => exact ⟨0, fun _ => J.zero_mem, by simp⟩
  | add p q hp hq =>
    obtain ⟨n, hn, e⟩ := hp
    obtain ⟨n', hn', e'⟩ := hq
    refine ⟨n + n', fun j => J.add_mem (hn j) (hn' j), ?_⟩
    rw [map_add, map_add, e, e', add_add_add_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_add, Pi.add_apply]; ring
  | mul_X p k hp =>
    obtain ⟨n, hn, e⟩ := hp
    refine ⟨fun j => n j * y k + (aeval y (pderiv j p) + n j) * δ k,
      fun j => J.add_mem (J.mul_mem_right _ (hn j)) (J.mul_mem_left _ (hδ k)), ?_⟩
    have h1 : ∀ j, (aeval y (pderiv j (p * X k)) + (n j * y k + (aeval y (pderiv j p) + n j) * δ k)) * δ j
        = (aeval y (pderiv j p) + n j) * δ j * (y k + δ k) + (if k = j then aeval y p * δ j else 0) := by
      intro j
      rw [pderiv_mul, pderiv_X]
      by_cases h : k = j
      · subst h; simp; ring
      · simp [h]; ring
    simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      ← Finset.sum_mul]
    rw [map_mul, map_mul, e, aeval_X, aeval_X, Pi.add_apply]; ring

theorem aeval_add_sub_sub_sum_pderiv_mem_mul (J : Ideal C) (y δ : Fin m → C) (hδ : ∀ i, δ i ∈ J) (G : MvPolynomial (Fin m) A) :
    aeval (y + δ) G - aeval y G - ∑ j, aeval y (pderiv j G) * δ j ∈ J * J := by
  obtain ⟨n, hn, e⟩ := exists_aeval_add_eq_add_sum_pderiv J y δ hδ G
  have : aeval (y + δ) G - aeval y G - ∑ j, aeval y (pderiv j G) * δ j = ∑ j, n j * δ j := by
    rw [e]; simp only [add_mul, Finset.sum_add_distrib]; ring
  rw [this]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_mul (hn j) (hδ j)

theorem aeval_sub_aeval_mem_of_sub_mem (J : Ideal C) (y y' : Fin m → C) (h : ∀ i, y' i - y i ∈ J)
    (G : MvPolynomial (Fin m) A) : aeval y' G - aeval y G ∈ J := by
  obtain ⟨n, -, e⟩ := exists_aeval_add_eq_add_sum_pderiv J y (y' - y) h G
  rw [add_sub_cancel] at e
  rw [e, add_sub_cancel_left]
  exact Ideal.sum_mem _ fun j _ => J.mul_mem_left _ (h j)

theorem det_sub_det_mem (J : Ideal C) (M M' : Matrix (Fin m) (Fin m) C) (h : ∀ i j, M' i j - M i j ∈ J) :
    M'.det - M.det ∈ J := by
  rw [← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  exact Ideal.Quotient.eq.2 (h i j)

theorem det_jacobian_sub_det_mem (J : Ideal C) (G : Fin m → MvPolynomial (Fin m) A) (y y' : Fin m → C)
    (h : ∀ i, y' i - y i ∈ J) : (jacobian G y').det - (jacobian G y).det ∈ J :=
  det_sub_det_mem J _ _ fun _ _ => aeval_sub_aeval_mem_of_sub_mem J y y' h _

theorem exists_aeval_mem_pow_add_two_of_mem_pow_succ (I : Ideal C) (G : Fin m → MvPolynomial (Fin m) A) (c : C) (hc : IsUnit c)
    (y : Fin m → C) (hd : (jacobian G y).det - c ∈ I) (n : ℕ) (hy : ∀ i, aeval y (G i) ∈ I ^ (n + 1)) :
    ∃ y' : Fin m → C, (∀ i, aeval y' (G i) ∈ I ^ (n + 2)) ∧ ∀ i, y' i - y i ∈ I ^ (n + 1) := by
  obtain ⟨u, hu⟩ := hc.exists_left_inv
  set g : Fin m → C := fun i => aeval y (G i) with hg
  set δ : Fin m → C := (-u) • (jacobian G y).adjugate.mulVec g with hδ
  have hδI : ∀ i, δ i ∈ I ^ (n + 1) := fun i => by
    simp only [hδ, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    exact Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hy j))
  have hJ : (jacobian G y).mulVec δ = (-u * (jacobian G y).det) • g := by
    rw [hδ, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul]
  refine ⟨y + δ, fun i => ?_, fun i => by simpa using hδI i⟩
  have h1 := aeval_add_sub_sub_sum_pderiv_mem_mul _ y δ hδI (G i)
  have h2 : ∑ j, aeval y (pderiv j (G i)) * δ j = (-u * (jacobian G y).det) * g i := by
    have := congrFun hJ i
    simpa [Matrix.mulVec, dotProduct, jacobian] using this
  rw [h2] at h1
  have h3 : I ^ (n + 1) * I ^ (n + 1) ≤ I ^ (n + 2) := by
    rw [← pow_add]; exact Ideal.pow_le_pow_right (by omega)
  have h4 : g i * (-u * ((jacobian G y).det - c)) ∈ I ^ (n + 2) := by
    rw [pow_succ]; exact Ideal.mul_mem_mul (hy i) (I.mul_mem_left _ hd)
  have := add_mem (h3 h1) h4
  convert this using 1
  simp only [hg]
  linear_combination (-(aeval y (G i))) * hu

theorem exists_seq_aeval_mem_pow_succ (I : Ideal C) (G : Fin m → MvPolynomial (Fin m) A) (c : C) (hc : IsUnit c)
    (y₀ : Fin m → C) (hd : (jacobian G y₀).det - c ∈ I) (hy : ∀ i, aeval y₀ (G i) ∈ I) :
    ∃ y : ℕ → Fin m → C, ∀ n, (∀ i, aeval (y n) (G i) ∈ I ^ (n + 1)) ∧ (∀ i, y n i - y₀ i ∈ I) ∧
      ∀ i, y (n + 1) i - y n i ∈ I ^ (n + 1) := by
  have step : ∀ n (y : Fin m → C), ∃ y' : Fin m → C,
      ((∀ i, aeval y (G i) ∈ I ^ (n + 1)) ∧ ∀ i, y i - y₀ i ∈ I) →
      ((∀ i, aeval y' (G i) ∈ I ^ (n + 2)) ∧ ∀ i, y' i - y₀ i ∈ I) ∧ ∀ i, y' i - y i ∈ I ^ (n + 1) := by
    intro n y
    by_cases h : (∀ i, aeval y (G i) ∈ I ^ (n + 1)) ∧ ∀ i, y i - y₀ i ∈ I
    · have hd' : (jacobian G y).det - c ∈ I := by
        have := add_mem (det_jacobian_sub_det_mem I G y₀ y h.2) hd
        simpa using this
      obtain ⟨y', h1, h2⟩ := exists_aeval_mem_pow_add_two_of_mem_pow_succ I G c hc y hd' n h.1
      refine ⟨y', fun _ => ⟨⟨h1, fun i => ?_⟩, h2⟩⟩
      have := add_mem (Ideal.pow_le_self (Nat.succ_ne_zero n) (h2 i)) (h.2 i)
      simpa using this
    · exact ⟨y, fun h' => absurd h' h⟩
  choose f hf using step
  let y : ℕ → Fin m → C := fun n => Nat.rec y₀ f n
  have H : ∀ n, (∀ i, aeval (y n) (G i) ∈ I ^ (n + 1)) ∧ ∀ i, y n i - y₀ i ∈ I := by
    intro n
    induction n with
    | zero => exact ⟨by simpa [y] using hy, by simp [y]⟩
    | succ n ih => exact (hf n (y n) ih).1
  exact ⟨y, fun n => ⟨(H n).1, (H n).2, (hf n (y n) (H n)).2⟩⟩

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MultivariateHensel

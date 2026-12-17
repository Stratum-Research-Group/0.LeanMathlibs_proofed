import Desingularization.SemistableReduction.WeightedGaussCompletion.HenselFactorization
open Polynomial Filter Topology
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K]

theorem norm_eval_le_one {G : K[X]} (hG : CoeffNormLe G 1) {r : K} (hr : ‖r‖ ≤ 1) : ‖G.eval r‖ ≤ 1 := by
  rw [eval_eq_sum_range]
  exact norm_sum_le_of_norm_le _ _ zero_le_one fun i _ => by
    rw [norm_mul, norm_pow]; exact mul_le_one₀ (hG i) (by positivity) (pow_le_one₀ (norm_nonneg _) hr)

theorem residue_eval {G : K[X]} (hG : CoeffNormLe G 1) {r : K} (hr : ‖r‖ ≤ 1) :
    residue (G.eval r) = (residuePolynomial G).eval (residue r) := by
  have hle : (residuePolynomial G).natDegree < G.natDegree + 1 := by
    have : (residuePolynomial G).natDegree ≤ G.natDegree := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro n hn; rw [coeff_residuePolynomial, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hn), residue_zero]
    omega
  rw [eval_eq_sum_range, eval_eq_sum_range' hle, residue_sum _ _ fun i _ => by
    rw [norm_mul, norm_pow]; exact mul_le_one₀ (hG i) (by positivity) (pow_le_one₀ (norm_nonneg _) hr)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [residue_mul (hG i) (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hr), residue_pow hr, coeff_residuePolynomial]

theorem norm_root_le_one {G : K[X]} (hm : G.Monic) (hG : CoeffNormLe G 1) {r : K} (h0 : G.eval r = 0) :
    ‖r‖ ≤ 1 := by
  by_contra hr
  push_neg at hr
  set n := G.natDegree
  have hsplit : G.eval r = r ^ n + ∑ i ∈ Finset.range n, G.coeff i * r ^ i := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul, add_comm]
  have hlt : ‖∑ i ∈ Finset.range n, G.coeff i * r ^ i‖ < ‖r ^ n‖ := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · rw [hn, Finset.sum_range_zero, norm_zero, pow_zero, norm_one]; exact one_pos
    obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (Finset.range n)
      (fun i => ‖G.coeff i * r ^ i‖) ⟨0, Finset.mem_range.2 hn⟩
    refine lt_of_le_of_lt (norm_sum_le_of_norm_le _ _ (norm_nonneg _) hmax) ?_
    rw [norm_mul, norm_pow, norm_pow]
    calc ‖G.coeff i₀‖ * ‖r‖ ^ i₀ ≤ 1 * ‖r‖ ^ i₀ := mul_le_mul_of_nonneg_right (hG i₀) (by positivity)
      _ < ‖r‖ ^ n := by rw [one_mul]; exact pow_lt_pow_right₀ hr (Finset.mem_range.1 hi₀)
  have : ‖G.eval r‖ = ‖r ^ n‖ := by
    rw [hsplit, add_comm]; exact IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne |>.trans
      (max_eq_right hlt.le)
  rw [h0, norm_zero, norm_pow] at this
  exact absurd this.symm (pow_ne_zero _ (by linarith))

noncomputable def polynomialOfCoeffs (z : ℕ → K) (n : ℕ) : K[X] := ∑ i ∈ Finset.range n, C (z i) * X ^ i

theorem coeff_polynomialOfCoeffs (z : ℕ → K) (n i : ℕ) : (polynomialOfCoeffs z n).coeff i = if i < n then z i else 0 := by
  unfold polynomialOfCoeffs
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  split_ifs with hi
  · rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb])
      (fun h => absurd (Finset.mem_range.2 hi) h)]; simp
  · exact Finset.sum_eq_zero fun b hb => by
      have : i ≠ b := by intro h; subst h; exact hi (Finset.mem_range.1 hb)
      simp [this]

theorem degree_polynomialOfCoeffs_lt (z : ℕ → K) (n : ℕ) : (polynomialOfCoeffs z n).degree < n := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm; rw [coeff_polynomialOfCoeffs, if_neg (by exact_mod_cast (not_lt.2 hm))]

theorem exists_lift_residuePolynomial (S : Subfield K) (P : (Desingularization.NonarchimedeanAnalysis.NormResidueField K)[X]) (hP : ∀ i, P.coeff i ∈ residueSubfield S) :
    ∃ F : K[X], CoeffsMem S F ∧ CoeffNormLe F 1 ∧ residuePolynomial F = P ∧ F.degree < (P.natDegree + 1 : ℕ) := by
  choose z hz using hP
  refine ⟨polynomialOfCoeffs (fun i => z i) (P.natDegree + 1), fun i => ?_, fun i => ?_, ?_, degree_polynomialOfCoeffs_lt _ _⟩
  · rw [coeff_polynomialOfCoeffs]; split_ifs; exacts [(hz i).1, S.zero_mem]
  · rw [coeff_polynomialOfCoeffs]; split_ifs; exacts [(hz i).2.1, by simp]
  · ext i; rw [coeff_residuePolynomial, coeff_polynomialOfCoeffs]; split_ifs with hi
    · exact (hz i).2.2
    · rw [residue_zero, coeff_eq_zero_of_natDegree_lt (by omega)]

theorem exists_monic_lift_residuePolynomial (S : Subfield K) (P : (Desingularization.NonarchimedeanAnalysis.NormResidueField K)[X]) (hP : ∀ i, P.coeff i ∈ residueSubfield S)
    (hm : P.Monic) : ∃ F : K[X], F.Monic ∧ F.natDegree = P.natDegree ∧ CoeffsMem S F ∧ CoeffNormLe F 1 ∧ residuePolynomial F = P := by
  choose z hz using hP
  set n := P.natDegree
  have hdl : (polynomialOfCoeffs (fun i => z i) n).degree < ((X : K[X]) ^ n).degree := by
    rw [degree_X_pow]; exact degree_polynomialOfCoeffs_lt _ _
  have hmon : (X ^ n + polynomialOfCoeffs (fun i => z i) n).Monic := (monic_X_pow n).add_of_left hdl
  have hcoeff : ∀ i, (X ^ n + polynomialOfCoeffs (fun i => z i) n : K[X]).coeff i =
      if i < n then z i else if i = n then 1 else 0 := fun i => by
    rw [coeff_add, coeff_X_pow, coeff_polynomialOfCoeffs]
    split_ifs <;> first | omega | simp
  refine ⟨_, hmon, ?_, fun i => ?_, fun i => ?_, ?_⟩
  · rw [natDegree_add_eq_left_of_degree_lt hdl, natDegree_X_pow]
  · rw [hcoeff]; split_ifs; exacts [(hz i).1, S.one_mem, S.zero_mem]
  · rw [hcoeff]; split_ifs; exacts [(hz i).2.1, by simp, by simp]
  · ext i; rw [coeff_residuePolynomial, hcoeff]; split_ifs with h1 h2
    · exact (hz i).2.2
    · subst h2; rw [residue_one, hm.coeff_natDegree]
    · rw [residue_zero, coeff_eq_zero_of_natDegree_lt (by omega)]

theorem eval_mem_of_coeffsMem {H : Subfield K} {G : K[X]} (hG : CoeffsMem H G) {t : K} (ht : t ∈ H) : G.eval t ∈ H := by
  rw [eval_eq_sum_range]; exact H.sum_mem fun i _ => H.mul_mem (hG i) (H.pow_mem ht i)

theorem exists_root_near_of_simple_residue_root [CompleteSpace K] (H : Subfield K) (hH : IsClosed (H : Set K)) {G : K[X]}
    (hm : G.Monic) (hGH : CoeffsMem H G) (hG : CoeffNormLe G 1) {t : K} (ht : t ∈ H) (ht1 : ‖t‖ ≤ 1)
    (h0 : ‖G.eval t‖ < 1) (h1 : ‖(derivative G).eval t‖ = 1) :
    ∃ r ∈ H, G.eval r = 0 ∧ ‖r - t‖ < 1 := by
  set μ₀ : K[X] := X - C t with hμ₀
  have hμm : μ₀.Monic := monic_X_sub_C t
  have hμH : CoeffsMem H μ₀ := fun i => by
    rw [hμ₀, coeff_sub, coeff_X, coeff_C]
    split_ifs <;> first | omega | simp [H.one_mem, H.zero_mem, H.neg_mem ht]
  have hμ1 : CoeffNormLe μ₀ 1 := fun i => by
    rw [hμ₀, coeff_sub, coeff_X, coeff_C]
    split_ifs <;> first | omega | simp [ht1]
  have hdeg1 : μ₀.degree = 1 := degree_X_sub_C t
  set ν₀ := G /ₘ μ₀ with hν₀
  have hGe : G = ν₀ * μ₀ + C (G.eval t) := by
    have := modByMonic_add_div G μ₀
    rw [modByMonic_X_sub_C_eq_C_eval] at this
    linear_combination -this
  have hCd : (C (G.eval t)).degree < μ₀.degree := by
    rw [hdeg1]; exact lt_of_le_of_lt degree_C_le (by exact_mod_cast Nat.zero_lt_one)
  obtain ⟨hνs, -⟩ := coeffNormLe_quotient_and_remainder hμm hμ1 hGe hCd zero_le_one hG
  have hνH : CoeffsMem H ν₀ := coeffsMem_divByMonic hGH hμH hμm
  have hν0 : ν₀ ≠ 0 := by
    intro hz
    rw [hz, zero_mul, zero_add] at hGe
    have : G.eval t = 1 := by
      have hlc := hm.leadingCoeff
      rw [hGe, leadingCoeff_C] at hlc
      exact hlc
    rw [this, norm_one] at h0; exact lt_irrefl _ h0
  have hdegMN : (C (G.eval t)).degree < (ν₀ * μ₀).degree := by
    rw [degree_mul, hdeg1]
    refine lt_of_le_of_lt degree_C_le ?_
    have : (0 : WithBot ℕ) ≤ ν₀.degree := zero_le_degree_iff.2 hν0
    calc (0 : WithBot ℕ) < 1 := by exact_mod_cast Nat.zero_lt_one
      _ ≤ ν₀.degree + 1 := le_add_of_nonneg_left this
  have hνm : ν₀.Monic := by
    have hlc := hm.leadingCoeff
    rw [hGe, add_comm, leadingCoeff_add_of_degree_lt hdegMN, leadingCoeff_mul, hμm.leadingCoeff,
      mul_one] at hlc
    exact hlc
  have hdeg : G.natDegree = μ₀.natDegree + ν₀.natDegree := by
    rw [hGe, add_comm, natDegree_add_eq_right_of_degree_lt hdegMN, natDegree_mul hν0 hμm.ne_zero,
      add_comm]
  have hder : (derivative G).eval t = ν₀.eval t := by
    rw [hGe]; simp [derivative_mul, hμ₀]
  set c := ν₀.eval t
  have hc : ‖c‖ = 1 := by rw [← hder]; exact h1
  have hc0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hc; exact zero_ne_one hc
  have hcH : c ∈ H := eval_mem_of_coeffsMem hνH ht
  set Q := ν₀ /ₘ μ₀
  have hνe : ν₀ = Q * μ₀ + C c := by
    have := modByMonic_add_div ν₀ μ₀
    rw [modByMonic_X_sub_C_eq_C_eval] at this
    linear_combination -this
  have hCd' : (C c).degree < μ₀.degree := by
    rw [hdeg1]; exact lt_of_le_of_lt degree_C_le (by exact_mod_cast Nat.zero_lt_one)
  obtain ⟨hQs, -⟩ := coeffNormLe_quotient_and_remainder hμm hμ1 hνe hCd' zero_le_one hνs
  have hCoeffsMem : CoeffsMem H Q := coeffsMem_divByMonic hνH hμH hμm
  have hab : -(C c⁻¹ * Q) * μ₀ + C c⁻¹ * ν₀ - 1 = 0 := by
    rw [hνe, show -(C c⁻¹ * Q) * μ₀ + C c⁻¹ * (Q * μ₀ + C c) - 1 = C (c⁻¹ * c) - 1 by rw [C_mul]; ring,
      inv_mul_cancel₀ hc0, C_1, sub_self]
  have ha : CoeffNormLe (-(C c⁻¹ * Q)) 1 := coeffNormLe_neg (by
    have := coeffNormLe_C_mul c⁻¹ hQs; rwa [norm_inv, hc, inv_one, one_mul] at this)
  have hb : CoeffNormLe (C c⁻¹) 1 := fun i => by
    rw [coeff_C]; split_ifs
    · rw [norm_inv, hc, inv_one]
    · simp
  have haH : CoeffsMem H (-(C c⁻¹ * Q)) := fun i => by
    rw [coeff_neg, coeff_C_mul]; exact H.neg_mem (H.mul_mem (H.inv_mem hcH) (hCoeffsMem i))
  have hbH : CoeffsMem H (C c⁻¹) := fun i => by
    rw [coeff_C]; split_ifs; exacts [H.inv_mem hcH, H.zero_mem]
  have he : ∀ i, ‖(G - μ₀ * ν₀).coeff i‖ < 1 := fun i => by
    rw [show G - μ₀ * ν₀ = C (G.eval t) by linear_combination hGe, coeff_C]
    split_ifs
    · exact h0
    · simp
  have hr : ∀ i, ‖(-(C c⁻¹ * Q) * μ₀ + C c⁻¹ * ν₀ - 1).coeff i‖ < 1 := fun i => by
    rw [hab]; simp
  obtain ⟨μ, ν, hμm', -, hμd, -, hμH', -, hμc, -, hGμν⟩ :=
    exists_monic_factors_of_residue_coprime H hH hm hμm hνm hdeg hGH hμH hνH haH hbH hμ1 hνs ha hb he hr
  rw [hμ₀, natDegree_X_sub_C] at hμd
  have hμ1' : μ.coeff 1 = 1 := by rw [← hμd]; exact hμm'.coeff_natDegree
  have hμr : μ.eval (-(μ.coeff 0)) = 0 := by
    rw [eval_eq_sum_range, hμd, Finset.sum_range_succ, Finset.sum_range_one, hμ1']; ring
  refine ⟨-(μ.coeff 0), H.neg_mem (hμH' 0), by rw [hGμν, eval_mul, hμr, zero_mul], ?_⟩
  have := hμc 0
  rw [coeff_sub, hμ₀, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, sub_neg_eq_add] at this
  rw [show -μ.coeff 0 - t = -(μ.coeff 0 + t) by ring, norm_neg]; exact this

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

import Desingularization.SemistableReduction.TaylorPolydiscs.IntegralCompositionalInverse
import Desingularization.CompleteValuedFields.EvalTsum
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.NewtonIteration

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_multiset_prod_le_pow {ι : Type*} (b : ι → P) {ρ : ℝ} (hρ : 0 ≤ ρ) (hb : ∀ i, ‖b i‖ ≤ ρ)
    (s : Multiset ι) : ‖(s.map b).prod‖ ≤ ρ ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons i s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, norm_mul, pow_succ']
    exact mul_le_mul (hb i) ih (norm_nonneg _) hρ

lemma norm_multiset_prod_sub_le {ι : Type*} (a b : ι → P) {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ)
    (ha : ∀ i, ‖a i‖ ≤ ρ) (hb : ∀ i, ‖b i‖ ≤ ρ) (hab : ∀ i, ‖a i - b i‖ ≤ δ) (s : Multiset ι) :
    ‖(s.map a).prod - (s.map b).prod‖ ≤ ρ ^ (Multiset.card s - 1) * δ := by
  induction s using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero, Multiset.prod_zero, sub_self, norm_zero]; positivity
  | cons i s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.card_cons, Nat.add_sub_cancel]
    have e : a i * (s.map a).prod - b i * (s.map b).prod =
        a i * ((s.map a).prod - (s.map b).prod) + (a i - b i) * (s.map b).prod := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      rcases Nat.eq_zero_or_pos (Multiset.card s) with h0 | h0
      · rw [Multiset.card_eq_zero.1 h0]; simp; positivity
      · calc ‖a i‖ * ‖(s.map a).prod - (s.map b).prod‖ ≤ ρ * (ρ ^ (Multiset.card s - 1) * δ) :=
              mul_le_mul (ha i) ih (norm_nonneg _) hρ
          _ = ρ ^ Multiset.card s * δ := by
              rw [← mul_assoc, ← pow_succ']; congr 2; omega
    · rw [norm_mul, mul_comm]
      exact mul_le_mul (norm_multiset_prod_le_pow b hρ hb s) (hab i) (norm_nonneg _) (pow_nonneg hρ _)

lemma norm_monomial_sub_le {σ : Type} {z z' : σ → P} {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ)
    (hz : ∀ i, ‖z i‖ ≤ ρ) (hz' : ∀ i, ‖z' i‖ ≤ ρ) (hd : ∀ i, ‖z i - z' i‖ ≤ δ) (I : σ →₀ ℕ) :
    ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval z I - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval z' I‖ ≤ ρ ^ (I.degree - 1) * δ := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, finsupp_prod_pow_eq_multiset_prod, finsupp_prod_pow_eq_multiset_prod, ← card_toMultiset_eq_degree]
  exact norm_multiset_prod_sub_le z z' hρ hδ hz hz' hd _

theorem eq_of_evalAt_eq_of_norm_lt {j : ℕ} [CompleteSpace P] (f : Fin j → MvPowerSeries (Fin j) P)
    (hint : ∀ m I, ‖coeff I (f m)‖ ≤ 1) (h0 : ∀ m, constantCoeff (f m) = 0)
    (hlin : Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin f ≠ 0) (z z' : Fin j → P) (hz : ‖z‖ < ‖Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin f‖)
    (hz' : ‖z'‖ < ‖Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin f‖) (heq : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum z (f m) = Desingularization.NonarchimedeanAnalysis.evalTsum z' (f m)) : z = z' := by
  let A : Matrix (Fin j) (Fin j) P := Matrix.of fun a b => coeff (Finsupp.single b 1) (f a)
  have hdet : Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin f = A.det := rfl
  have hAint : ∀ i j, ‖A i j‖ ≤ 1 := fun i j => hint i _
  obtain ⟨γ, hγdef⟩ : ∃ γ, ‖A.det‖ = γ := ⟨_, rfl⟩
  rw [hdet, hγdef] at hz hz'
  have hγ1 : γ ≤ 1 := hγdef ▸ norm_det_le_one A hAint
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, max ‖z‖ ‖z'‖ = ρ := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := hρdef ▸ le_max_of_le_left (norm_nonneg _)
  have hργ : ρ < γ := hρdef ▸ max_lt hz hz'
  have hzρ : ∀ i, ‖z i‖ ≤ ρ := fun i => (norm_le_pi_norm z i).trans (hρdef ▸ le_max_left _ _)
  have hz'ρ : ∀ i, ‖z' i‖ ≤ ρ := fun i => (norm_le_pi_norm z' i).trans (hρdef ▸ le_max_right _ _)
  have hz1 : ∀ i, ‖z i‖ < 1 := fun i => lt_of_le_of_lt (hzρ i) (hργ.trans_le hγ1)
  have hz'1 : ∀ i, ‖z' i‖ < 1 := fun i => lt_of_le_of_lt (hz'ρ i) (hργ.trans_le hγ1)
  obtain ⟨d, hd⟩ : ∃ d, z - z' = d := ⟨_, rfl⟩
  have hdi : ∀ i, d i = z i - z' i := fun i => by rw [← hd, Pi.sub_apply]
  obtain ⟨δ, hδdef⟩ : ∃ δ, ‖d‖ = δ := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := hδdef ▸ norm_nonneg _
  have hdδ : ∀ i, ‖z i - z' i‖ ≤ δ := fun i => by rw [← hdi, ← hδdef]; exact norm_le_pi_norm d i
  have hu : ∀ m, ‖(A.mulVec d) m‖ ≤ ρ * δ := by
    intro m
    have hbdd : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f m) := ⟨1, hint m⟩
    have hT : HasSum (fun I => coeff I (f m) * (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval z I - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval z' I)) 0 := by
      have := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hz1 hbdd).hasSum.sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hz'1 hbdd).hasSum
      simp only [← mul_sub] at this
      rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq z (f m), ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq z' (f m), heq m, sub_self] at this
      exact this
    have hL : HasSum (fun I => ∑ l, if I = Finsupp.single l 1 then A m l * d l else 0)
        (∑ l, A m l * d l) := hasSum_sum fun l _ => hasSum_ite_eq _ _
    have hmv : (A.mulVec d) m = ∑ l, A m l * d l := rfl
    have hTL := hT.sub hL
    rw [zero_sub] at hTL
    rw [hmv, ← norm_neg, ← hTL.tsum_eq]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg hρ0 hδ0) fun I => ?_
    by_cases h1 : ∃ l, I = Finsupp.single l 1
    · obtain ⟨l, rfl⟩ := h1
      rw [Finset.sum_eq_single l, if_pos rfl, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_single, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_single, pow_one, pow_one, hdi]
      · have : coeff (Finsupp.single l 1) (f m) * (z l - z' l) - A m l * (z l - z' l) = 0 := by
          exact sub_self _
        rw [this, norm_zero]; positivity
      · intro b _ hb; rw [if_neg]; intro h; exact hb (Finsupp.single_left_injective one_ne_zero h).symm
      · simp
    · push Not at h1
      rw [Finset.sum_eq_zero fun l _ => if_neg (h1 l), sub_zero, norm_mul]
      by_cases h0' : I = 0
      · subst h0'; rw [coeff_zero_eq_constantCoeff_apply, h0, norm_zero, zero_mul]; positivity
      have hdeg : 2 ≤ I.degree := by
        have : I.degree ≠ 0 := fun h => h0' ((Finsupp.degree_eq_zero_iff I).1 h)
        by_contra hlt
        obtain ⟨l, hl⟩ := exists_eq_single_of_degree_eq_one I (by omega)
        exact h1 l hl
      calc ‖coeff I (f m)‖ * ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval z I - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval z' I‖ ≤ 1 * (ρ ^ (I.degree - 1) * δ) :=
            mul_le_mul (hint m I) (norm_monomial_sub_le hρ0 hδ0 hzρ hz'ρ hdδ I) (norm_nonneg _)
              zero_le_one
        _ ≤ ρ * δ := by
            rw [one_mul]
            refine mul_le_mul_of_nonneg_right ?_ hδ0
            calc ρ ^ (I.degree - 1) ≤ ρ ^ 1 :=
                  pow_le_pow_of_le_one hρ0 (hργ.le.trans hγ1) (by omega)
              _ = ρ := pow_one ρ
  by_contra hne
  have hδpos : 0 < δ := hδdef ▸ norm_pos_iff.2 (hd ▸ sub_ne_zero.2 hne)
  have hγ0 : 0 < γ := hρ0.trans_lt hργ
  have hAd : A.det ≠ 0 := hdet ▸ hlin
  have hBA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hAd)
  have hdk : ∀ k, ‖d k‖ ≤ γ⁻¹ * (ρ * δ) := by
    intro k
    have : d k = (A⁻¹.mulVec (A.mulVec d)) k := by rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
    rw [this, Matrix.mulVec, dotProduct]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l _ => ?_
    rw [norm_mul]
    exact mul_le_mul (hγdef ▸ norm_inv_apply_le_inv_norm_det A hAint k l) (hu l) (norm_nonneg _) (by positivity)
  have h1 : ‖d‖ ≤ γ⁻¹ * (ρ * δ) := (pi_norm_le_iff_of_nonneg (by positivity)).2 hdk
  rw [hδdef] at h1
  have h2 : γ⁻¹ * (ρ * δ) < δ := by
    rw [inv_mul_lt_iff₀ hγ0]; exact mul_lt_mul_of_pos_right hργ hδpos
  exact lt_irrefl _ (h1.trans_lt h2)

end

end Desingularization.SemistableReduction.UniversalPolydiscs.NewtonIteration

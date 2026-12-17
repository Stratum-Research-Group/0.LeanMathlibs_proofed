import Desingularization.ReductionOrder.PowApproxByPullback
import Desingularization.CompleteValuedFields.WeightedCoeffBound
open MvPowerSeries

universe u
namespace Desingularization.NilpotentDerivations.OrderIdeals
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {R : Type*} [CommRing R] (S : Subring R) {τ : Type*}

def CoeffsMem (F : MvPowerSeries τ R) : Prop := ∀ K, coeff K F ∈ S

variable {S}

lemma coeffsMem_add {F G : MvPowerSeries τ R} (hF : CoeffsMem S F) (hG : CoeffsMem S G) : CoeffsMem S (F + G) :=
  fun K => by rw [map_add]; exact S.add_mem (hF K) (hG K)

lemma coeffsMem_neg {F : MvPowerSeries τ R} (hF : CoeffsMem S F) : CoeffsMem S (-F) :=
  fun K => by rw [map_neg]; exact S.neg_mem (hF K)

lemma coeffsMem_sub {F G : MvPowerSeries τ R} (hF : CoeffsMem S F) (hG : CoeffsMem S G) : CoeffsMem S (F - G) := by
  rw [sub_eq_add_neg]; exact coeffsMem_add hF (coeffsMem_neg hG)

lemma coeffsMem_mul {F G : MvPowerSeries τ R} (hF : CoeffsMem S F) (hG : CoeffsMem S G) : CoeffsMem S (F * G) :=
  fun K => by
  classical
  rw [coeff_mul]; exact S.sum_mem fun x _ => S.mul_mem (hF _) (hG _)

lemma coeffsMem_zero : CoeffsMem S (0 : MvPowerSeries τ R) := fun K => by rw [map_zero]; exact S.zero_mem

lemma coeffsMem_one : CoeffsMem S (1 : MvPowerSeries τ R) := fun K => by
  classical
  rw [coeff_one]; split_ifs
  · exact S.one_mem
  · exact S.zero_mem

lemma coeffsMem_C {a : R} (ha : a ∈ S) : CoeffsMem S (C a : MvPowerSeries τ R) := fun K => by
  classical
  rw [coeff_C]; split_ifs
  · exact ha
  · exact S.zero_mem

lemma coeffsMem_X (s : τ) : CoeffsMem S (X s : MvPowerSeries τ R) := fun K => by
  classical
  rw [coeff_X]; split_ifs
  · exact S.one_mem
  · exact S.zero_mem

lemma coeffsMem_smul {a : R} (ha : a ∈ S) {F : MvPowerSeries τ R} (hF : CoeffsMem S F) : CoeffsMem S (a • F) :=
  fun K => by rw [coeff_smul]; exact S.mul_mem ha (hF K)

lemma coeffsMem_sum {ι : Type*} (s : Finset ι) {F : ι → MvPowerSeries τ R} (h : ∀ i ∈ s, CoeffsMem S (F i)) :
    CoeffsMem S (∑ i ∈ s, F i) := fun K => by
  rw [map_sum]; exact S.sum_mem fun i hi => h i hi K

lemma coeffsMem_pow {F : MvPowerSeries τ R} (hF : CoeffsMem S F) (n : ℕ) : CoeffsMem S (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact coeffsMem_one
  | succ n ih => rw [pow_succ]; exact coeffsMem_mul ih hF

lemma coeffsMem_prod {ι : Type*} (s : Finset ι) {F : ι → MvPowerSeries τ R} (h : ∀ i ∈ s, CoeffsMem S (F i)) :
    CoeffsMem S (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact coeffsMem_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coeffsMem_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma coeffsMem_subst {σ : Type*} [Finite σ] {a : σ → MvPowerSeries τ R} (ha0 : ∀ m, constantCoeff (a m) = 0)
    (ha : ∀ m, CoeffsMem S (a m)) {f : MvPowerSeries σ R} (hf : CoeffsMem S f) : CoeffsMem S (subst a f) := by
  intro K
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  rw [coeff_subst hs, finsum_eq_sum _ (coeff_subst_finite hs f K)]
  refine S.sum_mem fun d _ => ?_
  rw [smul_eq_mul]
  refine S.mul_mem (hf d) ?_
  rw [Finsupp.prod]
  exact coeffsMem_prod _ (fun s _ => coeffsMem_pow (ha s) _) K

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma norm_coeff_inv_le {f : PolydiscSeries j P} (hf : HasConstantNorm f) (K : Fin j →₀ ℕ) :
    ‖coeff K f⁻¹‖ ≤ ‖constantCoeff f‖⁻¹ := by
  classical
  have hc : 0 < ‖constantCoeff f‖ := norm_pos_iff.2 hf.1
  have key : ∀ N, ∀ K : Fin j →₀ ℕ, K.degree ≤ N → ‖coeff K f⁻¹‖ ≤ ‖constantCoeff f‖⁻¹ := by
    intro N
    induction N with
    | zero =>
      intro K hK
      have : K = 0 := (Finsupp.degree_eq_zero_iff K).1 (by omega)
      rw [this, coeff_inv, if_pos rfl, norm_inv]
    | succ N ih =>
      intro K hK
      rw [coeff_inv]
      split_ifs with h0
      · rw [norm_inv]
      · rw [norm_mul, norm_neg, norm_inv]
        refine mul_le_of_le_one_right (inv_nonneg.2 hc.le) ?_
        refine Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.norm_sum_le_of_forall_norm_le _ _ zero_le_one fun x hx => ?_
        split_ifs with hlt
        · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
          have hd : x.1.degree + x.2.degree = K.degree := by rw [← hx, map_add]
          have hx1 : x.1 ≠ 0 := by
            intro h1; rw [h1, zero_add] at hx; exact (ne_of_lt hlt) hx
          have hpos : 0 < x.1.degree := by
            rcases Nat.eq_zero_or_pos x.1.degree with h | h
            · exact absurd ((Finsupp.degree_eq_zero_iff _).1 h) hx1
            · exact h
          rw [norm_mul]
          calc ‖coeff x.1 f‖ * ‖coeff x.2 f⁻¹‖ ≤ ‖constantCoeff f‖ * ‖constantCoeff f‖⁻¹ :=
                mul_le_mul (hf.2 _) (ih _ (by omega)) (norm_nonneg _) hc.le
            _ = 1 := mul_inv_cancel₀ hc.ne'
        · simp
  exact key K.degree K le_rfl

lemma hasBoundedCoeffs_inv {f : PolydiscSeries j P} (hf : HasConstantNorm f) : HasBoundedCoeffs f⁻¹ := ⟨_, norm_coeff_inv_le hf⟩

lemma isUnit_of_hasConstantNorm {f : PolydiscSeries j P} (hf : HasConstantNorm f) : IsUnit f :=
  MvPowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 hf.1)

end

end Desingularization.NilpotentDerivations.OrderIdeals

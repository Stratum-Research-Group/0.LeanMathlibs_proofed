import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CoefficientSubring
open MvPowerSeries Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.VanishesBelowDegree

section
variable {K : Type*} [Field K]

theorem coeff_single_one_subst {σ τ : Type*} [Fintype σ] (a : σ → MvPowerSeries τ K)
    (ha : ∀ s, constantCoeff (a s) = 0) (F : MvPowerSeries σ K) (j : τ) :
    coeff (Finsupp.single j 1) (subst a F) =
      ∑ s, coeff (Finsupp.single s 1) F * coeff (Finsupp.single j 1) (a s) := by
  classical
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero ha
  rw [coeff_subst hs]
  have hterm : ∀ e : σ →₀ ℕ, coeff e F • coeff (Finsupp.single j 1) (e.prod fun s n => a s ^ n) ≠ 0 →
      ∃ s, e = Finsupp.single s 1 := by
    intro e he
    have hlow := vanishesBelowDegree_finsuppProd_pow a ha e
    by_cases h0 : e = 0
    · subst h0
      exfalso; apply he
      simp [coeff_one]
    have hdeg : e.degree ≤ 1 := by
      by_contra hc
      apply he
      rw [hlow _ (by rw [Finsupp.degree_single]; omega), smul_zero]
    exact exists_eq_single_of_degree_eq_one (by have := (Finsupp.degree_eq_zero_iff e).not.2 h0; omega)
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.image fun s => Finsupp.single s 1) ?_]
  · rw [Finset.sum_image (fun x _ y _ h => Finsupp.single_left_injective one_ne_zero h)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finsupp.prod_single_index (by simp), pow_one, smul_eq_mul]
  · intro e he
    obtain ⟨s, rfl⟩ := hterm e (Function.mem_support.1 he)
    simp

theorem subst_sum_smul {σ τ ι : Type*} {a : σ → MvPowerSeries τ K} (ha : HasSubst a) (s : Finset ι)
    (r : ι → K) (G : ι → MvPowerSeries σ K) :
    subst a (∑ i ∈ s, r i • G i) = ∑ i ∈ s, r i • subst a (G i) := by
  rw [← coe_substAlgHom (R := K) ha, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul _ _ _

theorem sum_smul_sum_smul_eq_sum_mul_smul {σ τ : Type*} [Fintype σ] (A B : Matrix σ σ K) (V : σ → MvPowerSeries τ K) (i : σ) :
    ∑ l, A i l • ∑ n, B l n • V n = ∑ n, (A * B) i n • V n := by
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]

theorem sum_one_apply_smul {σ τ : Type*} [Fintype σ] [DecidableEq σ] (V : σ → MvPowerSeries τ K) (i : σ) :
    ∑ n, (1 : Matrix σ σ K) i n • V n = V i := by
  simp [Matrix.one_apply, ite_smul]

theorem smul_mem_coeffSubring (R : Subring K) {σ : Type*} {r : K} (hr : r ∈ R) {F : MvPowerSeries σ K}
    (hF : F ∈ coeffSubring R σ) : r • F ∈ coeffSubring R σ := by
  intro d; rw [coeff_smul]; exact R.mul_mem hr (hF d)

theorem sum_smul_mem_coeffSubring (R : Subring K) {σ ι : Type*} (s : Finset ι) (r : ι → K) (G : ι → MvPowerSeries σ K)
    (hr : ∀ i, r i ∈ R) (hG : ∀ i, G i ∈ coeffSubring R σ) : ∑ i ∈ s, r i • G i ∈ coeffSubring R σ :=
  Subring.sum_mem _ fun i _ => smul_mem_coeffSubring R (hr i) (hG i)
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.VanishesBelowDegree

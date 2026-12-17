import Desingularization.LogResolution.AdditivePolynomials.RootComponentDecomposition
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open scoped Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.TaylorPoints
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.RootComponentDecomposition

section
variable {p : ℕ} [hp : Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type u} [NormedField R]
  [CharP R p] {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CharP Q p]

lemma supNorm_rootComponent_pow_le {q : ℕ} (hq : q ≠ 0) {root : R → R} (hroot : ∀ x, root x ^ q = x)
    {f : MvPowerSeries σ R} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) {q' : ℕ} (J : σ → Fin q') :
    Desingularization.NonarchimedeanAnalysis.supNorm (rootComponent q root f J) ^ q ≤ Desingularization.NonarchimedeanAnalysis.supNorm f := by
  set s : ℝ := Desingularization.NonarchimedeanAnalysis.supNorm f ^ ((q : ℝ)⁻¹)
  have hs0 : 0 ≤ s := Real.rpow_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) _
  have hsp : s ^ q = Desingularization.NonarchimedeanAnalysis.supNorm f := Real.rpow_inv_natCast_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) hq
  have hle : ∀ K, ‖coeff K (rootComponent q root f J)‖ ≤ s := by
    intro K
    have h1 : ‖coeff K (rootComponent q root f J)‖ ^ q ≤ s ^ q := by
      rw [hsp, ← norm_pow]
      have : coeff K (rootComponent q root f J) ^ q = coeff (exponentFinsupp J + q • K) f := by
        rw [coeff_apply]; exact hroot _
      rw [this]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf _
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hs0 hq).1 h1
  calc Desingularization.NonarchimedeanAnalysis.supNorm (rootComponent q root f J) ^ q ≤ s ^ q := pow_le_pow_left₀ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hs0 hle) q
    _ = Desingularization.NonarchimedeanAnalysis.supNorm f := hsp

theorem ringHom_eq_of_norm_sub_le_mul_supNorm (hroot : ∀ x : R, ∃ y, y ^ p = x) (O : Subalgebra R (MvPowerSeries σ R))
    (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (φ φ' : O →+* Q)
    (hφ : ∀ f : O, ‖φ f‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ R))
    (hX : ∀ m (hm : (X m : MvPowerSeries σ R) ∈ O), φ ⟨X m, hm⟩ = φ' ⟨X m, hm⟩) {c : ℝ} (hc0 : 0 ≤ c)
    (hc1 : c < 1) (hc : ∀ f : O, ‖φ f - φ' f‖ ≤ c * Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ R)) : φ = φ' := by
  choose root hroot' using hroot
  have hq1 : p ^ 1 ≠ 0 := pow_ne_zero 1 hp.out.ne_zero
  have hroot1 : ∀ x, root x ^ p ^ 1 = x := fun x => by rw [pow_one]; exact hroot' x
  have hXO : ∀ m, (X m : MvPowerSeries σ R) ∈ O := fun m => (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)
  let Xo : σ → O := fun m => ⟨X m, hXO m⟩
  let Mo : (σ →₀ ℕ) → O := fun J => ⟨monomial J 1, (hO _).2 (hasBoundedCoeffs_monomial J)⟩
  have hMo : ∀ J, Mo J = ∏ i, Xo i ^ (J i) := fun J => Subtype.ext (by
    rw [SubmonoidClass.coe_finsetProd]
    simp only [Mo, Xo, SubmonoidClass.coe_pow]
    exact monomial_one_eq_prod_X_pow (R := R) J)
  have hMoeq : ∀ J, φ (Mo J) = φ' (Mo J) := fun J => by
    rw [hMo, map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, map_pow]; simp only [Xo, hX]
  have hMo1 : ∀ J, ‖φ (Mo J)‖ ≤ 1 := fun J => (hφ _).trans (by
    show Desingularization.NonarchimedeanAnalysis.supNorm (monomial J (1 : R)) ≤ 1
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one fun I => by rw [coeff_monomial]; split_ifs <;> simp)
  have key : ∀ e : ℕ, ∀ f : O, ‖φ f - φ' f‖ ≤ c ^ (p ^ e) * Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ R) := by
    intro e
    induction e with
    | zero => simpa using hc
    | succ e ih =>
      intro f
      have hfb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f : MvPowerSeries σ R) := (hO _).1 f.2
      let G : (σ → Fin (p ^ 1)) → O := fun J =>
        ⟨rootComponent (p ^ 1) root f J, (hO _).2 (hasBoundedCoeffs_rootComponent hq1 root hroot1 hfb J)⟩
      have hf : f = ∑ J, Mo (exponentFinsupp J) * G J ^ p ^ 1 := Subtype.ext (by
        rw [AddSubmonoidClass.coe_finsetSum]
        simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow, Mo, G]
        exact eq_sum_monomial_mul_rootComponent_pow 1 root hroot1 (f : MvPowerSeries σ R))
      have hdiff : φ f - φ' f = ∑ J, φ (Mo (exponentFinsupp J)) * (φ (G J) - φ' (G J)) ^ p ^ 1 := by
        conv_lhs => rw [hf]
        rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [map_mul, map_mul, hMoeq, map_pow, map_pow, sub_pow_char_pow, mul_sub]
      rw [hdiff]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (mul_nonneg (pow_nonneg hc0 _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)) fun J _ => ?_
      rw [norm_mul, norm_pow]
      have hG := ih (G J)
      have hGs : Desingularization.NonarchimedeanAnalysis.supNorm ((G J : O) : MvPowerSeries σ R) ^ p ^ 1 ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ R) :=
        supNorm_rootComponent_pow_le hq1 hroot1 hfb J
      calc ‖φ (Mo (exponentFinsupp J))‖ * ‖φ (G J) - φ' (G J)‖ ^ p ^ 1
          ≤ 1 * (c ^ p ^ e * Desingularization.NonarchimedeanAnalysis.supNorm ((G J : O) : MvPowerSeries σ R)) ^ p ^ 1 :=
            mul_le_mul (hMo1 _) (pow_le_pow_left₀ (norm_nonneg _) hG _) (by positivity) zero_le_one
        _ = c ^ p ^ (e + 1) * Desingularization.NonarchimedeanAnalysis.supNorm ((G J : O) : MvPowerSeries σ R) ^ p ^ 1 := by
            rw [one_mul, mul_pow, ← pow_mul, pow_succ p e, pow_one]
        _ ≤ c ^ p ^ (e + 1) * Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ R) :=
            mul_le_mul_of_nonneg_left hGs (pow_nonneg hc0 _)
  ext f
  have h0 : ‖φ f - φ' f‖ = 0 := by
    refine le_antisymm ?_ (norm_nonneg _)
    by_contra hlt
    push Not at hlt
    have ht : Tendsto (fun e : ℕ => c ^ e * Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ R)) atTop
        (𝓝 (0 * Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ R))) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const _
    rw [zero_mul] at ht
    obtain ⟨e, he⟩ := (ht.eventually (gt_mem_nhds hlt)).exists
    have hle : c ^ (p ^ e) ≤ c ^ e :=
      pow_le_pow_of_le_one hc0 hc1.le (Nat.lt_pow_self hp.out.one_lt).le
    have := key e f
    nlinarith [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (f : MvPowerSeries σ R)]
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)

end
end Desingularization.LogResolution.DeckTransformations.TaylorPoints

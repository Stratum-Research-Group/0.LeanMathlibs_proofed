import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.LogResolution.AdditivePolynomials.DeckGroupAction
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {σ : Type} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {j : ℕ}

def IsIntegralSeries (f : MvPowerSeries σ Q) : Prop := ∀ I, ‖coeff I f‖ ≤ 1

lemma isIntegralSeries_one : IsIntegralSeries (1 : MvPowerSeries σ Q) := fun I => by
  classical
  rw [coeff_one]; split_ifs <;> simp

lemma isIntegralSeries_mul {f g : MvPowerSeries σ Q} (hf : IsIntegralSeries f) (hg : IsIntegralSeries g) : IsIntegralSeries (f * g) := fun I => by
  classical
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le zero_le_one zero_le_one hf hg I
  simpa using this

lemma isIntegralSeries_prod {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ Q) (h : ∀ i, IsIntegralSeries (f i)) :
    IsIntegralSeries (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isIntegralSeries_one
  | insert a s ha ih => rw [Finset.prod_insert ha]; exact isIntegralSeries_mul (h a) ih

lemma isIntegralSeries_pow {f : MvPowerSeries σ Q} (hf : IsIntegralSeries f) (n : ℕ) : IsIntegralSeries (f ^ n) := by
  have := isIntegralSeries_prod (Finset.range n) (fun _ => f) (fun _ => hf)
  simpa using this

variable (a : Fin j → MvPowerSeries σ Q)

lemma isIntegralSeries_finsuppProd_pow (ha1 : ∀ i, IsIntegralSeries (a i)) (d : Fin j →₀ ℕ) :
    IsIntegralSeries (d.prod fun s e => a s ^ e) :=
  isIntegralSeries_prod _ _ fun i => isIntegralSeries_pow (ha1 i) _

lemma coeff_finsuppProd_pow_eq_zero_of_degree_lt (ha0 : ∀ i, constantCoeff (a i) = 0) {d : Fin j →₀ ℕ} {e : σ →₀ ℕ}
    (h : e.degree < d.degree) : coeff e (d.prod fun s e => a s ^ e) = 0 := by
  apply coeff_of_lt_order
  have h1 : ((d.degree : ℕ) : ℕ∞) ≤ (d.prod fun s e => a s ^ e).order := by
    rw [Finsupp.prod]
    refine le_trans ?_ (le_order_prod _ _)
    rw [show ((d.degree : ℕ) : ℕ∞) = ∑ i ∈ d.support, ((d i : ℕ) : ℕ∞) by
      simp [Finsupp.degree_apply]]
    exact Finset.sum_le_sum fun i _ => le_order_pow_of_constantCoeff_eq_zero _ (ha0 i)
  exact lt_of_lt_of_le (by exact_mod_cast h) h1

lemma norm_coeff_subst_le (ha0 : ∀ i, constantCoeff (a i) = 0) (ha1 : ∀ i, IsIntegralSeries (a i))
    {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} {C : ℝ} (hC : 0 ≤ C) (hg : ∀ I, ‖coeff I g‖ ≤ C) (e : σ →₀ ℕ) :
    ‖coeff e (subst a g)‖ ≤ C := by
  classical
  have hs := hasSubst_of_constantCoeff_zero ha0
  rw [coeff_subst hs, finsum_eq_sum _ (coeff_subst_finite hs g e)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun d _ => ?_
  rw [smul_eq_mul, norm_mul]
  calc ‖coeff d g‖ * ‖coeff e (d.prod fun s e => a s ^ e)‖ ≤ C * 1 :=
        mul_le_mul (hg d) (isIntegralSeries_finsuppProd_pow a ha1 d e) (norm_nonneg _) hC
    _ = C := mul_one C

lemma coeff_subst_eq_zero_of_degree_lt (ha0 : ∀ i, constantCoeff (a i) = 0) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} {N : ℕ}
    (hg : ∀ I : Fin j →₀ ℕ, I.degree < N → coeff I g = 0) {e : σ →₀ ℕ} (he : e.degree < N) :
    coeff e (subst a g) = 0 := by
  classical
  have hs := hasSubst_of_constantCoeff_zero ha0
  rw [coeff_subst hs, finsum_eq_sum _ (coeff_subst_finite hs g e)]
  refine Finset.sum_eq_zero fun d _ => ?_
  by_cases hd : d.degree < N
  · rw [hg d hd, zero_smul]
  · rw [coeff_finsuppProd_pow_eq_zero_of_degree_lt a ha0 (lt_of_lt_of_le he (not_lt.1 hd)), smul_zero]

lemma hasBoundedCoeffs_subst (ha0 : ∀ i, constantCoeff (a i) = 0) (ha1 : ∀ i, IsIntegralSeries (a i)) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q}
    (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst a g) :=
  ⟨Desingularization.NonarchimedeanAnalysis.supNorm g, norm_coeff_subst_le a ha0 ha1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hg)⟩

omit [IsUltrametricDist Q] in
lemma norm_evalTsum_le_of_coeff_eq_zero_of_degree_lt [IsUltrametricDist Q] {b : σ → Q} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hb : ∀ m, ‖b m‖ ≤ ρ) {g : MvPowerSeries σ Q} {C : ℝ} (hC : 0 ≤ C) (hg : ∀ I, ‖coeff I g‖ ≤ C)
    {N : ℕ} (hz : ∀ I : σ →₀ ℕ, I.degree < N → coeff I g = 0) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum b g‖ ≤ C * ρ ^ N := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg hC (pow_nonneg hρ0 _)) fun I => ?_
  by_cases hI : I.degree < N
  · rw [hz I hI, zero_mul, norm_zero]; exact mul_nonneg hC (pow_nonneg hρ0 _)
  · rw [norm_mul]
    exact mul_le_mul (hg I) ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree hρ0 hb I).trans
      (pow_le_pow_of_le_one hρ0 hρ1 (not_lt.1 hI))) (norm_nonneg _) hC

end

section
variable {σ : Type} [LinearOrder σ] [Finite σ] {Q : Type u} [NormedField Q] [IsUltrametricDist Q]
  [CompleteSpace Q] {j : ℕ}

lemma hasBoundedCoeffs_of_isIntegralSeries {f : MvPowerSeries σ Q} (hf : IsIntegralSeries f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨1, hf⟩

lemma hasBoundedCoeffs_aeval_and_evalTsum_aeval {b : σ → Q} (hb : ∀ m, ‖b m‖ < 1) {a : Fin j → MvPowerSeries σ Q}
    (ha : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a i)) (p : MvPolynomial (Fin j) Q) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (MvPolynomial.aeval a p) ∧
      Desingularization.NonarchimedeanAnalysis.evalTsum b (MvPolynomial.aeval a p) = MvPolynomial.aeval (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum b (a i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C]
    exact ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C c, by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]; rfl⟩
  | add p q hp hq =>
    rw [map_add, map_add]
    exact ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add hp.1 hq.1, by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hb hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul hp.1 (ha i), by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hb hp.1 (ha i), hp.2]⟩

noncomputable def truncTotalDegree (N : ℕ) (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) : MvPolynomial (Fin j) Q :=
  ∑ I ∈ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le (σ := Fin j) N).toFinset, MvPolynomial.monomial I (coeff I c)

omit [IsUltrametricDist Q] [CompleteSpace Q] in
lemma coeff_truncTotalDegree (N : ℕ) (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (I : Fin j →₀ ℕ) :
    (truncTotalDegree N c).coeff I = if I.degree ≤ N then coeff I c else 0 := by
  classical
  simp only [truncTotalDegree, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp [Set.Finite.mem_toFinset]

omit [IsUltrametricDist Q] [CompleteSpace Q] in
lemma coeff_sub_truncTotalDegree (N : ℕ) (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (I : Fin j →₀ ℕ) :
    coeff I (c - (truncTotalDegree N c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q)) = if I.degree ≤ N then 0 else coeff I c := by
  rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotalDegree]
  split_ifs <;> simp

lemma norm_evalTsum_le_of_constantCoeff_eq_zero {a : MvPowerSeries σ Q} (ha0 : constantCoeff a = 0) (ha1 : IsIntegralSeries a)
    {b : σ → Q} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hb : ∀ m, ‖b m‖ ≤ ρ) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum b a‖ ≤ ρ := by
  have := norm_evalTsum_le_of_coeff_eq_zero_of_degree_lt hρ0 hρ1 hb zero_le_one ha1 (N := 1) fun I hI => by
    have : I = 0 := (Finsupp.degree_eq_zero_iff I).1 (by omega)
    rw [this, coeff_zero_eq_constantCoeff_apply, ha0]
  simpa using this

theorem evalTsum_subst {a : Fin j → MvPowerSeries σ Q} (ha0 : ∀ i, constantCoeff (a i) = 0)
    (ha1 : ∀ i, IsIntegralSeries (a i)) {b : σ → Q} (hb : ∀ m, ‖b m‖ < 1) {c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hc : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs c) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b (subst a c) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum b (a i)) c := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hb
  have hz : ∀ i, ‖Desingularization.NonarchimedeanAnalysis.evalTsum b (a i)‖ ≤ ρ := fun i =>
    norm_evalTsum_le_of_constantCoeff_eq_zero (ha0 i) (ha1 i) hρ0 hρ1.le hρ
  have hzD : ∀ i, ‖Desingularization.NonarchimedeanAnalysis.evalTsum b (a i)‖ < 1 := fun i => lt_of_le_of_lt (hz i) hρ1
  have hs := hasSubst_of_constantCoeff_zero ha0
  rw [← sub_eq_zero]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_norm_le_mul_pow (A := Desingularization.NonarchimedeanAnalysis.supNorm c * ρ) hρ0 hρ1 fun N => ?_
  set p := truncTotalDegree N c
  set R := c - (p : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) with hR
  have hcR : c = (p : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) + R := by rw [hR]; abel
  have hRc : ∀ I, ‖coeff I R‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm c := fun I => by
    rw [hR, coeff_sub_truncTotalDegree]; split_ifs
    · simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg]
    · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hc I
  have hRz : ∀ I : Fin j →₀ ℕ, I.degree < N + 1 → coeff I R = 0 := fun I hI => by
    rw [hR, coeff_sub_truncTotalDegree, if_pos (by omega)]
  have hRb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs R := ⟨Desingularization.NonarchimedeanAnalysis.supNorm c, hRc⟩
  have hpb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (p : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) := by
    have : (p : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) = c - R := by rw [hR]; abel
    rw [this]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hc hRb
  have habd : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a i) := fun i => hasBoundedCoeffs_of_isIntegralSeries (ha1 i)
  have e1 : Desingularization.NonarchimedeanAnalysis.evalTsum b (subst a c) = MvPolynomial.aeval (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum b (a i)) p +
      Desingularization.NonarchimedeanAnalysis.evalTsum b (subst a R) := by
    rw [hcR, subst_add hs, subst_coe, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hb (hasBoundedCoeffs_aeval_and_evalTsum_aeval hb habd p).1
      (hasBoundedCoeffs_subst a ha0 ha1 hRb), (hasBoundedCoeffs_aeval_and_evalTsum_aeval hb habd p).2]
  have e2 : Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum b (a i)) c = MvPolynomial.aeval (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum b (a i)) p +
      Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum b (a i)) R := by
    conv_lhs => rw [hcR]
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hzD hpb hRb, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_coe]
  rw [e1, e2, add_sub_add_left_eq_sub]
  have n1 := norm_evalTsum_le_of_coeff_eq_zero_of_degree_lt hρ0 hρ1.le hρ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg c)
    (norm_coeff_subst_le a ha0 ha1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg c) hRc) (fun I hI => coeff_subst_eq_zero_of_degree_lt a ha0 hRz hI)
  have n2 := norm_evalTsum_le_of_coeff_eq_zero_of_degree_lt hρ0 hρ1.le hz (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg c) hRc hRz
  calc _ ≤ max ‖Desingularization.NonarchimedeanAnalysis.evalTsum b (subst a R)‖ ‖Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum b (a i)) R‖ := by
        have := IsUltrametricDist.norm_add_le_max (Desingularization.NonarchimedeanAnalysis.evalTsum b (subst a R))
          (-Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => Desingularization.NonarchimedeanAnalysis.evalTsum b (a i)) R)
        simpa [sub_eq_add_neg] using this
    _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm c * ρ ^ (N + 1) := max_le n1 n2
    _ = Desingularization.NonarchimedeanAnalysis.supNorm c * ρ * ρ ^ N := by ring

end

section
variable {σ τ : Type} {Q : Type u} [NormedField Q]

theorem evalTsum_rename {g : τ → σ} (hg : Function.Injective g) (b : σ → Q) (f : MvPowerSeries σ Q)
    (F : MvPowerSeries τ Q) (hF : ∀ I, coeff I F = coeff (Finsupp.mapDomain g I) f)
    (hsupp : ∀ I' : σ →₀ ℕ, coeff I' f * (I'.prod fun m e => b m ^ e) ≠ 0 → ↑I'.support ⊆ Set.range g) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b f = Desingularization.NonarchimedeanAnalysis.evalTsum (b ∘ g) F := by
  classical
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
  have key : ∀ I : τ →₀ ℕ, coeff I F * (I.prod fun m e => (b ∘ g) m ^ e) =
      (fun I' : σ →₀ ℕ => coeff I' f * I'.prod fun m e => b m ^ e) (Finsupp.mapDomain g I) := by
    intro I
    simp only [hF]
    congr 1
    rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    rfl
  simp_rw [key]
  refine (Function.Injective.tsum_eq (f := fun I' : σ →₀ ℕ => coeff I' f * I'.prod fun m e => b m ^ e)
    (Finsupp.mapDomain_injective hg) ?_).symm
  intro I' hI'
  exact ⟨Finsupp.comapDomain g I' hg.injOn, Finsupp.mapDomain_comapDomain g hg I' (hsupp I' hI')⟩

theorem evalTsum_extend_zero {g : τ → σ} (hg : Function.Injective g) (z : τ → Q) (f : MvPowerSeries σ Q) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (Function.extend g z 0) f = Desingularization.NonarchimedeanAnalysis.evalTsum z (fun I => coeff (Finsupp.mapDomain g I) f) := by
  classical
  have h := evalTsum_rename hg (Function.extend g z 0) f (fun I => coeff (Finsupp.mapDomain g I) f)
    (fun I => rfl) ?_
  · rw [h]; congr 1; funext t; simp [hg.extend_apply]
  intro I' hI' m hm
  by_contra hmr
  apply hI'
  have : (I'.prod fun m e => Function.extend g z 0 m ^ e) = 0 := by
    rw [Finsupp.prod]
    apply Finset.prod_eq_zero hm
    rw [Function.extend_apply' _ _ _ (by simpa using hmr), Pi.zero_apply,
      zero_pow (Finsupp.mem_support_iff.1 hm)]
  rw [this, mul_zero]

theorem evalTsum_of_varsSubset_range {g : τ → σ} (hg : Function.Injective g) (b : σ → Q) (f : MvPowerSeries σ Q)
    (hf : Desingularization.NonarchimedeanAnalysis.VarsSubset (Set.range g) f) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b f = Desingularization.NonarchimedeanAnalysis.evalTsum (b ∘ g) (fun I => coeff (Finsupp.mapDomain g I) f) :=
  evalTsum_rename hg b f _ (fun _ => rfl) fun I' hI' m hm =>
    hf I' (left_ne_zero_of_mul hI') m hm

end

end Desingularization.LogResolution.AnalyticFrames.TotalDegreeTruncation

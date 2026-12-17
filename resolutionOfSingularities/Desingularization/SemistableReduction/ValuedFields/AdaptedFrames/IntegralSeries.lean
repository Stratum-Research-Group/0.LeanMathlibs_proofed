import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DeckAction
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.QuotientPointTruncation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {σ : Type} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {j : ℕ}

def IntegralSet (f : MvPowerSeries σ Q) : Prop := ∀ I, ‖coeff I f‖ ≤ 1

lemma integral_one : IntegralSet (1 : MvPowerSeries σ Q) := fun I => by
  classical
  rw [coeff_one]; split_ifs <;> simp

lemma integral_mul {f g : MvPowerSeries σ Q} (hf : IntegralSet f) (hg : IntegralSet g) : IntegralSet (f * g) := fun I => by
  classical
  have h := norm_coeff_mul_le zero_le_one zero_le_one hf hg I
  simpa using h

lemma integral_prod {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ Q) (h : ∀ i, IntegralSet (f i)) :
    IntegralSet (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using integral_one
  | insert a s ha ih => rw [Finset.prod_insert ha]; exact integral_mul (h a) ih

lemma integral_pow {f : MvPowerSeries σ Q} (hf : IntegralSet f) (n : ℕ) : IntegralSet (f ^ n) := by
  have h := integral_prod (Finset.range n) (fun _ => f) (fun _ => hf)
  simpa using h

variable (a : Fin j → MvPowerSeries σ Q)

lemma integral_monomial (ha1 : ∀ i, IntegralSet (a i)) (d : Fin j →₀ ℕ) :
    IntegralSet (d.prod fun s e => a s ^ e) :=
  integral_prod _ _ fun i => integral_pow (ha1 i) _

lemma coeff_monomial_eq_zero (ha0 : ∀ i, constantCoeff (a i) = 0) {d : Fin j →₀ ℕ} {e : σ →₀ ℕ}
    (h : e.degree < d.degree) : coeff e (d.prod fun s e => a s ^ e) = 0 := by
  apply coeff_of_lt_order
  have h1 : ((d.degree : ℕ) : ℕ∞) ≤ (d.prod fun s e => a s ^ e).order := by
    rw [Finsupp.prod]
    refine le_trans ?_ (le_order_prod _ _)
    rw [show ((d.degree : ℕ) : ℕ∞) = ∑ i ∈ d.support, ((d i : ℕ) : ℕ∞) by
      simp [Finsupp.degree_apply]]
    exact Finset.sum_le_sum fun i _ => le_order_pow_of_constantCoeff_eq_zero _ (ha0 i)
  exact lt_of_lt_of_le (by exact_mod_cast h) h1

lemma norm_coeff_subst_le (ha0 : ∀ i, constantCoeff (a i) = 0) (ha1 : ∀ i, IntegralSet (a i))
    {g : series j Q} {C : ℝ} (hC : 0 ≤ C) (hg : ∀ I, ‖coeff I g‖ ≤ C) (e : σ →₀ ℕ) :
    ‖coeff e (subst a g)‖ ≤ C := by
  classical
  have hs := hasSubst_of_constantCoeff_zero ha0
  rw [coeff_subst hs, finsum_eq_sum _ (coeff_subst_finite hs g e)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun d _ => ?_
  rw [smul_eq_mul, norm_mul]
  calc ‖coeff d g‖ * ‖coeff e (d.prod fun s e => a s ^ e)‖ ≤ C * 1 :=
        mul_le_mul (hg d) (integral_monomial a ha1 d e) (norm_nonneg _) hC
    _ = C := mul_one C

lemma coeff_subst_eq_zero (ha0 : ∀ i, constantCoeff (a i) = 0) {g : series j Q} {N : ℕ}
    (hg : ∀ I : Fin j →₀ ℕ, I.degree < N → coeff I g = 0) {e : σ →₀ ℕ} (he : e.degree < N) :
    coeff e (subst a g) = 0 := by
  classical
  have hs := hasSubst_of_constantCoeff_zero ha0
  rw [coeff_subst hs, finsum_eq_sum _ (coeff_subst_finite hs g e)]
  refine Finset.sum_eq_zero fun d _ => ?_
  by_cases hd : d.degree < N
  · rw [hg d hd, zero_smul]
  · rw [coeff_monomial_eq_zero a ha0 (lt_of_lt_of_le he (not_lt.1 hd)), smul_zero]

lemma isBounded_subst (ha0 : ∀ i, constantCoeff (a i) = 0) (ha1 : ∀ i, IntegralSet (a i)) {g : series j Q}
    (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded g) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (subst a g) :=
  ⟨supNorm g, norm_coeff_subst_le a ha0 ha1 (supNorm_nonneg _) (norm_coeff_le_supNorm hg)⟩

omit [IsUltrametricDist Q] in
lemma norm_eval_tail [IsUltrametricDist Q] {b : σ → Q} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hb : ∀ m, ‖b m‖ ≤ ρ) {g : MvPowerSeries σ Q} {C : ℝ} (hC : 0 ≤ C) (hg : ∀ I, ‖coeff I g‖ ≤ C)
    {N : ℕ} (hz : ∀ I : σ →₀ ℕ, I.degree < N → coeff I g = 0) : ‖evalAt b g‖ ≤ C * ρ ^ N := by
  rw [eval_eq_tsum]
  refine norm_tsum_le_of_le (mul_nonneg hC (pow_nonneg hρ0 _)) fun I => ?_
  by_cases hI : I.degree < N
  · rw [hz I hI, zero_mul, norm_zero]; exact mul_nonneg hC (pow_nonneg hρ0 _)
  · rw [norm_mul]
    exact mul_le_mul (hg I) ((norm_monomial_le hρ0 hb I).trans
      (pow_le_pow_of_le_one hρ0 hρ1 (not_lt.1 hI))) (norm_nonneg _) hC

end

section
variable {σ : Type} [LinearOrder σ] [Finite σ] {Q : Type u} [NormedField Q] [IsUltrametricDist Q]
  [CompleteSpace Q] {j : ℕ}

lemma integral_isBounded {f : MvPowerSeries σ Q} (hf : IntegralSet f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded f := ⟨1, hf⟩

lemma eval_aeval {b : σ → Q} (hb : ∀ m, ‖b m‖ < 1) {a : Fin j → MvPowerSeries σ Q}
    (ha : ∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (a i)) (p : MvPolynomial (Fin j) Q) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (MvPolynomial.aeval a p) ∧
      evalAt b (MvPolynomial.aeval a p) = MvPolynomial.aeval (fun i => evalAt b (a i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, algebraMap_powerSeries]
    exact ⟨hasBoundedCoeffs_C c, by rw [eval_C]; rfl⟩
  | add p q hp hq =>
    rw [map_add, map_add]
    exact ⟨hasBoundedCoeffs_add hp.1 hq.1, by rw [eval_add hb hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact ⟨hasBoundedCoeffs_mul hp.1 (ha i), by rw [eval_mul hb hp.1 (ha i), hp.2]⟩

noncomputable def truncation (N : ℕ) (c : series j Q) : MvPolynomial (Fin j) Q :=
  ∑ I ∈ (finite_setOf_degree_le (σ := Fin j) N).toFinset, MvPolynomial.monomial I (coeff I c)

omit [IsUltrametricDist Q] [CompleteSpace Q] in
lemma coeff_truncate (N : ℕ) (c : series j Q) (I : Fin j →₀ ℕ) :
    (truncation N c).coeff I = if I.degree ≤ N then coeff I c else 0 := by
  classical
  simp only [truncation, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp [Set.Finite.mem_toFinset]

omit [IsUltrametricDist Q] [CompleteSpace Q] in
lemma coeff_restrict (N : ℕ) (c : series j Q) (I : Fin j →₀ ℕ) :
    coeff I (c - (truncation N c : series j Q)) = if I.degree ≤ N then 0 else coeff I c := by
  rw [map_sub, MvPolynomial.coeff_coe, coeff_truncate]
  split_ifs <;> simp

lemma norm_eval_le_of_isConstant {a : MvPowerSeries σ Q} (ha0 : constantCoeff a = 0) (ha1 : IntegralSet a)
    {b : σ → Q} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hb : ∀ m, ‖b m‖ ≤ ρ) : ‖evalAt b a‖ ≤ ρ := by
  have h := norm_eval_tail hρ0 hρ1 hb zero_le_one ha1 (N := 1) fun I hI => by
    have h0 : I = 0 := (Finsupp.degree_eq_zero_iff I).1 (by omega)
    rw [h0, coeff_zero_eq_constantCoeff_apply, ha0]
  simpa using h

theorem eval_subst {a : Fin j → MvPowerSeries σ Q} (ha0 : ∀ i, constantCoeff (a i) = 0)
    (ha1 : ∀ i, IntegralSet (a i)) {b : σ → Q} (hb : ∀ m, ‖b m‖ < 1) {c : series j Q} (hc : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded c) :
    evalAt b (subst a c) = evalAt (fun i => evalAt b (a i)) c := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius hb
  have hz : ∀ i, ‖evalAt b (a i)‖ ≤ ρ := fun i =>
    norm_eval_le_of_isConstant (ha0 i) (ha1 i) hρ0 hρ1.le hρ
  have hzD : ∀ i, ‖evalAt b (a i)‖ < 1 := fun i => lt_of_le_of_lt (hz i) hρ1
  have hs := hasSubst_of_constantCoeff_zero ha0
  rw [← sub_eq_zero]
  refine eq_zero_of_norm_le_pow (A := supNorm c * ρ) hρ0 hρ1 fun N => ?_
  set p := truncation N c
  set R := c - (p : series j Q) with hR
  have hcR : c = (p : series j Q) + R := by rw [hR]; abel
  have hRc : ∀ I, ‖coeff I R‖ ≤ supNorm c := fun I => by
    rw [hR, coeff_restrict]; split_ifs
    · simp [supNorm_nonneg]
    · exact norm_coeff_le_supNorm hc I
  have hRz : ∀ I : Fin j →₀ ℕ, I.degree < N + 1 → coeff I R = 0 := fun I hI => by
    rw [hR, coeff_restrict, if_pos (by omega)]
  have hRb : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded R := ⟨supNorm c, hRc⟩
  have hpb : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (p : series j Q) := by
    have hp : (p : series j Q) = c - R := by rw [hR]; abel
    rw [hp]; exact hasBoundedCoeffs_sub hc hRb
  have habd : ∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (a i) := fun i => integral_isBounded (ha1 i)
  have e1 : evalAt b (subst a c) = MvPolynomial.aeval (fun i => evalAt b (a i)) p +
      evalAt b (subst a R) := by
    rw [hcR, subst_add hs, subst_coe, eval_add hb (eval_aeval hb habd p).1
      (isBounded_subst a ha0 ha1 hRb), (eval_aeval hb habd p).2]
  have e2 : evalAt (fun i => evalAt b (a i)) c = MvPolynomial.aeval (fun i => evalAt b (a i)) p +
      evalAt (fun i => evalAt b (a i)) R := by
    conv_lhs => rw [hcR]
    rw [eval_add hzD hpb hRb, evalAt_coe]
  rw [e1, e2, add_sub_add_left_eq_sub]
  have n1 := norm_eval_tail hρ0 hρ1.le hρ (supNorm_nonneg c)
    (norm_coeff_subst_le a ha0 ha1 (supNorm_nonneg c) hRc) (fun I hI => coeff_subst_eq_zero a ha0 hRz hI)
  have n2 := norm_eval_tail hρ0 hρ1.le hz (supNorm_nonneg c) hRc hRz
  calc _ ≤ max ‖evalAt b (subst a R)‖ ‖evalAt (fun i => evalAt b (a i)) R‖ := by
        have h := IsUltrametricDist.norm_add_le_max (evalAt b (subst a R))
          (-evalAt (fun i => evalAt b (a i)) R)
        simpa [sub_eq_add_neg] using h
    _ ≤ supNorm c * ρ ^ (N + 1) := max_le n1 n2
    _ = supNorm c * ρ * ρ ^ N := by ring

end

section
variable {σ τ : Type} {Q : Type u} [NormedField Q]

theorem eval_rename {g : τ → σ} (hg : Function.Injective g) (b : σ → Q) (f : MvPowerSeries σ Q)
    (F : MvPowerSeries τ Q) (hF : ∀ I, coeff I F = coeff (Finsupp.mapDomain g I) f)
    (hsupp : ∀ I' : σ →₀ ℕ, coeff I' f * (I'.prod fun m e => b m ^ e) ≠ 0 → ↑I'.support ⊆ Set.range g) :
    evalAt b f = evalAt (b ∘ g) F := by
  classical
  unfold evalAt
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

theorem eval_extend {g : τ → σ} (hg : Function.Injective g) (z : τ → Q) (f : MvPowerSeries σ Q) :
    evalAt (Function.extend g z 0) f = evalAt z (fun I => coeff (Finsupp.mapDomain g I) f) := by
  classical
  have h := eval_rename hg (Function.extend g z 0) f (fun I => coeff (Finsupp.mapDomain g I) f)
    (fun I => rfl) ?_
  · rw [h]; congr 1; funext t; simp [hg.extend_apply]
  intro I' hI' m hm
  by_contra hmr
  apply hI'
  have h0 : (I'.prod fun m e => Function.extend g z 0 m ^ e) = 0 := by
    rw [Finsupp.prod]
    apply Finset.prod_eq_zero hm
    rw [Function.extend_apply' _ _ _ (by simpa using hmr), Pi.zero_apply,
      zero_pow (Finsupp.mem_support_iff.1 hm)]
  rw [h0, mul_zero]

theorem eval_of_varsIn {g : τ → σ} (hg : Function.Injective g) (b : σ → Q) (f : MvPowerSeries σ Q)
    (hf : SupportedIn (Set.range g) f) :
    evalAt b f = evalAt (b ∘ g) (fun I => coeff (Finsupp.mapDomain g I) f) :=
  eval_rename hg b f _ (fun _ => rfl) fun I' hI' m hm =>
    hf I' (left_ne_zero_of_mul hI') m hm

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.QuotientPointTruncation

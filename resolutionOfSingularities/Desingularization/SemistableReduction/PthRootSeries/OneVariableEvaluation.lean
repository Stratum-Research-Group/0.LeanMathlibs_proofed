import Desingularization.SemistableReduction.PthRootSeries.FrobeniusRoot
import Desingularization.SemistableReduction.PthRootSeries.MonomialOfFamily
import Desingularization.CompleteValuedFields.TranslateSubst
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ArcTaylorSubstitution
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.ArtinSchreierDiscs.LineSeriesBound

section
variable {τ σ : Type} [LinearOrder τ] [Finite τ] {Q : Type u} [NormedField Q] [IsUltrametricDist Q]
  [CompleteSpace Q]

noncomputable def evalAlgHom (a : τ → Q) (ha : ∀ m, ‖a m‖ < 1) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries τ Q →ₐ[Q] Q where
  toFun f := Desingularization.NonarchimedeanAnalysis.evalTsum a f
  map_one' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one a
  map_mul' f g := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul ha f.2 g.2
  map_zero' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero a
  map_add' f g := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add ha f.2 g.2
  commutes' c := by
    show Desingularization.NonarchimedeanAnalysis.evalTsum a (algebraMap Q (MvPowerSeries τ Q) c) = _
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]; rfl

lemma evalAt_aeval {a : τ → Q} (ha : ∀ m, ‖a m‖ < 1) {w : σ → MvPowerSeries τ Q}
    (hw : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (w s)) (q : MvPolynomial σ Q) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPolynomial.aeval w q) = MvPolynomial.aeval (fun s => Desingularization.NonarchimedeanAnalysis.evalTsum a (w s)) q := by
  let s : σ → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries τ Q := fun m => ⟨w m, hw m⟩
  have h1 : MvPolynomial.aeval w q = (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries τ Q).val (MvPolynomial.aeval s q) := by
    rw [MvPolynomial.comp_aeval_apply]; rfl
  rw [h1]
  exact MvPolynomial.comp_aeval_apply (f := s) (φ := evalAlgHom a ha) (p := q)

omit [LinearOrder τ] [Finite τ] [CompleteSpace Q] in
lemma evalAt_coe (a : τ → Q) (q : MvPolynomial τ Q) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (q : MvPowerSeries τ Q) = MvPolynomial.aeval a q := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_sum (s := q.support) (fun I hI => by
    rw [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.1 hI, zero_mul])]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [MvPolynomial.coeff_coe, Algebra.algebraMap_self, RingHom.id_apply]; rfl

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

noncomputable def evalOneVar (T₀ : Q) (h : PowerSeries Q) : Q := Desingularization.NonarchimedeanAnalysis.evalTsum (fun _ : Unit => T₀) h

omit [CompleteSpace Q] in
lemma mono_const_unit (T₀ : Q) (I : Unit →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun _ : Unit => T₀) I = T₀ ^ I () := by
  conv_lhs => rw [Finsupp.unique_single I]
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_single]

omit [CompleteSpace Q] in
lemma coeff_finsuppUnit (h : PowerSeries Q) (I : Unit →₀ ℕ) : coeff I h = PowerSeries.coeff (I ()) h := by
  conv_lhs => rw [Finsupp.unique_single I]
  rfl

omit [CompleteSpace Q] in
lemma norm_evalOneVar_le {T₀ : Q} {h : PowerSeries Q} {B : ℝ} (hB : 0 ≤ B)
    (hh : ∀ n, ‖PowerSeries.coeff n h‖ * ‖T₀‖ ^ n ≤ B) : ‖evalOneVar T₀ h‖ ≤ B := by
  rw [evalOneVar, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hB fun I => ?_
  rw [norm_mul, mono_const_unit, coeff_finsuppUnit, norm_pow]; exact hh _

omit [CompleteSpace Q] in
lemma norm_evalOneVar_le_norm_of_coeffsNormLeOne {T₀ : Q} (hT : ‖T₀‖ ≤ 1) {h : PowerSeries Q} (hI : CoeffsNormLeOne h)
    (h0 : PowerSeries.constantCoeff h = 0) : ‖evalOneVar T₀ h‖ ≤ ‖T₀‖ := by
  refine norm_evalOneVar_le (norm_nonneg _) fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, norm_zero, zero_mul]; exact norm_nonneg _
  · calc ‖PowerSeries.coeff n h‖ * ‖T₀‖ ^ n ≤ 1 * ‖T₀‖ ^ n :=
          mul_le_mul_of_nonneg_right (by simpa [coeff_finsuppUnit] using hI (Finsupp.single () n))
            (by positivity)
      _ ≤ ‖T₀‖ := by rw [one_mul]; exact pow_le_of_le_one (norm_nonneg _) hT hn.ne'

end

lemma norm_sub_le_max {Q : Type u} [NormedField Q] [IsUltrametricDist Q] (x y : Q) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]; exact IsUltrametricDist.norm_add_le_max _ _

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] [LinearOrder σ] {Q : Type u} [NormedField Q]
  [IsUltrametricDist Q] [CompleteSpace Q]

omit [LinearOrder σ] [CompleteSpace Q] in
lemma weightedCoeffBound_one_of_coeffsNormLeOne {w : σ → PowerSeries Q} (hw : ∀ s, CoeffsNormLeOne (w s)) (s : σ) : WeightedCoeffBound 1 (w s) 1 :=
  fun n => by rw [one_pow, mul_one]; simpa [coeff_finsuppUnit] using hw s (Finsupp.single () n)

omit [LinearOrder σ] [CompleteSpace Q] in
lemma isBdd_subst_of_coeffsNormLeOne {w : σ → PowerSeries Q} (hw0 : ConstantCoeffsZero w) (hw : ∀ s, CoeffsNormLeOne (w s))
    {H : MvPowerSeries σ Q} (hH : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs H) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst w H : PowerSeries Q) := by
  have hg := weightedCoeffBound_subst zero_lt_one zero_le_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg H) hw0 (weightedCoeffBound_one_of_coeffsNormLeOne hw)
    (G := H) (fun I => by rw [one_pow, mul_one]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hH I)
  exact ⟨Desingularization.NonarchimedeanAnalysis.supNorm H, fun I => by rw [coeff_finsuppUnit]; simpa using hg (I ())⟩

lemma apply_le_degree (I : σ →₀ ℕ) (s : σ) : I s ≤ I.degree := by
  classical
  rw [Finsupp.degree]
  by_cases hs : s ∈ I.support
  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hs
  · rw [Finsupp.notMem_support_iff.1 hs]; exact Nat.zero_le _

theorem evalOneVar_subst {T₀ : Q} (hT : ‖T₀‖ < 1) {w : σ → PowerSeries Q} (hw0 : ConstantCoeffsZero w)
    (hw : ∀ s, CoeffsNormLeOne (w s)) {G : MvPowerSeries σ Q} (hG : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G) :
    evalOneVar T₀ (subst w G) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun s => evalOneVar T₀ (w s)) G := by
  classical
  set ρ : ℝ := max ‖T₀‖ (1 / 2) with hρ
  have hρ0 : 0 < ρ := lt_max_of_lt_right (by norm_num)
  have hρ1 : ρ < 1 := max_lt hT (by norm_num)
  have hTρ : ‖T₀‖ ≤ ρ := le_max_left _ _
  set b : σ → Q := fun s => evalOneVar T₀ (w s) with hb
  have hbρ : ∀ s, ‖b s‖ ≤ ρ := fun s => (norm_evalOneVar_le_norm_of_coeffsNormLeOne hT.le (hw s) (hw0 s)).trans hTρ
  have hb1 : ∀ s, ‖b s‖ < 1 := fun s => (hbρ s).trans_lt hρ1
  have hT1 : ∀ _ : Unit, ‖T₀‖ < 1 := fun _ => hT
  have hwB : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (w s) := fun s => ⟨1, hw s⟩
  have hwG : ∀ s, WeightedCoeffBound ρ (w s) ρ := fun s n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hw0 s, norm_zero, zero_mul]; exact hρ0.le
    · calc ‖PowerSeries.coeff n (w s)‖ * ρ ^ n ≤ 1 * ρ ^ n :=
            mul_le_mul_of_nonneg_right (by simpa [coeff_finsuppUnit] using hw s (Finsupp.single () n))
              (by positivity)
        _ ≤ ρ := by rw [one_mul]; exact pow_le_of_le_one hρ0.le hρ1.le hn.ne'
  have hA := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg G
  rw [← sub_eq_zero]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_norm_le_mul_pow (ρ := ρ) (A := Desingularization.NonarchimedeanAnalysis.supNorm G) hρ0.le hρ1 (fun D => ?_)
  set bx : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => D) with hbx
  set q : MvPolynomial σ Q := trunc' Q bx G with hq
  set r : MvPowerSeries σ Q := G - (q : MvPowerSeries σ Q) with hr
  have hqc : ∀ I, coeff I (q : MvPowerSeries σ Q) = if I ≤ bx then coeff I G else 0 := fun I => by
    rw [MvPolynomial.coeff_coe, hq, coeff_trunc']
  have hqB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (q : MvPowerSeries σ Q) := ⟨Desingularization.NonarchimedeanAnalysis.supNorm G, fun I => by
    rw [hqc]; split_ifs
    · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hG I
    · rw [norm_zero]; exact hA⟩
  have hrB : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs r := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hG hqB
  have hGr : G = (q : MvPowerSeries σ Q) + r := by rw [hr, add_sub_cancel]
  have hrc : ∀ I, ‖coeff I r‖ * ρ ^ I.degree ≤ Desingularization.NonarchimedeanAnalysis.supNorm G * ρ ^ (D + 1) := fun I => by
    rw [hr, map_sub, hqc]
    split_ifs with hI
    · rw [sub_self, norm_zero, zero_mul]; positivity
    · rw [sub_zero]
      obtain ⟨s, hs⟩ : ∃ s, D < I s := by
        by_contra hcon; push Not at hcon
        exact hI fun s => by simpa [hbx] using hcon s
      have hdeg : D + 1 ≤ I.degree := (Nat.succ_le_of_lt hs).trans (apply_le_degree I s)
      exact mul_le_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hG I) (pow_le_pow_of_le_one hρ0.le hρ1.le hdeg) (by positivity) hA
  have e1 : evalOneVar T₀ (subst w G) = MvPolynomial.aeval b q + evalOneVar T₀ (subst w r) := by
    rw [hGr, ← coe_substAlgHom hw0.hasSubst, map_add, coe_substAlgHom, subst_coe, evalOneVar,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hT1 _ (isBdd_subst_of_coeffsNormLeOne hw0 hw hrB), evalAt_aeval hT1 hwB]
    · rfl
    · rw [← subst_coe]; exact isBdd_subst_of_coeffsNormLeOne hw0 hw hqB
  have e2 : Desingularization.NonarchimedeanAnalysis.evalTsum b G = MvPolynomial.aeval b q + Desingularization.NonarchimedeanAnalysis.evalTsum b r := by
    rw [hGr, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hb1 hqB hrB, evalAt_coe]
  rw [e1, e2, add_sub_add_left_eq_sub, sub_eq_add_neg]
  have hgb := weightedCoeffBound_subst hρ0 hρ0.le (by positivity) hw0 hwG hrc
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · refine (norm_evalOneVar_le (by positivity) fun n => ?_).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0.le hρ1.le (Nat.le_succ D)) hA)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hTρ n) (norm_nonneg _)).trans
      (hgb n)
  · rw [norm_neg, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
    refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (by positivity) fun I => ?_).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0.le hρ1.le (Nat.le_succ D)) hA)
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree hρ0.le hbρ I) (norm_nonneg _)).trans (hrc I)

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.ArcTaylorSubstitution

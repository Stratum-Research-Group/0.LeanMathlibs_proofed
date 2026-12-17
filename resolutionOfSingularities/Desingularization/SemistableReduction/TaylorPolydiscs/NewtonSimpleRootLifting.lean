import Desingularization.SemistableReduction.TaylorPolydiscs.WeightedCoeffBound
import Desingularization.SemistableReduction.TaylorPolydiscs.GraphPointWitnessDefs
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open MvPowerSeries Desingularization.SemistableReduction.UniversalPolydiscs.NewtonIteration

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.BoundedAtRadius

section
variable {σ : Type} {R : Type u} [Field R]

lemma constantCoeff_eval (P : Polynomial (MvPowerSeries σ R)) (Y : MvPowerSeries σ R) :
    constantCoeff (P.eval Y) = (P.map (constantCoeff (σ := σ) (R := R))).eval (constantCoeff Y) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]

noncomputable def newtonStep (P : Polynomial (MvPowerSeries σ R)) (Y : MvPowerSeries σ R) :
    MvPowerSeries σ R :=
  Y - P.eval Y * (P.derivative.eval Y)⁻¹

lemma newtonStep_spec (P : Polynomial (MvPowerSeries σ R)) (θ : R)
    (h1 : (P.derivative.map (constantCoeff (σ := σ) (R := R))).eval θ ≠ 0)
    {Y : MvPowerSeries σ R} (hY : constantCoeff Y = θ) {d : ℕ} (hd : 1 ≤ d) (hP : VanishesBelowDegree d (P.eval Y)) :
    constantCoeff (newtonStep P Y) = θ ∧ VanishesBelowDegree (d + 1) (P.eval (newtonStep P Y)) ∧ VanishesBelowDegree d (newtonStep P Y - Y) := by
  set u := P.derivative.eval Y with hu
  have hu0 : constantCoeff u ≠ 0 := by rw [hu, constantCoeff_eval, hY]; exact h1
  set D := -(P.eval Y * u⁻¹) with hD
  have hOD : VanishesBelowDegree d D := by
    have := (hP.mul (vanishesBelowDegree_zero_left u⁻¹)); simpa [hD] using this.neg
  have hs : newtonStep P Y = Y + D := by rw [newtonStep, hD, sub_eq_add_neg]
  have hD1 : constantCoeff D = 0 := vanishesBelowDegree_one_iff.1 (hOD.mono hd)
  refine ⟨?_, ?_, ?_⟩
  · rw [hs, map_add, hY, hD1, add_zero]
  · obtain ⟨k, hk⟩ := Polynomial.binomExpansion P Y D
    have hlin : P.eval Y + P.derivative.eval Y * D = 0 := by
      rw [← hu, hD, mul_neg, ← mul_assoc, mul_comm u, mul_assoc, MvPowerSeries.mul_inv_cancel _ hu0,
        mul_one, add_neg_cancel]
    rw [hs, hk, hlin, zero_add]
    have h2 : VanishesBelowDegree (d + d) (D ^ 2) := by rw [pow_two]; exact hOD.mul hOD
    have := (vanishesBelowDegree_zero_left k).mul h2
    rw [zero_add] at this
    exact this.mono (by omega)
  · rw [hs, add_sub_cancel_left]; exact hOD

noncomputable def newtonSeq (P : Polynomial (MvPowerSeries σ R)) (θ : R) : ℕ → MvPowerSeries σ R
  | 0 => C θ
  | n + 1 => newtonStep P (newtonSeq P θ n)

lemma newtonSeq_spec (P : Polynomial (MvPowerSeries σ R)) (θ : R)
    (h0 : (P.map (constantCoeff (σ := σ) (R := R))).eval θ = 0)
    (h1 : (P.derivative.map (constantCoeff (σ := σ) (R := R))).eval θ ≠ 0) (n : ℕ) :
    constantCoeff (newtonSeq P θ n) = θ ∧ VanishesBelowDegree (n + 1) (P.eval (newtonSeq P θ n)) ∧
      VanishesBelowDegree (n + 1) (newtonSeq P θ (n + 1) - newtonSeq P θ n) := by
  induction n with
  | zero =>
    have hc : constantCoeff (newtonSeq P θ 0) = θ := by simp [newtonSeq]
    have hO : VanishesBelowDegree 1 (P.eval (newtonSeq P θ 0)) := vanishesBelowDegree_one_iff.2 (by rw [constantCoeff_eval, hc]; exact h0)
    exact ⟨hc, hO, (newtonStep_spec P θ h1 hc le_rfl hO).2.2⟩
  | succ n ih =>
    obtain ⟨hc, hO, -⟩ := ih
    obtain ⟨hc', hO', -⟩ := newtonStep_spec P θ h1 hc (by omega) hO
    exact ⟨hc', hO', (newtonStep_spec P θ h1 hc' (by omega) hO').2.2⟩

lemma newtonSeq_sub_vanishesBelowDegree (P : Polynomial (MvPowerSeries σ R)) (θ : R)
    (h0 : (P.map (constantCoeff (σ := σ) (R := R))).eval θ = 0)
    (h1 : (P.derivative.map (constantCoeff (σ := σ) (R := R))).eval θ ≠ 0) (n k : ℕ) :
    VanishesBelowDegree (n + 1) (newtonSeq P θ (n + k) - newtonSeq P θ n) := by
  induction k with
  | zero => simpa using vanishesBelowDegree_zero (n + 1)
  | succ k ih =>
    have h := (newtonSeq_spec P θ h0 h1 (n + k)).2.2
    have : newtonSeq P θ (n + (k + 1)) - newtonSeq P θ n =
        (newtonSeq P θ (n + k + 1) - newtonSeq P θ (n + k)) + (newtonSeq P θ (n + k) - newtonSeq P θ n) := by
      rw [← add_assoc]; ring
    rw [this]; exact (h.mono (by omega)).add ih

theorem exists_eval_eq_zero_of_simple_root (P : Polynomial (MvPowerSeries σ R)) (θ : R)
    (h0 : (P.map (constantCoeff (σ := σ) (R := R))).eval θ = 0)
    (h1 : (P.derivative.map (constantCoeff (σ := σ) (R := R))).eval θ ≠ 0) :
    ∃ Y : MvPowerSeries σ R, constantCoeff Y = θ ∧ P.eval Y = 0 := by
  let Y : MvPowerSeries σ R := fun I => coeff I (newtonSeq P θ (I.degree + 1))
  have hY : ∀ n, VanishesBelowDegree n (Y - newtonSeq P θ n) := by
    intro n J hJ
    rw [map_sub, sub_eq_zero]
    show coeff J (newtonSeq P θ (J.degree + 1)) = coeff J (newtonSeq P θ n)
    rcases le_total (J.degree + 1) n with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      have := newtonSeq_sub_vanishesBelowDegree P θ h0 h1 (J.degree + 1) k J (by omega)
      rw [map_sub, sub_eq_zero] at this; exact this.symm
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
      have := newtonSeq_sub_vanishesBelowDegree P θ h0 h1 n k J (by omega)
      rw [map_sub, sub_eq_zero, ← hk] at this; exact this
  refine ⟨Y, ?_, ?_⟩
  · have := hY 1 0 (by simp)
    rw [map_sub, sub_eq_zero, coeff_zero_eq_constantCoeff_apply] at this
    rw [this, coeff_zero_eq_constantCoeff_apply]; exact (newtonSeq_spec P θ h0 h1 1).1
  · refine eq_of_forall_vanishesBelowDegree_sub fun n => ?_
    rw [sub_zero]
    obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub Y (newtonSeq P θ n) P
    have h2 : VanishesBelowDegree n (P.eval Y - P.eval (newtonSeq P θ n)) := by
      rw [hc]; simpa using (hY n).mul (vanishesBelowDegree_zero_left c)
    have h3 := ((newtonSeq_spec P θ h0 h1 n).2.1).mono (Nat.le_succ n)
    simpa using h2.add h3
end

section
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem map_evalAt_eq_cmp {j : ℕ} {K R : Type u} [NormedField K] [NormedField R]
    (φ : K →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j R) (hc : ∀ J, Continuous fun y => coeff J (φ y)) (z : Fin j → K)
    (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j K) (f' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j R) (hf : ∀ I, φ (coeff I f) = C (coeff I f'))
    (hs : Summable fun I : Fin j →₀ ℕ => coeff I f * I.prod fun m e => z m ^ e) :
    φ (Desingularization.NonarchimedeanAnalysis.evalTsum z f) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => φ (z m)) f' := by
  ext J
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]
  let g : K →+ R := (coeff J : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j R →ₗ[R] R).toAddMonoidHom.comp φ.toAddMonoidHom
  have hg : Continuous g := hc J
  have h := hs.hasSum.map g hg
  refine (h.tsum_eq.symm.trans ?_)
  congr 1; funext I
  simp only [Function.comp_apply, g, AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe,
    RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_mul, hf, coeff_C_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst]
  congr 2; simp only [Finsupp.prod, map_prod, map_pow]

variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

theorem cmp_C_add_eq_cmp_cmp_recentre {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f)
    {Z : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h0 : ∀ m, constantCoeff (Z m) = 0) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => C (a m) + Z m) f = Desingularization.NonarchimedeanAnalysis.Polydisc.comp Z (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) f) := by
  classical
  obtain ⟨ρ, hρ0, hρ1, hr⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  have hadm := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst (P := P) hρ1.le hr
  have hsum : ∀ K, Summable fun I => coeff I f * coeff K (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a) I) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_coeff_monomialSubst hadm hρ0 hρ1 hf
  ext J
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]
  set S := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le (σ := Fin j) J.degree).toFinset with hS
  have hK : ∀ K ∉ S, coeff J (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst Z K) = 0 := fun K hK' => by
    rw [hS, Set.Finite.mem_toFinset] at hK'
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_monomialSubst h0 K J (lt_of_not_ge hK')
  have hK' : ∀ (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp Z g) = ∑ K ∈ S, coeff K g * coeff J (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst Z K) :=
    fun g => by
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]; exact tsum_eq_sum (fun K hK2 => by rw [hK K hK2, mul_zero])
  conv_rhs => rw [tsum_eq_sum (s := S) (fun K hK2 => by rw [hK K hK2, mul_zero])]
  simp_rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a), ← tsum_mul_right]
  rw [← Summable.tsum_finsetSum (fun K _ => (hsum K).mul_right _)]
  congr 1; funext I
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  rw [← hK']
  have hZ : HasSubst Z := hasSubst_of_constantCoeff_zero h0
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, ← coe_substAlgHom hZ]
  simp only [Finsupp.prod, map_prod, map_pow]
  refine congrArg (coeff J) (Finset.prod_congr rfl fun m _ => ?_)
  congr 1
  rw [coe_substAlgHom]
  show _ = subst Z (C (a m) + X m)
  rw [subst_add hZ, subst_X hZ, subst_C]
end

end Desingularization.SemistableReduction.UniversalPolydiscs.BoundedAtRadius

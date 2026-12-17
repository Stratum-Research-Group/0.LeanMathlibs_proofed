import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.SubstitutionWeight
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.GaussPointFiniteness
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.HullDynamics.NewtonInversion

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.LocalBoundedness

section
variable {σ : Type} {R : Type u} [Field R]

lemma constantCoeff_eval (P : Polynomial (MvPowerSeries σ R)) (Y : MvPowerSeries σ R) :
    constantCoeff (P.eval Y) = (P.map (constantCoeff (σ := σ) (R := R))).eval (constantCoeff Y) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]

noncomputable def heightIncrement (P : Polynomial (MvPowerSeries σ R)) (Y : MvPowerSeries σ R) :
    MvPowerSeries σ R :=
  Y - P.eval Y * (P.derivative.eval Y)⁻¹

lemma henselStep_spec (P : Polynomial (MvPowerSeries σ R)) (θ : R)
    (h1 : (P.derivative.map (constantCoeff (σ := σ) (R := R))).eval θ ≠ 0)
    {Y : MvPowerSeries σ R} (hY : constantCoeff Y = θ) {d : ℕ} (hd : 1 ≤ d) (hP : Order d (P.eval Y)) :
    constantCoeff (heightIncrement P Y) = θ ∧ Order (d + 1) (P.eval (heightIncrement P Y)) ∧ Order d (heightIncrement P Y - Y) := by
  set u := P.derivative.eval Y with hu
  have hu0 : constantCoeff u ≠ 0 := by rw [hu, constantCoeff_eval, hY]; exact h1
  set D := -(P.eval Y * u⁻¹) with hD
  have hOD : Order d D := by
    have := (hP.mul (Desingularization.SemistableReduction.RegularModels.HullDynamics.NewtonInversion.order_zero u⁻¹)); simpa [hD] using this.neg
  have hs : heightIncrement P Y = Y + D := by rw [heightIncrement, hD, sub_eq_add_neg]
  have hD1 : constantCoeff D = 0 := order_eq_one_iff.1 (hOD.mono hd)
  refine ⟨?_, ?_, ?_⟩
  · rw [hs, map_add, hY, hD1, add_zero]
  · obtain ⟨k, hk⟩ := Polynomial.binomExpansion P Y D
    have hlin : P.eval Y + P.derivative.eval Y * D = 0 := by
      rw [← hu, hD, mul_neg, ← mul_assoc, mul_comm u, mul_assoc, MvPowerSeries.mul_inv_cancel _ hu0,
        mul_one, add_neg_cancel]
    rw [hs, hk, hlin, zero_add]
    have h2 : Order (d + d) (D ^ 2) := by rw [pow_two]; exact hOD.mul hOD
    have := (Desingularization.SemistableReduction.RegularModels.HullDynamics.NewtonInversion.order_zero k).mul h2
    rw [zero_add] at this
    exact this.mono (by omega)
  · rw [hs, add_sub_cancel_left]; exact hOD

noncomputable def heightSequence (P : Polynomial (MvPowerSeries σ R)) (θ : R) : ℕ → MvPowerSeries σ R
  | 0 => C θ
  | n + 1 => heightIncrement P (heightSequence P θ n)

lemma henselSequence_spec (P : Polynomial (MvPowerSeries σ R)) (θ : R)
    (h0 : (P.map (constantCoeff (σ := σ) (R := R))).eval θ = 0)
    (h1 : (P.derivative.map (constantCoeff (σ := σ) (R := R))).eval θ ≠ 0) (n : ℕ) :
    constantCoeff (heightSequence P θ n) = θ ∧ Order (n + 1) (P.eval (heightSequence P θ n)) ∧
      Order (n + 1) (heightSequence P θ (n + 1) - heightSequence P θ n) := by
  induction n with
  | zero =>
    have hc : constantCoeff (heightSequence P θ 0) = θ := by simp [heightSequence]
    have hO : Order 1 (P.eval (heightSequence P θ 0)) := order_eq_one_iff.2 (by rw [constantCoeff_eval, hc]; exact h0)
    exact ⟨hc, hO, (henselStep_spec P θ h1 hc le_rfl hO).2.2⟩
  | succ n ih =>
    obtain ⟨hc, hO, -⟩ := ih
    obtain ⟨hc', hO', -⟩ := henselStep_spec P θ h1 hc (by omega) hO
    exact ⟨hc', hO', (henselStep_spec P θ h1 hc' (by omega) hO').2.2⟩

lemma cauchySeq_henselSequence (P : Polynomial (MvPowerSeries σ R)) (θ : R)
    (h0 : (P.map (constantCoeff (σ := σ) (R := R))).eval θ = 0)
    (h1 : (P.derivative.map (constantCoeff (σ := σ) (R := R))).eval θ ≠ 0) (n k : ℕ) :
    Order (n + 1) (heightSequence P θ (n + k) - heightSequence P θ n) := by
  induction k with
  | zero => simpa using order_of_eq_zero (n + 1)
  | succ k ih =>
    have h := (henselSequence_spec P θ h0 h1 (n + k)).2.2
    have : heightSequence P θ (n + (k + 1)) - heightSequence P θ n =
        (heightSequence P θ (n + k + 1) - heightSequence P θ (n + k)) + (heightSequence P θ (n + k) - heightSequence P θ n) := by
      rw [← add_assoc]; ring
    rw [this]; exact (h.mono (by omega)).add ih

theorem exists_root_hensel (P : Polynomial (MvPowerSeries σ R)) (θ : R)
    (h0 : (P.map (constantCoeff (σ := σ) (R := R))).eval θ = 0)
    (h1 : (P.derivative.map (constantCoeff (σ := σ) (R := R))).eval θ ≠ 0) :
    ∃ Y : MvPowerSeries σ R, constantCoeff Y = θ ∧ P.eval Y = 0 := by
  let Y : MvPowerSeries σ R := fun I => coeff I (heightSequence P θ (I.degree + 1))
  have hY : ∀ n, Order n (Y - heightSequence P θ n) := by
    intro n J hJ
    rw [map_sub, sub_eq_zero]
    show coeff J (heightSequence P θ (J.degree + 1)) = coeff J (heightSequence P θ n)
    rcases le_total (J.degree + 1) n with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      have := cauchySeq_henselSequence P θ h0 h1 (J.degree + 1) k J (by omega)
      rw [map_sub, sub_eq_zero] at this; exact this.symm
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
      have := cauchySeq_henselSequence P θ h0 h1 n k J (by omega)
      rw [map_sub, sub_eq_zero, ← hk] at this; exact this
  refine ⟨Y, ?_, ?_⟩
  · have := hY 1 0 (by simp)
    rw [map_sub, sub_eq_zero, coeff_zero_eq_constantCoeff_apply] at this
    rw [this, coeff_zero_eq_constantCoeff_apply]; exact (henselSequence_spec P θ h0 h1 1).1
  · refine eq_of_order fun n => ?_
    rw [sub_zero]
    obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub Y (heightSequence P θ n) P
    have h2 : Order n (P.eval Y - P.eval (heightSequence P θ n)) := by
      rw [hc]; simpa using (hY n).mul (Desingularization.SemistableReduction.RegularModels.HullDynamics.NewtonInversion.order_zero c)
    have h3 := ((henselSequence_spec P θ h0 h1 n).2.1).mono (Nat.le_succ n)
    simpa using h2.add h3
end

section
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

theorem map_eval {j : ℕ} {K R : Type u} [NormedField K] [NormedField R]
    (φ : K →+* GlobalFrames.series j R) (hc : ∀ J, Continuous fun y => coeff J (φ y)) (z : Fin j → K)
    (f : GlobalFrames.series j K) (f' : GlobalFrames.series j R) (hf : ∀ I, φ (coeff I f) = C (coeff I f'))
    (hs : Summable fun I : Fin j →₀ ℕ => coeff I f * I.prod fun m e => z m ^ e) :
    φ (evalAt z f) = GlobalFrames.comparison (fun m => φ (z m)) f' := by
  ext J
  rw [coeff_comp]
  let g : K →+ R := (coeff J : GlobalFrames.series j R →ₗ[R] R).toAddMonoidHom.comp φ.toAddMonoidHom
  have hg : Continuous g := hc J
  have h := hs.hasSum.map g hg
  refine (h.tsum_eq.symm.trans ?_)
  congr 1; funext I
  simp only [Function.comp_apply, g, AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe,
    RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, map_mul, hf, coeff_C_mul, monomialSet]
  congr 2; simp only [Finsupp.prod, map_prod, map_pow]

variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

theorem comp_recenter {a : Fin j → P} (ha : GlobalFrames.IsInDomain a) {f : GlobalFrames.series j P} (hf : IsBounded f)
    {Z : Fin j → GlobalFrames.series j P} (h0 : ∀ m, constantCoeff (Z m) = 0) :
    GlobalFrames.comparison (fun m => C (a m) + Z m) f = GlobalFrames.comparison Z (GlobalFrames.comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a) f) := by
  classical
  obtain ⟨ρ, hρ0, hρ1, hr⟩ := exists_radius ha
  have hadm := isAdmissible_recenter (P := P) hρ1.le hr
  have hsum : ∀ K, Summable fun I => coeff I f * coeff K (monomialSet (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a) I) :=
    summable_comp hadm hρ0 hρ1 hf
  ext J
  rw [coeff_comp, coeff_comp]
  set S := (finite_setOf_degree_le (σ := Fin j) J.degree).toFinset with hS
  have hK : ∀ K ∉ S, coeff J (monomialSet Z K) = 0 := fun K hK' => by
    rw [hS, Set.Finite.mem_toFinset] at hK'
    exact support_monomial h0 K J (lt_of_not_ge hK')
  have hK' : ∀ (g : GlobalFrames.series j P), coeff J (GlobalFrames.comparison Z g) = ∑ K ∈ S, coeff K g * coeff J (monomialSet Z K) :=
    fun g => by
      rw [coeff_comp]; exact tsum_eq_sum (fun K hK2 => by rw [hK K hK2, mul_zero])
  conv_rhs => rw [tsum_eq_sum (s := S) (fun K hK2 => by rw [hK K hK2, mul_zero])]
  simp_rw [coeff_comp (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter a), ← tsum_mul_right]
  rw [← Summable.tsum_finsetSum (fun K _ => (hsum K).mul_right _)]
  congr 1; funext I
  simp_rw [mul_assoc, ← Finset.mul_sum]
  congr 1
  rw [← hK']
  have hZ : HasSubst Z := hasSubst_of_constantCoeff_zero h0
  rw [comp_eq_subst h0, monomialSet, monomialSet, ← coe_substAlgHom hZ]
  simp only [Finsupp.prod, map_prod, map_pow]
  refine congrArg (coeff J) (Finset.prod_congr rfl fun m _ => ?_)
  congr 1
  rw [coe_substAlgHom]
  show _ = subst Z (C (a m) + X m)
  rw [subst_add hZ, subst_X hZ, subst_C]
end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.LocalBoundedness

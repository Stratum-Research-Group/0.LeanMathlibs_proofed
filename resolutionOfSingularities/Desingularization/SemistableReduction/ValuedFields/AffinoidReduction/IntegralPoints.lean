import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.PointLift
open Filter
open scoped Topology

universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.QuadraticExtensionCompletion
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma norm_le_one_of_root (p : Polynomial Q) (hp : p.Monic) (hc : ∀ i, ‖p.coeff i‖ ≤ 1) {x : Q}
    (hx : p.eval x = 0) : ‖x‖ ≤ 1 := by
  by_contra h
  push Not at h
  set n := p.natDegree with hn
  have hsum := Polynomial.eval_eq_sum_range (p := p) x
  rw [Finset.sum_range_succ, ← hn, hp.coeff_natDegree, one_mul, hx] at hsum
  have hxn : x ^ n = -∑ i ∈ Finset.range n, p.coeff i * x ^ i := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hsum.symm
  have h1 : (1 : ℝ) ≤ ‖x‖ := h.le
  have hlt : ‖∑ i ∈ Finset.range n, p.coeff i * x ^ i‖ < ‖x‖ ^ n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0, Finset.sum_range_zero, norm_zero, pow_zero]; exact one_pos
    · refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (C := ‖x‖ ^ (n - 1)) (by positivity) fun i hi => ?_) ?_
      · rw [norm_mul, norm_pow]
        calc ‖p.coeff i‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ (n - 1) :=
              mul_le_mul (hc i) (pow_le_pow_right₀ h1
                (Nat.le_sub_one_of_lt (Finset.mem_range.1 hi))) (by positivity) zero_le_one
          _ = ‖x‖ ^ (n - 1) := one_mul _
      · exact pow_lt_pow_right₀ h (Nat.sub_lt hpos one_pos)
  have := congrArg norm hxn
  rw [norm_neg, norm_pow] at this
  linarith

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {m : ℕ}

abbrev targetRing (m : ℕ) (Q : Type u) [NormedField Q] [IsUltrametricDist Q] :=
  ↥(HullDynamics.HullPoints.restrict (Fin m) Q)

lemma coe_algebraMap (a : Q) : ((algebraMap Q (targetRing m Q) a : targetRing m Q) : GlobalFrames.series m Q) = MvPowerSeries.C a := by
  show algebraMap Q (MvPowerSeries (Fin m) Q) a = _
  rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

noncomputable def heightComparison (τ : Fin m → GlobalFrames.series m Q) (hτ : ∀ l, IntegralityCondition (τ l)) (hτR : ∀ l, IsRestricted (τ l)) :
    targetRing m Q →+* targetRing m Q where
  toFun c := ⟨GlobalFrames.comparison τ c, HullDynamics.HullPoints.isRestricted_comp hτ hτR c.2⟩
  map_one' := Subtype.ext (comp_one τ)
  map_mul' a b := Subtype.ext (HullDynamics.HullPoints.comp_mul hτ a.2 b.2)
  map_zero' := Subtype.ext (HullDynamics.HullPoints.comp_zero τ)
  map_add' a b := Subtype.ext (HullDynamics.HullPoints.comp_add hτ a.2 b.2)

variable {τ : Fin m → GlobalFrames.series m Q} {hτ : ∀ l, IntegralityCondition (τ l)} {hτR : ∀ l, IsRestricted (τ l)}

lemma comp_coe (c : targetRing m Q) : (heightComparison τ hτ hτR c : GlobalFrames.series m Q) = GlobalFrames.comparison τ c := rfl

lemma comp_algebraMap (a : Q) : heightComparison τ hτ hτR (algebraMap Q (targetRing m Q) a) = algebraMap Q (targetRing m Q) a :=
  Subtype.ext (by rw [comp_coe, coe_algebraMap, comp_C])

def integralSubring (m : ℕ) (Q : Type u) [NormedField Q] [IsUltrametricDist Q] : Subring (targetRing m Q) where
  carrier := {c | Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (c : GlobalFrames.series m Q) ≤ 1}
  one_mem' := by show Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (1 : GlobalFrames.series m Q) ≤ 1; rw [supNorm_one]
  mul_mem' {a b} ha hb := by
    show Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm ((a : GlobalFrames.series m Q) * (b : GlobalFrames.series m Q)) ≤ 1
    exact (supNorm_mul_le (HullDynamics.HullPoints.IsRestricted.hasBoundedCoeffs a.2) (HullDynamics.HullPoints.IsRestricted.hasBoundedCoeffs b.2)).trans
      (mul_le_one₀ ha (supNorm_nonneg _) hb)
  zero_mem' := by show Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (0 : GlobalFrames.series m Q) ≤ 1; rw [supNorm_zero]; exact zero_le_one
  add_mem' {a b} ha hb := by
    show Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm ((a : GlobalFrames.series m Q) + (b : GlobalFrames.series m Q)) ≤ 1
    exact (supNorm_add_le (HullDynamics.HullPoints.IsRestricted.hasBoundedCoeffs a.2) (HullDynamics.HullPoints.IsRestricted.hasBoundedCoeffs b.2)).trans
      (max_le ha hb)
  neg_mem' {a} ha := by show Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (-(a : GlobalFrames.series m Q)) ≤ 1; rw [supNorm_neg]; exact ha

open Polynomial in
theorem exists_det_annihilator {B A : Type u} [CommRing B] [CommRing A] [Algebra B A] {s : ℕ} (b : Fin s → A)
    (f : A) (h1 : (1 : A) ∈ Submodule.span B (Set.range b))
    (hf : ∀ i, f * b i ∈ Submodule.span B (Set.range b)) : ∃ p : B[X], p.Monic ∧ aeval f p = 0 := by
  set Mo := Submodule.span B (Set.range b) with hMo
  have hfm : ∀ x ∈ Mo, f * x ∈ Mo := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hf i
    | zero => rw [mul_zero]; exact Mo.zero_mem
    | add x y _ _ hx hy => rw [mul_add]; exact Mo.add_mem hx hy
    | smul a x _ hx =>
      have : f * a • x = a • (f * x) := by rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm]
      rw [this]; exact Mo.smul_mem a hx
  let Lf : Mo →ₗ[B] Mo :=
    { toFun := fun x => ⟨f * x, hfm x x.2⟩
      map_add' := fun x y => Subtype.ext (by simp [mul_add])
      map_smul' := fun a x => Subtype.ext (by
        simp only [SetLike.val_smul, RingHom.id_apply]
        rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm]) }
  have hLf : ∀ x : Mo, ((Lf x : Mo) : A) = f * x := fun _ => rfl
  have : Module.Finite B Mo := Module.Finite.span_of_finite B (Set.finite_range b)
  obtain ⟨p, hpm, hp⟩ := LinearMap.exists_monic_and_aeval_eq_zero B Lf
  have key : ∀ (p : B[X]) (x : Mo), ((aeval Lf p x : Mo) : A) = aeval f p * x := by
    intro p
    induction p using Polynomial.induction_on with
    | C a => intro x; simp [Algebra.smul_def]
    | add p₁ p₂ h₁ h₂ => intro x; rw [map_add, map_add, LinearMap.add_apply, Submodule.coe_add,
        h₁, h₂, add_mul]
    | monomial n a ih =>
      intro x
      have e1 : aeval Lf (C a * X ^ (n + 1)) = aeval Lf (C a * X ^ n) * Lf := by
        rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
      have e2 : aeval f (C a * X ^ (n + 1)) = aeval f (C a * X ^ n) * f := by
        rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
      rw [e1, Module.End.mul_apply, ih, hLf, e2, mul_assoc]
  refine ⟨p, hpm, ?_⟩
  have := key p ⟨1, h1⟩
  rw [hp, LinearMap.zero_apply, mul_one] at this
  exact this.symm

open Polynomial in
theorem isContraction_one {s : ℕ} (b : Fin s → targetRing m Q) (hb : ∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (b i : GlobalFrames.series m Q) ≤ 1)
    (hspan : ∀ f : targetRing m Q, ∃ c : Fin s → targetRing m Q, (∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (c i : GlobalFrames.series m Q) ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : GlobalFrames.series m Q)) ∧
      f = ∑ i, heightComparison τ hτ hτR (c i) * b i)
    (q : targetRing m Q →+* Q) (hqc : ∀ c ∈ integralSubring m Q, ‖q (heightComparison τ hτ hτR c)‖ ≤ 1)
    (f : targetRing m Q) (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : GlobalFrames.series m Q) ≤ 1) : ‖q f‖ ≤ 1 := by
  classical
  set Bo : Subring (targetRing m Q) := (integralSubring m Q).map (heightComparison τ hτ hτR) with hBo
  let _ : Algebra Bo (targetRing m Q) := Bo.subtype.toAlgebra
  have halg : ∀ x : Bo, algebraMap Bo (targetRing m Q) x = x := fun _ => rfl
  have hmemBo : ∀ c ∈ integralSubring m Q, heightComparison τ hτ hτR c ∈ Bo := fun c hc => ⟨c, hc, rfl⟩
  have hspanMo : ∀ g : targetRing m Q, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (g : GlobalFrames.series m Q) ≤ 1 → g ∈ Submodule.span Bo (Set.range b) := by
    intro g hg
    obtain ⟨c, hc, rfl⟩ := hspan g
    refine Submodule.sum_mem _ fun i _ => ?_
    have : heightComparison τ hτ hτR (c i) * b i = (⟨_, hmemBo (c i) ((hc i).trans hg)⟩ : Bo) • b i := by
      rw [Algebra.smul_def]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨p, hpm, hz⟩ := exists_det_annihilator b f (hspanMo 1 (by show Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (1 : GlobalFrames.series m Q) ≤ 1; rw [supNorm_one]))
    fun i => hspanMo _ ((supNorm_mul_le (HullDynamics.HullPoints.IsRestricted.hasBoundedCoeffs f.2)
        (HullDynamics.HullPoints.IsRestricted.hasBoundedCoeffs (b i).2)).trans (mul_le_one₀ hf (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.supNorm_nonneg _) (hb i)))
  have hq0 : (p.map (q.comp (algebraMap Bo (targetRing m Q)))).eval (q f) = 0 := by
    rw [Polynomial.eval_map, ← hom_eval₂, ← aeval_def, hz, map_zero]
  refine norm_le_one_of_root _ (hpm.map _) (fun i => ?_) hq0
  rw [coeff_map]
  obtain ⟨c, hc, hce⟩ := (p.coeff i).2
  rw [RingHom.comp_apply, halg, ← hce]
  exact hqc c hc

lemma norm_sub_le_max_of_nonarchimedean (x y : Q) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]; exact IsUltrametricDist.norm_add_le_max _ _

theorem isContraction_of_forall (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) (q : targetRing m Q →+* Q)
    (hqa : ∀ a, q (algebraMap Q (targetRing m Q) a) = a)
    (h1 : ∀ f : targetRing m Q, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : GlobalFrames.series m Q) ≤ 1 → ‖q f‖ ≤ 1)
    (f : targetRing m Q) : ‖q f‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : GlobalFrames.series m Q) := by
  by_cases hf0 : f = 0
  · rw [hf0, map_zero, norm_zero]; exact supNorm_nonneg _
  have hbd := HullDynamics.HullPoints.IsRestricted.hasBoundedCoeffs f.2
  have hpos : 0 < Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : GlobalFrames.series m Q) := supNorm_pos hbd (fun h => hf0 (Subtype.ext h))
  obtain ⟨a, ha⟩ := honto _ hpos.le
  have ha0 : a ≠ 0 := by rintro rfl; rw [norm_zero] at ha; linarith
  set g : targetRing m Q := algebraMap Q (targetRing m Q) a⁻¹ * f with hg_def
  have hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (g : GlobalFrames.series m Q) ≤ 1 := by
    have : (g : GlobalFrames.series m Q) = a⁻¹ • (f : GlobalFrames.series m Q) := by
      show ((algebraMap Q (targetRing m Q) a⁻¹ : targetRing m Q) : GlobalFrames.series m Q) * f = _
      rw [coe_algebraMap, MvPowerSeries.smul_eq_C_mul]
    rw [this, supNorm_smul _ hbd, norm_inv, ha, inv_mul_cancel₀ hpos.ne']
  have hfg : f = algebraMap Q (targetRing m Q) a * g := by
    rw [hg_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha0, map_one, one_mul]
  calc ‖q f‖ = ‖q (algebraMap Q (targetRing m Q) a * g)‖ := by rw [← hfg]
    _ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : GlobalFrames.series m Q) * ‖q g‖ := by rw [map_mul, hqa, norm_mul, ha]
    _ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : GlobalFrames.series m Q) := mul_le_of_le_one_right hpos.le (h1 g hg)

theorem eq_eval (q : targetRing m Q →+* Q) (hqa : ∀ a, q (algebraMap Q (targetRing m Q) a) = a)
    (hq : ∀ f : targetRing m Q, ‖q f‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : GlobalFrames.series m Q)) (f : targetRing m Q) :
    q f = evalAt (fun l => q ⟨MvPowerSeries.X l, HullDynamics.HullPoints.isRestricted_X l⟩) (f : GlobalFrames.series m Q) := by
  set z : Fin m → Q := fun l => q ⟨MvPowerSeries.X l, HullDynamics.HullPoints.isRestricted_X l⟩ with hz_def
  have hz : ∀ l, ‖z l‖ ≤ 1 := fun l => (hq _).trans (supNorm_X l).le
  let ιP : MvPolynomial (Fin m) Q →+* targetRing m Q :=
    (MvPolynomial.coeToMvPowerSeries.ringHom).codRestrict (HullDynamics.HullPoints.restrict (Fin m) Q)
      (fun p => HullDynamics.HullPoints.isRestricted_coe p)
  have hιP : ∀ p, ((ιP p : targetRing m Q) : GlobalFrames.series m Q) = (p : MvPowerSeries (Fin m) Q) := fun _ => rfl
  have hpoly : q.comp ιP = MvPolynomial.eval z := by
    apply MvPolynomial.ringHom_ext
    · intro a
      have : ιP (MvPolynomial.C a) = algebraMap Q (targetRing m Q) a :=
        Subtype.ext (by rw [hιP, coe_algebraMap, MvPolynomial.coe_C])
      simp only [RingHom.coe_comp, Function.comp_apply, this, hqa, MvPolynomial.eval_C]
    · intro l
      have : ιP (MvPolynomial.X l) = ⟨MvPowerSeries.X l, HullDynamics.HullPoints.isRestricted_X l⟩ :=
        Subtype.ext (by rw [hιP, MvPolynomial.coe_X])
      simp only [RingHom.coe_comp, Function.comp_apply, this, MvPolynomial.eval_X, hz_def]
  refine sub_eq_zero.1 (HullDynamics.HullPoints.eq_zero_of_norm_lt (B := 1) (fun ε hε => ?_))
  obtain ⟨p, hp, -⟩ := HullDynamics.HullPoints.exists_polynomial_approx f.2 hε
  have hle : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm ((f : GlobalFrames.series m Q) - (p : GlobalFrames.series m Q)) ≤ ε := supNorm_le hε.le fun I => (hp I).le
  have e1 : q f - evalAt z f = q (f - ιP p) - evalAt z ((f : GlobalFrames.series m Q) - (p : GlobalFrames.series m Q)) := by
    rw [map_sub, Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedDegreeApproximation.eval_sub hz f.2 (HullDynamics.HullPoints.isRestricted_coe p),
      HullDynamics.HullPoints.evalAt_coe, ← RingHom.comp_apply q ιP, hpoly]
    ring
  rw [e1, mul_one]
  refine (norm_sub_le_max_of_nonarchimedean _ _).trans (max_le ?_ ?_)
  · exact (hq _).trans hle
  · exact (HullDynamics.HullPoints.norm_evalAt_le hz (hasBoundedCoeffs_sub (HullDynamics.HullPoints.IsRestricted.hasBoundedCoeffs f.2)
      (HullDynamics.HullPoints.IsRestricted.hasBoundedCoeffs (HullDynamics.HullPoints.isRestricted_coe p)))).trans hle

theorem exists_point_over [IsAlgClosed Q] (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r)
    (τ : Fin m → GlobalFrames.series m Q) (hτ : ∀ l, IntegralityCondition (τ l)) (hτR : ∀ l, IsRestricted (τ l))
    {s : ℕ} (b : Fin s → targetRing m Q) (hb : ∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (b i : GlobalFrames.series m Q) ≤ 1)
    (hspan : ∀ f : targetRing m Q, ∃ c : Fin s → targetRing m Q,
      (∀ i, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (c i : GlobalFrames.series m Q) ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f : GlobalFrames.series m Q)) ∧ f = ∑ i, heightComparison τ hτ hτR (c i) * b i)
    (Y : targetRing m Q) (d : ℕ) (F : ℕ → targetRing m Q)
    (hrel : Y ^ d + ∑ i ∈ Finset.range d, heightComparison τ hτ hτR (F i) * Y ^ i = 0)
    (hker : ∀ g : ℕ → targetRing m Q, ∑ i ∈ Finset.range d, heightComparison τ hτ hτR (g i) * Y ^ i = 0 →
      ∀ i < d, g i = 0)
    (ω₀ : Fin m → Q) (hω : ∀ l, ‖ω₀ l‖ ≤ 1) (ρ₀ : Q)
    (hroot : ρ₀ ^ d + ∑ i ∈ Finset.range d, evalAt ω₀ (F i : GlobalFrames.series m Q) * ρ₀ ^ i = 0) :
    ∃ z : Fin m → Q, (∀ l, ‖z l‖ ≤ 1) ∧ (∀ l, evalAt z (τ l) = ω₀ l) ∧
      evalAt z (Y : GlobalFrames.series m Q) = ρ₀ := by
  set ev₀ := HullDynamics.HullPoints.evalRing ω₀ hω with hev₀
  have hev : ∀ a, ev₀ (algebraMap Q (targetRing m Q) a) = a := fun a => by
    rw [hev₀, HullDynamics.HullPoints.evalRingHom_apply, coe_algebraMap, eval_C]
  obtain ⟨q, hqa, hqc, hqY⟩ := exists_lift_point (heightComparison τ hτ hτR) comp_algebraMap ev₀ hev Y ρ₀ d F hrel hker
    hroot b (fun f => (hspan f).imp fun c h => h.2)
  have hq1 := isContraction_one b hb hspan q (fun c hc => by
    rw [hqc, hev₀, HullDynamics.HullPoints.evalRingHom_apply]
    exact (HullDynamics.HullPoints.norm_evalAt_le hω (HullDynamics.HullPoints.IsRestricted.hasBoundedCoeffs c.2)).trans hc)
  have hq := isContraction_of_forall honto q hqa hq1
  refine ⟨fun l => q ⟨MvPowerSeries.X l, HullDynamics.HullPoints.isRestricted_X l⟩,
    fun l => (hq _).trans (supNorm_X l).le, fun l => ?_, ?_⟩
  · have e : (⟨τ l, hτR l⟩ : targetRing m Q) = heightComparison τ hτ hτR ⟨MvPowerSeries.X l, HullDynamics.HullPoints.isRestricted_X l⟩ :=
      Subtype.ext (by rw [comp_coe]; exact (comp_X τ l).symm)
    have := eq_eval q hqa hq ⟨τ l, hτR l⟩
    rw [← this, e, hqc, hev₀, HullDynamics.HullPoints.evalRingHom_apply]
    exact eval_X ω₀ l
  · rw [← eq_eval q hqa hq Y, hqY]

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.QuadraticExtensionCompletion

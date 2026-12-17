import Desingularization.SemistableReduction.InitialFrames.FiniteAdjoinExtension
open Filter
open scoped Topology

universe u

namespace Desingularization.SemistableReduction.AffinoidFrames.PointSpecialization
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma norm_le_one_of_monic_eval_eq_zero (p : Polynomial Q) (hp : p.Monic) (hc : ∀ i, ‖p.coeff i‖ ≤ 1) {x : Q}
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

abbrev TateAlgebra (m : ℕ) (Q : Type u) [NormedField Q] [IsUltrametricDist Q] :=
  ↥(UniversalPolydiscs.TateAlgebraEvaluation.tateAlgebra (Fin m) Q)

lemma coe_algebraMap (a : Q) : ((algebraMap Q (TateAlgebra m Q) a : TateAlgebra m Q) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) = MvPowerSeries.C a := by
  show algebraMap Q (MvPowerSeries (Fin m) Q) a = _
  rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

noncomputable def compRingHom (τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) (hτ : ∀ l, CoeffsNormLeOne (τ l)) (hτR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (τ l)) :
    TateAlgebra m Q →+* TateAlgebra m Q where
  toFun c := ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ c, UniversalPolydiscs.TateAlgebraEvaluation.isRestricted_comp hτ hτR c.2⟩
  map_one' := Subtype.ext (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_one τ)
  map_mul' a b := Subtype.ext (UniversalPolydiscs.TateAlgebraEvaluation.comp_mul hτ a.2 b.2)
  map_zero' := Subtype.ext (UniversalPolydiscs.TateAlgebraEvaluation.comp_zero τ)
  map_add' a b := Subtype.ext (UniversalPolydiscs.TateAlgebraEvaluation.comp_add hτ a.2 b.2)

variable {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q} {hτ : ∀ l, CoeffsNormLeOne (τ l)} {hτR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (τ l)}

lemma coe_compRingHom (c : TateAlgebra m Q) : (compRingHom τ hτ hτR c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ c := rfl

lemma compRingHom_algebraMap (a : Q) : compRingHom τ hτ hτR (algebraMap Q (TateAlgebra m Q) a) = algebraMap Q (TateAlgebra m Q) a :=
  Subtype.ext (by rw [coe_compRingHom, coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C])

def normLeOneSubring (m : ℕ) (Q : Type u) [NormedField Q] [IsUltrametricDist Q] : Subring (TateAlgebra m Q) where
  carrier := {c | supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) ≤ 1}
  one_mem' := by show Desingularization.NonarchimedeanAnalysis.supNorm (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) ≤ 1; rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_one]
  mul_mem' {a b} ha hb := by
    show Desingularization.NonarchimedeanAnalysis.supNorm ((a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) * (b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q)) ≤ 1
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (UniversalPolydiscs.TateAlgebraEvaluation.IsRestricted.isBounded a.2) (UniversalPolydiscs.TateAlgebraEvaluation.IsRestricted.isBounded b.2)).trans
      (mul_le_one₀ ha (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) hb)
  zero_mem' := by show Desingularization.NonarchimedeanAnalysis.supNorm (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) ≤ 1; rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero]; exact zero_le_one
  add_mem' {a b} ha hb := by
    show Desingularization.NonarchimedeanAnalysis.supNorm ((a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) + (b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q)) ≤ 1
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le (UniversalPolydiscs.TateAlgebraEvaluation.IsRestricted.isBounded a.2) (UniversalPolydiscs.TateAlgebraEvaluation.IsRestricted.isBounded b.2)).trans
      (max_le ha hb)
  neg_mem' {a} ha := by show Desingularization.NonarchimedeanAnalysis.supNorm (-(a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q)) ≤ 1; rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_neg]; exact ha

open Polynomial in
theorem exists_monic_aeval_eq_zero_of_mul_mem_span {B A : Type u} [CommRing B] [CommRing A] [Algebra B A] {s : ℕ} (b : Fin s → A)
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
theorem norm_le_one_of_supNorm_le_one {s : ℕ} (b : Fin s → TateAlgebra m Q) (hb : ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (b i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) ≤ 1)
    (hspan : ∀ f : TateAlgebra m Q, ∃ c : Fin s → TateAlgebra m Q, (∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q)) ∧
      f = ∑ i, compRingHom τ hτ hτR (c i) * b i)
    (q : TateAlgebra m Q →+* Q) (hqc : ∀ c ∈ normLeOneSubring m Q, ‖q (compRingHom τ hτ hτR c)‖ ≤ 1)
    (f : TateAlgebra m Q) (hf : Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) ≤ 1) : ‖q f‖ ≤ 1 := by
  classical
  set Bo : Subring (TateAlgebra m Q) := (normLeOneSubring m Q).map (compRingHom τ hτ hτR) with hBo
  let _ : Algebra Bo (TateAlgebra m Q) := Bo.subtype.toAlgebra
  have halg : ∀ x : Bo, algebraMap Bo (TateAlgebra m Q) x = x := fun _ => rfl
  have hmemBo : ∀ c ∈ normLeOneSubring m Q, compRingHom τ hτ hτR c ∈ Bo := fun c hc => ⟨c, hc, rfl⟩
  have hspanMo : ∀ g : TateAlgebra m Q, Desingularization.NonarchimedeanAnalysis.supNorm (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) ≤ 1 → g ∈ Submodule.span Bo (Set.range b) := by
    intro g hg
    obtain ⟨c, hc, rfl⟩ := hspan g
    refine Submodule.sum_mem _ fun i _ => ?_
    have : compRingHom τ hτ hτR (c i) * b i = (⟨_, hmemBo (c i) ((hc i).trans hg)⟩ : Bo) • b i := by
      rw [Algebra.smul_def]; rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨p, hpm, hz⟩ := exists_monic_aeval_eq_zero_of_mul_mem_span b f (hspanMo 1 (by show Desingularization.NonarchimedeanAnalysis.supNorm (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) ≤ 1; rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_one]))
    fun i => hspanMo _ ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (UniversalPolydiscs.TateAlgebraEvaluation.IsRestricted.isBounded f.2)
        (UniversalPolydiscs.TateAlgebraEvaluation.IsRestricted.isBounded (b i).2)).trans (mul_le_one₀ hf (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (hb i)))
  have hq0 : (p.map (q.comp (algebraMap Bo (TateAlgebra m Q)))).eval (q f) = 0 := by
    rw [eval_map, ← hom_eval₂, ← aeval_def, hz, map_zero]
  refine norm_le_one_of_monic_eval_eq_zero _ (hpm.map _) (fun i => ?_) hq0
  rw [coeff_map]
  obtain ⟨c, hc, hce⟩ := (p.coeff i).2
  rw [RingHom.comp_apply, halg, ← hce]
  exact hqc c hc

lemma norm_sub_le_max (x y : Q) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]; exact IsUltrametricDist.norm_add_le_max _ _

theorem norm_le_supNorm_of_norm_le_one_on_ball (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) (q : TateAlgebra m Q →+* Q)
    (hqa : ∀ a, q (algebraMap Q (TateAlgebra m Q) a) = a)
    (h1 : ∀ f : TateAlgebra m Q, Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) ≤ 1 → ‖q f‖ ≤ 1)
    (f : TateAlgebra m Q) : ‖q f‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) := by
  by_cases hf0 : f = 0
  · rw [hf0, map_zero, norm_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _
  have hbd := UniversalPolydiscs.TateAlgebraEvaluation.IsRestricted.isBounded f.2
  have hpos : 0 < Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pos hbd (fun h => hf0 (Subtype.ext h))
  obtain ⟨a, ha⟩ := honto _ hpos.le
  have ha0 : a ≠ 0 := by rintro rfl; rw [norm_zero] at ha; linarith
  set g : TateAlgebra m Q := algebraMap Q (TateAlgebra m Q) a⁻¹ * f with hg_def
  have hg : Desingularization.NonarchimedeanAnalysis.supNorm (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) ≤ 1 := by
    have : (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) = a⁻¹ • (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) := by
      show ((algebraMap Q (TateAlgebra m Q) a⁻¹ : TateAlgebra m Q) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) * f = _
      rw [coe_algebraMap, MvPowerSeries.smul_eq_C_mul]
    rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul _ hbd, norm_inv, ha, inv_mul_cancel₀ hpos.ne']
  have hfg : f = algebraMap Q (TateAlgebra m Q) a * g := by
    rw [hg_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha0, map_one, one_mul]
  calc ‖q f‖ = ‖q (algebraMap Q (TateAlgebra m Q) a * g)‖ := by rw [← hfg]
    _ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) * ‖q g‖ := by rw [map_mul, hqa, norm_mul, ha]
    _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) := mul_le_of_le_one_right hpos.le (h1 g hg)

theorem eq_evalAt_of_norm_le_supNorm (q : TateAlgebra m Q →+* Q) (hqa : ∀ a, q (algebraMap Q (TateAlgebra m Q) a) = a)
    (hq : ∀ f : TateAlgebra m Q, ‖q f‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q)) (f : TateAlgebra m Q) :
    q f = Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => q ⟨MvPowerSeries.X l, UniversalPolydiscs.TateAlgebraEvaluation.isRestricted_X l⟩) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) := by
  set z : Fin m → Q := fun l => q ⟨MvPowerSeries.X l, UniversalPolydiscs.TateAlgebraEvaluation.isRestricted_X l⟩ with hz_def
  have hz : ∀ l, ‖z l‖ ≤ 1 := fun l => (hq _).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X l).le
  let ιP : MvPolynomial (Fin m) Q →+* TateAlgebra m Q :=
    (MvPolynomial.coeToMvPowerSeries.ringHom).codRestrict (UniversalPolydiscs.TateAlgebraEvaluation.tateAlgebra (Fin m) Q)
      (fun p => UniversalPolydiscs.TateAlgebraEvaluation.isRestricted_coe p)
  have hιP : ∀ p, ((ιP p : TateAlgebra m Q) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) = (p : MvPowerSeries (Fin m) Q) := fun _ => rfl
  have hpoly : q.comp ιP = MvPolynomial.eval z := by
    apply MvPolynomial.ringHom_ext
    · intro a
      have : ιP (MvPolynomial.C a) = algebraMap Q (TateAlgebra m Q) a :=
        Subtype.ext (by rw [hιP, coe_algebraMap, MvPolynomial.coe_C])
      simp only [RingHom.coe_comp, Function.comp_apply, this, hqa, MvPolynomial.eval_C]
    · intro l
      have : ιP (MvPolynomial.X l) = ⟨MvPowerSeries.X l, UniversalPolydiscs.TateAlgebraEvaluation.isRestricted_X l⟩ :=
        Subtype.ext (by rw [hιP, MvPolynomial.coe_X])
      simp only [RingHom.coe_comp, Function.comp_apply, this, MvPolynomial.eval_X, hz_def]
  refine sub_eq_zero.1 (UniversalPolydiscs.TateAlgebraEvaluation.eq_zero_of_norm_le_mul (B := 1) (fun ε hε => ?_))
  obtain ⟨p, hp, -⟩ := UniversalPolydiscs.TateAlgebraEvaluation.exists_mvPolynomial_approx f.2 hε
  have hle : Desingularization.NonarchimedeanAnalysis.supNorm ((f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) - (p : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q)) ≤ ε := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hε.le fun I => (hp I).le
  have e1 : q f - Desingularization.NonarchimedeanAnalysis.evalTsum z f = q (f - ιP p) - Desingularization.NonarchimedeanAnalysis.evalTsum z ((f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) - (p : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q)) := by
    rw [map_sub, Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation.evalAt_sub_of_isRestricted hz f.2 (UniversalPolydiscs.TateAlgebraEvaluation.isRestricted_coe p),
      UniversalPolydiscs.TateAlgebraEvaluation.evalAt_coe, ← RingHom.comp_apply q ιP, hpoly]
    ring
  rw [e1, mul_one]
  refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
  · exact (hq _).trans hle
  · exact (UniversalPolydiscs.TateAlgebraEvaluation.norm_eval_le_supNorm hz (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (UniversalPolydiscs.TateAlgebraEvaluation.IsRestricted.isBounded f.2)
      (UniversalPolydiscs.TateAlgebraEvaluation.IsRestricted.isBounded (UniversalPolydiscs.TateAlgebraEvaluation.isRestricted_coe p)))).trans hle

theorem exists_point_evalAt_eq_of_root [IsAlgClosed Q] (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r)
    (τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) (hτ : ∀ l, CoeffsNormLeOne (τ l)) (hτR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (τ l))
    {s : ℕ} (b : Fin s → TateAlgebra m Q) (hb : ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (b i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) ≤ 1)
    (hspan : ∀ f : TateAlgebra m Q, ∃ c : Fin s → TateAlgebra m Q,
      (∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q)) ∧ f = ∑ i, compRingHom τ hτ hτR (c i) * b i)
    (Y : TateAlgebra m Q) (d : ℕ) (F : ℕ → TateAlgebra m Q)
    (hrel : Y ^ d + ∑ i ∈ Finset.range d, compRingHom τ hτ hτR (F i) * Y ^ i = 0)
    (hker : ∀ g : ℕ → TateAlgebra m Q, ∑ i ∈ Finset.range d, compRingHom τ hτ hτR (g i) * Y ^ i = 0 →
      ∀ i < d, g i = 0)
    (ω₀ : Fin m → Q) (hω : ∀ l, ‖ω₀ l‖ ≤ 1) (ρ₀ : Q)
    (hroot : ρ₀ ^ d + ∑ i ∈ Finset.range d, Desingularization.NonarchimedeanAnalysis.evalTsum ω₀ (F i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) * ρ₀ ^ i = 0) :
    ∃ z : Fin m → Q, (∀ l, ‖z l‖ ≤ 1) ∧ (∀ l, Desingularization.NonarchimedeanAnalysis.evalTsum z (τ l) = ω₀ l) ∧
      Desingularization.NonarchimedeanAnalysis.evalTsum z (Y : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q) = ρ₀ := by
  set ev₀ := UniversalPolydiscs.TateAlgebraEvaluation.evalTateAlgebra ω₀ hω with hev₀
  have hev : ∀ a, ev₀ (algebraMap Q (TateAlgebra m Q) a) = a := fun a => by
    rw [hev₀, UniversalPolydiscs.TateAlgebraEvaluation.evalTateAlgebra_apply, coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
  obtain ⟨q, hqa, hqc, hqY⟩ := exists_ringHom_extend_of_finite_adjoin (compRingHom τ hτ hτR) compRingHom_algebraMap ev₀ hev Y ρ₀ d F hrel hker
    hroot b (fun f => (hspan f).imp fun c h => h.2)
  have hq1 := norm_le_one_of_supNorm_le_one b hb hspan q (fun c hc => by
    rw [hqc, hev₀, UniversalPolydiscs.TateAlgebraEvaluation.evalTateAlgebra_apply]
    exact (UniversalPolydiscs.TateAlgebraEvaluation.norm_eval_le_supNorm hω (UniversalPolydiscs.TateAlgebraEvaluation.IsRestricted.isBounded c.2)).trans hc)
  have hq := norm_le_supNorm_of_norm_le_one_on_ball honto q hqa hq1
  refine ⟨fun l => q ⟨MvPowerSeries.X l, UniversalPolydiscs.TateAlgebraEvaluation.isRestricted_X l⟩,
    fun l => (hq _).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X l).le, fun l => ?_, ?_⟩
  · have e : (⟨τ l, hτR l⟩ : TateAlgebra m Q) = compRingHom τ hτ hτR ⟨MvPowerSeries.X l, UniversalPolydiscs.TateAlgebraEvaluation.isRestricted_X l⟩ :=
      Subtype.ext (by rw [coe_compRingHom]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X τ l).symm)
    have := eq_evalAt_of_norm_le_supNorm q hqa hq ⟨τ l, hτR l⟩
    rw [← this, e, hqc, hev₀, UniversalPolydiscs.TateAlgebraEvaluation.evalTateAlgebra_apply]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X ω₀ l
  · rw [← eq_evalAt_of_norm_le_supNorm q hqa hq Y, hqY]

end
end Desingularization.SemistableReduction.AffinoidFrames.PointSpecialization

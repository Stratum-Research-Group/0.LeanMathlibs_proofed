import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.BallJacobianProperties
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HahnSeriesUnitBall end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HahnSeriesUnitBall

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PerfectCompleteValuationField
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 

open NNReal Desingularization.AbsorbingWords

variable (L : Type*) [Field L]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PerfectCompleteValuationField.closedUnitBallSubring : Subring (Desingularization.AbsorbingWords.RealHahnSeries L) where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PerfectCompleteValuationField.ClosedUnitBall := ↥(closedUnitBallSubring L)

variable {L}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PerfectCompleteValuationField.mem_closedUnitBallSubring {x : Desingularization.AbsorbingWords.RealHahnSeries L} : x ∈ closedUnitBallSubring L ↔ ‖x‖ ≤ 1 := Iff.rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PerfectCompleteValuationField.norm_coe_le_one (x : ClosedUnitBall L) : ‖(x : Desingularization.AbsorbingWords.RealHahnSeries L)‖ ≤ 1 := x.2

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PerfectCompleteValuationField.constantMap : L →+* ClosedUnitBall L :=
  Desingularization.AbsorbingWords.RealHahnSeries.C.codRestrict (closedUnitBallSubring L) fun a => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PerfectCompleteValuationField.coe_constantMap (a : L) : ((constantMap a : ClosedUnitBall L) : Desingularization.AbsorbingWords.RealHahnSeries L) = Desingularization.AbsorbingWords.RealHahnSeries.C a := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PerfectCompleteValuationField.constantMap_injective : Function.Injective (constantMap (L := L)) := (constantMap (L := L)).injective

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PerfectCompleteValuationField.normValuation : Valuation (ClosedUnitBall L) ℝ≥0 where
  toFun x := ‖(x : Desingularization.AbsorbingWords.RealHahnSeries L)‖₊
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by simp
  map_add_le_max' x y := by
    show ‖((x : Desingularization.AbsorbingWords.RealHahnSeries L) + (y : Desingularization.AbsorbingWords.RealHahnSeries L))‖₊ ≤ max ‖(x : Desingularization.AbsorbingWords.RealHahnSeries L)‖₊ ‖(y : Desingularization.AbsorbingWords.RealHahnSeries L)‖₊
    exact IsUltrametricDist.nnnorm_add_le_max _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PerfectCompleteValuationField.normValuation_apply (x : ClosedUnitBall L) : normValuation x = ‖(x : Desingularization.AbsorbingWords.RealHahnSeries L)‖₊ := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PerfectCompleteValuationField.coe_normValuation (x : ClosedUnitBall L) : (normValuation x : ℝ) = ‖(x : Desingularization.AbsorbingWords.RealHahnSeries L)‖ := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PerfectCompleteValuationField.dvd_of_norm_le {x y : ClosedUnitBall L} (h : ‖(x : Desingularization.AbsorbingWords.RealHahnSeries L)‖ ≤ ‖(y : Desingularization.AbsorbingWords.RealHahnSeries L)‖) : y ∣ x := by
  by_cases hy : (y : Desingularization.AbsorbingWords.RealHahnSeries L) = 0
  · have hx : x = 0 := Subtype.ext (by
      rw [hy, norm_zero] at h; exact norm_le_zero_iff.1 h)
    rw [hx]; exact dvd_zero _
  · refine ⟨⟨(x : Desingularization.AbsorbingWords.RealHahnSeries L) / y, ?_⟩, Subtype.ext ?_⟩
    · rw [mem_closedUnitBallSubring, norm_div, div_le_one (norm_pos_iff.2 hy)]; exact h
    · show (x : Desingularization.AbsorbingWords.RealHahnSeries L) = (y : Desingularization.AbsorbingWords.RealHahnSeries L) * ((x : Desingularization.AbsorbingWords.RealHahnSeries L) / y)
      field_simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PerfectCompleteValuationField.pow_dvd_iff_norm_le (ϖ x : ClosedUnitBall L) (n : ℕ) :
    ϖ ^ n ∣ x ↔ ‖(x : Desingularization.AbsorbingWords.RealHahnSeries L)‖ ≤ ‖(ϖ : Desingularization.AbsorbingWords.RealHahnSeries L)‖ ^ n := by
  constructor
  · rintro ⟨c, rfl⟩
    simp only [Subring.coe_mul, SubmonoidClass.coe_pow, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (norm_coe_le_one c)
  · intro h
    apply dvd_of_norm_le
    simpa only [SubmonoidClass.coe_pow, norm_pow] using h

variable (p : ℕ) [Fact p.Prime] [CharP L p]

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PerfectCompleteValuationField.instCharPClosedUnitBall : CharP (ClosedUnitBall L) p := charP_of_injective_ringHom (constantMap_injective (L := L)) p

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PerfectCompleteValuationField.instCharPHahnField : CharP (Desingularization.AbsorbingWords.RealHahnSeries L) p :=
  charP_of_injective_ringHom (f := (Desingularization.AbsorbingWords.RealHahnSeries.C : L →+* Desingularization.AbsorbingWords.RealHahnSeries L)) (Desingularization.AbsorbingWords.RealHahnSeries.C : L →+* Desingularization.AbsorbingWords.RealHahnSeries L).injective p

variable [IsAlgClosed L]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PerfectCompleteValuationField.isAlgClosed_realHahnSeries : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries L) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed L

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PerfectCompleteValuationField.instPerfectRingClosedUnitBall : PerfectRing (ClosedUnitBall L) p := by
  have := isAlgClosed_realHahnSeries (L := L)
  refine PerfectRing.ofSurjective _ _ fun y => ?_
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (y : Desingularization.AbsorbingWords.RealHahnSeries L) (Fact.out : p.Prime).pos
  have hz1 : ‖z‖ ≤ 1 := by
    have : ‖z‖ ^ p ≤ 1 := by rw [← norm_pow, hz]; exact norm_coe_le_one y
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (Fact.out : p.Prime).ne_zero).1 this
  refine ⟨⟨z, hz1⟩, Subtype.ext ?_⟩
  show z ^ p = (y : Desingularization.AbsorbingWords.RealHahnSeries L)
  exact hz

omit [IsAlgClosed L] in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PerfectCompleteValuationField.sModEq_iff_norm_sub_le (ϖ x y : ClosedUnitBall L) (n : ℕ) :
    x ≡ y [SMOD ((Ideal.span {ϖ}) ^ n • ⊤ : Submodule (ClosedUnitBall L) (ClosedUnitBall L))] ↔
      ‖(x : Desingularization.AbsorbingWords.RealHahnSeries L) - y‖ ≤ ‖(ϖ : Desingularization.AbsorbingWords.RealHahnSeries L)‖ ^ n := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton, pow_dvd_iff_norm_le]
  rfl

omit [Fact p.Prime] [CharP L p] [IsAlgClosed L] in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PerfectCompleteValuationField.isAdicComplete_span_of_norm_lt_one (ϖ : ClosedUnitBall L) (h1 : ‖(ϖ : Desingularization.AbsorbingWords.RealHahnSeries L)‖ < 1) :
    IsAdicComplete (Ideal.span {ϖ}) (ClosedUnitBall L) := by
  have : CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries L) := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete (Desingularization.AbsorbingWords.hahnSeriesSphericallyComplete L)
  set r := ‖(ϖ : Desingularization.AbsorbingWords.RealHahnSeries L)‖
  have hr0 : 0 ≤ r := norm_nonneg _
  refine { haus' := fun x hx => ?_, prec' := fun f hf => ?_ }
  · have hle : ∀ n : ℕ, ‖(x : Desingularization.AbsorbingWords.RealHahnSeries L)‖ ≤ r ^ n := fun n => by
      have := (sModEq_iff_norm_sub_le ϖ x 0 n).1 (hx n); rwa [ZeroMemClass.coe_zero, sub_zero] at this
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 h1
    have : ‖(x : Desingularization.AbsorbingWords.RealHahnSeries L)‖ ≤ 0 := ge_of_tendsto' ht hle
    exact Subtype.ext (norm_le_zero_iff.1 this)
  · have hd : ∀ m n, m ≤ n → ‖(f n : Desingularization.AbsorbingWords.RealHahnSeries L) - f m‖ ≤ r ^ m := fun m n hmn => by
      rw [norm_sub_rev]; exact (sModEq_iff_norm_sub_le ϖ _ _ m).1 (hf hmn)
    have hc : CauchySeq fun n => (f n : Desingularization.AbsorbingWords.RealHahnSeries L) := by
      refine cauchySeq_of_le_tendsto_0 (fun N => r ^ N) (fun n m N hn hm => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 h1)
      rw [dist_eq_norm]
      calc ‖(f n : Desingularization.AbsorbingWords.RealHahnSeries L) - f m‖ = ‖((f n : Desingularization.AbsorbingWords.RealHahnSeries L) - f N) + ((f N : Desingularization.AbsorbingWords.RealHahnSeries L) - f m)‖ := by
            congr 1; abel
        _ ≤ max ‖(f n : Desingularization.AbsorbingWords.RealHahnSeries L) - f N‖ ‖(f N : Desingularization.AbsorbingWords.RealHahnSeries L) - f m‖ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ r ^ N := max_le (hd N n hn) (by rw [norm_sub_rev]; exact hd N m hm)
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
    have hz1 : ‖z‖ ≤ 1 := by
      have : z ∈ Metric.closedBall (0 : Desingularization.AbsorbingWords.RealHahnSeries L) 1 :=
        Metric.isClosed_closedBall.mem_of_tendsto hz
          (Filter.Eventually.of_forall fun n => by simpa using norm_coe_le_one (f n))
      simpa using this
    refine ⟨⟨z, hz1⟩, fun n => (sModEq_iff_norm_sub_le ϖ _ _ n).2 ?_⟩
    have : z ∈ Metric.closedBall (f n : Desingularization.AbsorbingWords.RealHahnSeries L) (r ^ n) :=
      Metric.isClosed_closedBall.mem_of_tendsto hz ((Filter.eventually_ge_atTop n).mono
        fun m hm => by rw [Metric.mem_closedBall, dist_eq_norm]; exact hd n m hm)
    rw [Metric.mem_closedBall, dist_eq_norm] at this
    show ‖(f n : Desingularization.AbsorbingWords.RealHahnSeries L) - z‖ ≤ r ^ n
    rw [norm_sub_rev]; exact this

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PerfectCompleteValuationField.perfectCompleteValuation : PerfectCompleteValuation p (ClosedUnitBall L) where
  v := normValuation
  le_one x := by rw [← NNReal.coe_le_coe, coe_normValuation, NNReal.coe_one]; exact norm_coe_le_one x
  eq_zero x hx := Subtype.ext (by
    rw [← NNReal.coe_eq_zero, coe_normValuation] at hx; exact norm_eq_zero.1 hx)
  dvd_of_le x y h := dvd_of_norm_le (by rw [← NNReal.coe_le_coe, coe_normValuation, coe_normValuation] at h; exact h)
  exists_val r hr hr1 := by
    obtain ⟨x, hx⟩ := Desingularization.AbsorbingWords.RealHahnSeries.exists_norm_eq_of_pos (κ := L) (r := (r : ℝ)) hr
    refine ⟨⟨x, by rw [mem_closedUnitBallSubring, hx]; exact_mod_cast hr1⟩, NNReal.coe_injective ?_⟩
    rw [coe_normValuation]; exact hx
  res_infinite s := by
    classical
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (s.image fun x : ClosedUnitBall L => (x : Desingularization.AbsorbingWords.RealHahnSeries L).coeff 0)
    refine ⟨constantMap a, fun x hx => NNReal.coe_injective ?_⟩
    rw [coe_normValuation, NNReal.coe_one]
    refine le_antisymm (norm_coe_le_one _) ?_
    have hc : ((constantMap a - x : ClosedUnitBall L) : Desingularization.AbsorbingWords.RealHahnSeries L).coeff 0 ≠ 0 := by
      rw [AddSubgroupClass.coe_sub, Desingularization.AbsorbingWords.RealHahnSeries.coeff_sub, coe_constantMap, Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero, sub_ne_zero]
      exact fun h => ha (Finset.mem_image.2 ⟨x, hx, h.symm⟩)
    simpa using Desingularization.AbsorbingWords.RealHahnSeries.exp_neg_le_norm_of_coeff_ne_zero hc
  complete ϖ _ h1 := isAdicComplete_span_of_norm_lt_one ϖ (by
    have := NNReal.coe_lt_coe.2 h1; rwa [coe_normValuation, NNReal.coe_one] at this)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PerfectCompleteValuationField.perfectCompleteValuation_v_eq (x : ClosedUnitBall L) : (perfectCompleteValuation p).v x = normValuation x := rfl

omit [Fact p.Prime] [CharP L p] [IsAlgClosed L] in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PerfectCompleteValuationField.norm_sum_lt {ι : Type*} (s : Finset ι) (g : ι → Desingularization.AbsorbingWords.RealHahnSeries L) {r : ℝ} (hr : 0 < r)
    (h : ∀ i ∈ s, ‖g i‖ < r) : ‖∑ i ∈ s, g i‖ < r := by
  induction s using Finset.cons_induction with
  | empty => simpa using hr
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h a (Finset.mem_cons_self a s)) (ih fun i hi => h i (Finset.mem_cons_of_mem hi)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PerfectCompleteValuationField.monicPolynomialsHaveRoots : MonicPolynomialsHaveRoots (perfectCompleteValuation p (L := L)) := by
  intro f hf hdeg
  have := isAlgClosed_realHahnSeries (L := L)
  set g := f.map (closedUnitBallSubring L).subtype with hg
  have hgm : g.Monic := hf.map _
  have hgdeg : g.natDegree = f.natDegree := hf.natDegree_map _
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root g (by
    rw [Polynomial.degree_eq_natDegree hgm.ne_zero, hgdeg]; exact_mod_cast hdeg.ne')
  have hz0 : g.eval z = 0 := hz
  have hz1 : ‖z‖ ≤ 1 := by
    by_contra hlt
    push Not at hlt
    set n := f.natDegree
    set S := ∑ i ∈ Finset.range n, g.coeff i * z ^ i
    have he : g.eval z = S + z ^ n := by
      rw [Polynomial.eval_eq_sum_range, hgdeg, Finset.sum_range_succ, ← hgdeg,
        hgm.coeff_natDegree, one_mul, hgdeg]
    have hlt' : ‖S‖ < ‖z‖ ^ n := norm_sum_lt _ _ (by positivity) fun i hi => by
      rw [norm_mul, norm_pow]
      have hc : ‖g.coeff i‖ ≤ 1 := by rw [hg, Polynomial.coeff_map]; exact norm_coe_le_one _
      calc ‖g.coeff i‖ * ‖z‖ ^ i ≤ ‖z‖ ^ i := mul_le_of_le_one_left (by positivity) hc
        _ < ‖z‖ ^ n := pow_lt_pow_right₀ hlt (Finset.mem_range.1 hi)
    have h0 : S + z ^ n = 0 := he ▸ hz0
    have h2 : z ^ n = -S := by linear_combination h0
    have : ‖z‖ ^ n = ‖S‖ := by rw [← norm_pow, h2, norm_neg]
    exact absurd this hlt'.ne'
  refine ⟨⟨z, hz1⟩, Subtype.ext ?_⟩
  rw [hg, Polynomial.eval_map, show z = (closedUnitBallSubring L).subtype ⟨z, hz1⟩ from rfl,
    Polynomial.eval₂_at_apply] at hz0
  simpa using hz0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PerfectCompleteValuationField.card_le_card_resClasses : Cardinal.mk L ≤ Cardinal.mk (ResClasses (perfectCompleteValuation p (L := L))) := by
  refine Cardinal.mk_le_of_injective
    (f := fun a : L => (⟨{y | (perfectCompleteValuation p).v (y - constantMap a) < 1}, constantMap a, rfl⟩ :
      ResClasses (perfectCompleteValuation p (L := L)))) ?_
  intro a b hab
  have h : {y : ClosedUnitBall L | (perfectCompleteValuation p).v (y - constantMap a) < 1} = {y | (perfectCompleteValuation p).v (y - constantMap b) < 1} :=
    congrArg Subtype.val hab
  have ha : constantMap a ∈ {y : ClosedUnitBall L | (perfectCompleteValuation p).v (y - constantMap b) < 1} := by
    rw [← h]; show (perfectCompleteValuation p).v (constantMap a - constantMap a) < 1; simp
  have ha' : ‖Desingularization.AbsorbingWords.RealHahnSeries.C (a - b)‖ < 1 := by
    have := NNReal.coe_lt_coe.2 (show normValuation (constantMap a - constantMap b) < 1 from ha)
    rw [coe_normValuation, NNReal.coe_one, AddSubgroupClass.coe_sub, coe_constantMap, coe_constantMap, ← map_sub] at this
    exact this
  by_contra hne
  rw [Desingularization.AbsorbingWords.RealHahnSeries.norm_C_of_ne_zero (sub_ne_zero.2 hne)] at ha'
  exact lt_irrefl _ ha'

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.PerfectCompleteValuationField

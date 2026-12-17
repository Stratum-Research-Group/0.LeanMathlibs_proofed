import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.ValuationLiftHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.ZeroSectionAwayFractions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.ChartToQuotientPrimality
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverse
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.BallCenterIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorBoundaryPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.EtaleChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.SeminormPointCenters
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.NormalizedBlowupPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalPolydiscChart
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartValuation
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions 

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartValuation.exists_real_valuation_isEquiv {L : Type u} [Field L] (W : ValuationSubring L) (hW : IsDiscreteValuationRing W) :
    ∃ v : Valuation L ℝ≥0, v.IsEquiv W.valuation := by
  let w := (IsDiscreteValuationRing.maximalIdeal W).valuation L
  have he : (2 : ℝ≥0) ≠ 0 := two_ne_zero
  have hm : StrictMono (WithZeroMulInt.toNNReal he) := WithZeroMulInt.toNNReal_strictMono (by norm_num)
  refine ⟨w.map ⟨WithZeroMulInt.toNNReal he, hm.monotone⟩, ?_⟩
  rw [Valuation.isEquiv_iff_val_le_one]
  intro x
  change WithZeroMulInt.toNNReal he (w x) ≤ 1 ↔ _
  rw [← map_one (WithZeroMulInt.toNNReal he), hm.le_iff_le,
    ValuationSubring.valuation_le_one_iff]
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := IsDiscreteValuationRing.exists_lift_of_le_one h
    exact a.2
  · intro h
    have := IsDedekindDomain.HeightOneSpectrum.valuation_le_one (K := L)
      (IsDiscreteValuationRing.maximalIdeal W) (⟨x, h⟩ : W)
    simpa using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartValuation.mem_of_forall_mem_spec {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] {T : Subalgebra k K'} {x : K'} (hx : ∀ R ∈ spec T, x ∈ R) : x ∈ T := by
  let I : Ideal T :=
    { carrier := {t | (t : K') * x ∈ T}
      add_mem' := fun {a b} ha hb => by
        show ((a + b : T) : K') * x ∈ T
        rw [Subalgebra.coe_add, add_mul]; exact T.add_mem ha hb
      zero_mem' := by show ((0 : T) : K') * x ∈ T; rw [Subalgebra.coe_zero, zero_mul]; exact T.zero_mem
      smul_mem' := fun c {a} ha => by
        show ((c * a : T) : K') * x ∈ T
        rw [Subalgebra.coe_mul, mul_assoc]; exact T.mul_mem c.2 ha }
  by_cases hI : I = ⊤
  · have h1 : (1 : T) ∈ I := by rw [hI]; exact Submodule.mem_top
    have : ((1 : T) : K') * x ∈ T := h1
    rwa [Subalgebra.coe_one, one_mul] at this
  · obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
    have hxm := hx _ ⟨m, hm.isPrime, rfl⟩
    obtain ⟨a, b, hb, hab⟩ := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.mem_localizationAt_iff hm.isPrime).1 hxm
    have hb0 := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.coe_ne_zero_of_not_mem hb
    have hbI : b ∈ I := by
      show (b : K') * x ∈ T
      rw [hab, mul_div_cancel₀ _ hb0]; exact a.2
    exact absurd (hIm hbI) hb

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartValuation.exists_untiltRing_hom_untiltRingNorm_eq {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
    {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hW : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ)
    {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O} (hAC : MonicPolynomialsHaveRoots Vp)
    (hF1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks Vp κ) {K : Type u} [Field K] [Algebra Λ K] {π : IdealSheaf Λ K} {U : PointSpace Λ K}
    (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (hsc : ∀ R ∈ spec c.A, ∀ i, algebraMap Λ K (t i) ∈ π R)
    {nB l N : ℕ} {SB S₁ : Type u} [CommRing SB] [CommRing S₁] {CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB}
    {B : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.BaseLogLift p CB l c.C} (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.NaturalPolydiscAlgebra p B N S₁) (w : S₁ → ℝ≥0) (hw : IsMulUltrametricSeminorm w)
    (hw1 : ∀ x, w x ≤ 1) (hcc : ∀ x ∈ Ideal.span {(p : S₁), G.ι₁ c.C.monomial}, w x < 1) :
    ∃ (ξ : WittVector p O) (η : S₁ →+* UntiltRing Vp ξ), IsDistinguished Vp ξ ∧ ∀ r, untiltRingNorm Vp ξ (η r) = w r := by
  classical
  have := G.noeth
  set J : Ideal S₁ := Ideal.span {(p : S₁), G.ι₁ c.C.monomial} with hJ
  have hle : ∀ x ∈ c.C.completionIdeal, ((Ideal.Quotient.mk J).comp G.ι₁) x = 0 := fun x hx => by
    obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hx
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, map_add, map_mul, map_mul, map_natCast]
    exact Ideal.mem_span_pair.2 ⟨_, _, rfl⟩
  let f₀ : c.A →+* S₁ ⧸ J := (Ideal.Quotient.lift c.C.completionIdeal _ hle).comp (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartDomainShrinking.chartToQuotient c.fch le_rfl)
  have hf₀ : ∀ a x, Ideal.Quotient.mk _ x = c.fch.ι a → f₀ a = Ideal.Quotient.mk J (G.ι₁ x) := fun a x h => by
    simp only [f₀, RingHom.comp_apply, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartDomainShrinking.chartToQuotient_eq_mk c.fch le_rfl h, Ideal.Quotient.lift_mk]
  let g : MvPolynomial (Fin nB) c.A →+* S₁ ⧸ J := MvPolynomial.eval₂Hom f₀ (fun b => Ideal.Quotient.mk J (G.bv b))
  have hg : Function.Surjective g := by
    have key : ∀ y : MvPolynomial (Fin nB) c.S, Ideal.Quotient.mk J (MvPolynomial.eval₂Hom G.ι₁ G.bv y) ∈ g.range := by
      intro y
      induction y using MvPolynomial.induction_on with
      | C x =>
        obtain ⟨a, ha⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartDomainShrinking.chartToQuotient_surjective c.fch le_rfl (Ideal.Quotient.mk _ x)
        refine ⟨MvPolynomial.C a, ?_⟩
        simp only [g, f₀, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, ha, Ideal.Quotient.lift_mk]
      | add y z hy hz => rw [map_add, map_add]; exact add_mem hy hz
      | mul_X y b hy =>
        rw [map_mul, map_mul, MvPolynomial.eval₂Hom_X']
        exact mul_mem hy ⟨MvPolynomial.X b, MvPolynomial.eval₂Hom_X' _ _ _⟩
    intro z
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨y, hy⟩ := G.c3 1 z
    rw [pow_one] at hy
    rw [Ideal.Quotient.eq.2 hy]
    exact key y
  have hA : Algebra.FiniteType Λ c.A := (Subalgebra.fg_iff_finiteType c.A).1 c.chart.1
  have hP : Algebra.FiniteType Λ (MvPolynomial (Fin nB) c.A) := Algebra.FiniteType.trans hA inferInstance
  have hft := (RingHom.finiteType_algebraMap.2 hP).comp_surjective hg
  have hker : RingHom.ker red ≤ RingHom.ker (g.comp (algebraMap Λ (MvPolynomial (Fin nB) c.A))) := by
    rw [hW.red_ker, hW.maxl, Ideal.span_le]
    rintro _ (rfl | ⟨i, rfl⟩)
    · rw [SetLike.mem_coe, RingHom.mem_ker, map_natCast, ← map_natCast (Ideal.Quotient.mk J),
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (by simp)
    · have hX0 : (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) ≠ 0 := fun h =>
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.generator_ne_zero c.C c.fch (Subtype.ext h)
      have hr : algebraMap Λ K (t i) / (((∏ i, c.xA i ^ c.C.α i : c.A)) : K) ∈ c.A :=
        mem_of_forall_mem_spec fun R hR => by
          have h := hsc R hR i
          rw [c.pi R hR] at h
          obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h
          rw [← hr, Subalgebra.smul_def, smul_eq_mul, mul_div_cancel_right₀ _ hX0]
          exact r.2
      have e : algebraMap Λ c.A (t i) = ⟨_, hr⟩ * ∏ i, c.xA i ^ c.C.α i :=
        Subtype.ext (div_mul_cancel₀ _ hX0).symm
      rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, MvPolynomial.algebraMap_apply, MvPolynomial.eval₂Hom_C, e,
        map_mul, hf₀ _ _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.UntiltChartLift.toQuotient_prod_coordinate_pow_exponent c).symm,
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp [StrictLogChart.monomial]) : _ ∈ J), mul_zero]
  let fκ : κ →+* S₁ ⧸ J := red.liftOfSurjective hW.red_surj ⟨_, hker⟩
  have hcomp : fκ.comp red = g.comp (algebraMap Λ (MvPolynomial (Fin nB) c.A)) :=
    red.liftOfRightInverse_comp _ _ _
  rw [← hcomp] at hft
  letI := fκ.toAlgebra
  have : Algebra.FiniteType κ (S₁ ⧸ J) := RingHom.FiniteType.of_comp_finiteType hft
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints.completeSeminormIsUntiltNorm Vp Λ κ red s t φ hW hAC hF1 S₁ J (Ideal.subset_span (by simp)) G.complete w hw hw1 hcc

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartValuation.exists_ringHom_extend_of_norm_eq {Q E L C : Type u} [CommRing Q] [CommRing E] [IsDomain E] [Field L] [Field C] [Algebra Q E] [Algebra E L]
    [IsFractionRing E L] (g : Q) [IsLocalization.Away g E] (η₃ : Q →+* C) (n : C → ℝ≥0)
    (hmul : ∀ x y, n (x * y) = n x * n y) (h0 : ∀ x, n x = 0 ↔ x = 0) (v : Valuation L ℝ≥0)
    (h : ∀ q, n (η₃ q) = v (algebraMap E L (algebraMap Q E q))) :
    ∃ η : L →+* C, (∀ x, n (η x) = v x) ∧ ∀ q, η (algebraMap E L (algebraMap Q E q)) = η₃ q := by
  have hinjE : Function.Injective (algebraMap E L) := IsFractionRing.injective _ _
  have hg : algebraMap E L (algebraMap Q E g) ≠ 0 :=
    ((IsLocalization.Away.algebraMap_isUnit (S := E) g).map (algebraMap E L)).ne_zero
  let η₄ : E →+* C := IsLocalization.Away.lift g (g := η₃) (Ne.isUnit fun h1 => hg (by
    rw [← v.zero_iff, ← h, h0]; exact h1))
  have hη₄ : ∀ q, η₄ (algebraMap Q E q) = η₃ q := fun q => IsLocalization.Away.lift_eq _ _ _
  have hn4 : ∀ x, n (η₄ x) = v (algebraMap E L x) := fun x => by
    obtain ⟨m, y, hy⟩ := IsLocalization.Away.surj g x
    rw [← map_pow] at hy
    have e1 := congrArg (fun y => n (η₄ y)) hy
    have e2 := congrArg (fun y => v (algebraMap E L y)) hy
    simp only [map_mul, hmul, hη₄, h] at e1 e2
    have hne : v (algebraMap E L (algebraMap Q E (g ^ m))) ≠ 0 := by
      rw [Ne, v.zero_iff, map_pow, map_pow]; exact pow_ne_zero m hg
    exact mul_right_cancel₀ hne (e1.trans e2.symm)
  have hinj4 : Function.Injective η₄ := (injective_iff_map_eq_zero _).2 fun x hx => by
    have := hn4 x
    rw [hx, (h0 0).2 rfl, eq_comm, v.zero_iff] at this
    exact hinjE (this.trans (map_zero _).symm)
  refine ⟨IsFractionRing.lift hinj4, fun x => ?_, fun q => by rw [IsFractionRing.lift_algebraMap, hη₄]⟩
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := E) x
  have hb0 : algebraMap E L b ≠ 0 := fun h => nonZeroDivisors.ne_zero hb (hinjE (h.trans (map_zero _).symm))
  have e1 := hmul (IsFractionRing.lift hinj4 (algebraMap E L a / algebraMap E L b)) (IsFractionRing.lift hinj4 (algebraMap E L b))
  rw [← map_mul, div_mul_cancel₀ _ hb0, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap, hn4, hn4] at e1
  rw [map_div₀ v, e1, mul_div_cancel_right₀ _ (v.zero_iff.not.2 hb0)]

section
variable {E L : Type u} [CommRing E] [Field L] [Algebra E L] {q : Ideal E} [hq : q.IsPrime] {W : ValuationSubring L}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartValuation.algebraMap_mem_of_forall_div_mem (hW1 : ∀ x y : E, y ∉ q → algebraMap E L x / algebraMap E L y ∈ W) (x : E) :
    algebraMap E L x ∈ W := by
  have h1 : (1 : E) ∉ q := fun h => hq.ne_top ((Ideal.eq_top_iff_one q).2 h)
  simpa using hW1 x 1 h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartValuation.valuation_algebraMap_eq_one_of_not_mem (hinj : Function.Injective (algebraMap E L))
    (hW1 : ∀ x y : E, y ∉ q → algebraMap E L x / algebraMap E L y ∈ W) (x : E) (hx : x ∉ q) :
    W.valuation (algebraMap E L x) = 1 := by
  have h0 : algebraMap E L x ≠ 0 := fun h => hx (by rw [(map_eq_zero_iff _ hinj).1 h]; exact q.zero_mem)
  have hm := algebraMap_mem_of_forall_div_mem hW1 x
  have hi : (algebraMap E L x)⁻¹ ∈ W := by simpa using hW1 1 x hx
  have hu : IsUnit (⟨_, hm⟩ : W) := IsUnit.of_mul_eq_one (⟨_, hi⟩ : W) (Subtype.ext (mul_inv_cancel₀ h0))
  exact (W.valuation_eq_one_iff _).mp hu

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartValuation.valuation_algebraMap_lt_one_iff_mem (hinj : Function.Injective (algebraMap E L))
    (hW1 : ∀ x y : E, y ∉ q → algebraMap E L x / algebraMap E L y ∈ W)
    (hW2 : ∀ x ∈ q, W.valuation (algebraMap E L x) < 1) (x : E) :
    W.valuation (algebraMap E L x) < 1 ↔ x ∈ q := by
  refine ⟨fun h => ?_, hW2 x⟩
  by_contra hx
  rw [valuation_algebraMap_eq_one_of_not_mem hinj hW1 x hx] at h
  exact lt_irrefl _ h

end

section
variable {L : Type u} [Field L] {W : ValuationSubring L} {v : Valuation L ℝ≥0}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartValuation.le_one_iff_mem (h : v.IsEquiv W.valuation) (x : L) : v x ≤ 1 ↔ x ∈ W := by
  rw [← W.valuation_le_one_iff, ← map_one v, ← map_one W.valuation]
  exact h.le_iff_le

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartValuation.lt_one_iff_valuation_lt_one (h : v.IsEquiv W.valuation) (x : L) : v x < 1 ↔ W.valuation x < 1 := by
  rw [← map_one v, ← map_one W.valuation]
  exact h.lt_iff_lt

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartValuation.valuation_eq_iff_of_isEquiv (h : v.IsEquiv W.valuation) (x y : L) : v x = v y ↔ W.valuation x = W.valuation y := by
  rw [le_antisymm_iff, le_antisymm_iff, h.le_iff_le, h.le_iff_le]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartValuation.valuation_eq_zero_iff (x : L) : v x = 0 ↔ x = 0 := Valuation.zero_iff v

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.ChartValuation

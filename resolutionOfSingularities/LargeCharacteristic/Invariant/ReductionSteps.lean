import LargeCharacteristic.Invariant.ReductionStepsDefs
import LargeCharacteristic.Invariant.ReductionConst
import LargeCharacteristic.Invariant.TranslationAdmissible
import LargeCharacteristic.Invariant.ReductionRootsClose
import LargeCharacteristic.Invariant.ReductionLifts
import LargeCharacteristic.Invariant.ReductionDimZero
import LargeCharacteristic.Invariant.ReductionDefectPos
import LargeCharacteristic.Invariant.ReductionInitialForm
import LargeCharacteristic.Invariant.ReductionCloseTranslation
import LargeCharacteristic.Invariant.ReductionPlusFacts
import LargeCharacteristic.Invariant.ReductionPlus
import LargeCharacteristic.Invariant.ReductionCappedCentre
import LargeCharacteristic.Invariant.ReductionLift
import LargeCharacteristic.Invariant.ReductionTBAssembly

noncomputable section

namespace LargeCharacteristic

namespace MonicSystem

open LimitLemma
open scoped ENNReal

universe u

variable {p m N : ℕ} [Fact p.Prime] {ι : Type*}

theorem reduction_const_isIntegral (S : Setting.{u} p (m + 1)) (F : MonicSystem S.Lam ι)
    (hW : (F.map S.red).IsWeierstrass) (c : ι → S.BB) (hadm : (F.map S.io).Admissible c S.centre)
    (i : ι) : IsIntegral (PowerSeries S.k) (MvPowerSeries.constantCoeff (c i)) := by
  exact reductionConst_isIntegral S F c hadm i

theorem reduction_const_nonunit (S : Setting.{u} p (m + 1)) (F : MonicSystem S.Lam ι)
    (hW : (F.map S.red).IsWeierstrass) (c : ι → S.BB) (hadm : (F.map S.io).Admissible c S.centre)
    (i : ι) (y : S.K') (hy : IsIntegral (PowerSeries S.k) y) :
    MvPowerSeries.constantCoeff (c i) * y ≠ 1 := by
  exact reductionConst_nonunit S F hW c hadm i y hy

theorem reduction_plus_facts (S : Setting.{u} p (m + 1)) (F : MonicSystem S.Lam ι)
    (hW : (F.map S.red).IsWeierstrass) (c : ι → S.BB) (hadm : (F.map S.io).Admissible c S.centre)
    (i : ι) :
    (plusSetting S (c i) (reduction_const_isIntegral S F hW c hadm i)
        (reduction_const_nonunit S F hW c hadm i)).maxWeight = 1 ∧
      (F.deg : ℝ≥0∞) ≤ (plusSetting S (c i) (reduction_const_isIntegral S F hW c hadm i)
        (reduction_const_nonunit S F hW c hadm i)).nuK
        (Polynomial.eval₂ (tailEmb (PowerSeries S.k) (m + 1)).toRingHom (MvPowerSeries.X 0)
          (F.f i)) ∧
      (∀ h : S.Ser, S.ubar h ≤ (plusSetting S (c i) (reduction_const_isIntegral S F hW c hadm i)
        (reduction_const_nonunit S F hW c hadm i)).ubar (tailEmb S.k (m + 1) h)) ∧
      ∀ (gl : S.Lam) (a : ℝ), gl ∈ S.idealL a ↔
        tailEmb (PowerSeries S.k) (m + 1) gl ∈ (plusSetting S (c i) (reduction_const_isIntegral S F hW c hadm i)
        (reduction_const_nonunit S F hW c hadm i)).idealL a := by
  exact reductionPlus_facts S F c hadm i (reduction_const_isIntegral S F hW c hadm i)
    (reduction_const_nonunit S F hW c hadm i)

theorem reduction_exists_capped_centre [NeZero N] (g : Gauge N) (hg : g.Good p) (hmN : m + 1 ≤ N) (S : Setting.{u} p (m + 1))
    (hw : ∀ s, 0 < S.centre.w s) (hw1 : ∀ s, S.centre.w s ≤ 1) :
    ∃ V : Centre (Fin (m + 1)) S.k, S.Dominates V ∧ (∀ s, 0 < V.w s ∧ V.w s ≤ 1) ∧
      0 ≤ S.defect V.Y ∧
      (∀ s, (S.ubar (V.Y s)).toReal ≤ V.w s ∧
        V.w s ≤ (S.ubar (V.Y s)).toReal + 2 * S.defect V.Y) ∧
      g.psi V.w ≤ g.psi S.centre.w - gaugeKappa (m + 1) * g.c ⟨m, by omega⟩ * S.defect V.Y := by
  exact reductionCapped_exists g hg hmN S hw hw1

theorem reduction_roots_close (S : Setting p (m + 1)) (hw : ∀ s, 0 < S.centre.w s)
    (F : MonicSystem S.Lam ι) (hW : (F.map S.red).IsWeierstrass) (c : ι → S.BB)
    (hadm : (F.map S.io).Admissible c S.centre) (i : ι) (V : Centre (Fin (m + 1)) S.k) (hV : S.Dominates V)
    (hVw : ∀ s, 0 < V.w s ∧ V.w s ≤ 1) (hΔ : 0 ≤ S.defect V.Y)
    (hbe : ∀ s, (S.ubar (V.Y s)).toReal ≤ V.w s ∧
      V.w s ≤ (S.ubar (V.Y s)).toReal + 2 * S.defect V.Y) (Z : ℝ) (hZ : 0 ≤ Z) (ν : RealValuation (RootClosure S.Ser))
    (hν : ∀ a : S.Ser, ν (algebraMap S.Ser (RootClosure S.Ser) a) =
      centreValuation (reductionShift V Z hZ) a) :
    ∀ θ ∈ (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots, ∀ θ' ∈ (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots, ((1 + Z : ℝ) : WithTop ℝ) ≤ ν (θ - θ') := by
  exact reductionRoots_close S F c hadm i V hV Z hZ ν hν _ _ (reduction_plus_facts S F hW c hadm i).1
    (reduction_plus_facts S F hW c hadm i).2.1

theorem reduction_maximal_translation_initial (S : Setting p (m + 1)) (hw : ∀ s, 0 < S.centre.w s)
    (F : MonicSystem S.Lam ι) (hW : (F.map S.red).IsWeierstrass) (c : ι → S.BB)
    (hadm : (F.map S.io).Admissible c S.centre) (i : ι) (V : Centre (Fin (m + 1)) S.k) (hV : S.Dominates V)
    (hVw : ∀ s, 0 < V.w s ∧ V.w s ≤ 1) (hΔ : 0 ≤ S.defect V.Y)
    (hbe : ∀ s, (S.ubar (V.Y s)).toReal ≤ V.w s ∧
      V.w s ≤ (S.ubar (V.Y s)).toReal + 2 * S.defect V.Y) (Z : ℝ) (hZ : 0 ≤ Z) (ν : RealValuation (RootClosure S.Ser))
    (hν : ∀ a : S.Ser, ν (algebraMap S.Ser (RootClosure S.Ser) a) =
      centreValuation (reductionShift V Z hZ) a)
    (θ : RootClosure S.Ser) (hθ : θ ∈ (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots) (a : S.Ser)
    (ha0 : MvPowerSeries.constantCoeff a = 0) (ts : ℝ) (hts0 : 0 < ts) (hts : ts < 1 + Z)
    (hθa : ν (θ - algebraMap S.Ser (RootClosure S.Ser) a) = ts)
    (hmax : ∀ a' : S.Ser, MvPowerSeries.constantCoeff a' = 0 → ν (θ - algebraMap S.Ser (RootClosure S.Ser) a') ≤ ts)
    (φ : S.Ser ≃ₐ[S.k] S.Ser) (hφ : ∀ s, φ (V.Y s) = MvPowerSeries.X s) :
    ∃ e : ℕ, 1 ≤ e ∧ p ^ e ∣ F.deg ∧ ∃ A₁ : MvPolynomial (Fin (m + 1)) S.k,
      (∀ d ∈ A₁.support, exponentWeight (fun s => V.w s + Z) d = ((p ^ e : ℕ) : ℝ) * ts) ∧
      (∀ h : FractionRing (MvPolynomial (Fin (m + 1)) S.k),
        h ^ p ≠ algebraMap (MvPolynomial (Fin (m + 1)) S.k) _ A₁) ∧
      tauDerivation_weightPart (fun s => V.w s + Z) ts ((F.deg : ℝ) * ts)
          ((Polynomial.taylor a ((F.f i).map S.red)).map φ.toRingHom) =
        (Polynomial.X ^ (p ^ e) -
          Polynomial.C (A₁ : MvPowerSeries (Fin (m + 1)) S.k)) ^ (F.deg / p ^ e) ∧
      ((((p ^ e : ℕ) : ℝ) * ts : ℝ) : WithTop ℝ) <
        ν ((θ - algebraMap S.Ser (RootClosure S.Ser) a) ^ (p ^ e) -
          algebraMap S.Ser (RootClosure S.Ser) (φ.symm (A₁ : MvPowerSeries (Fin (m + 1)) S.k))) := by
  exact reductionInit_maximal S F i V hVw Z hZ ν hν
    (reduction_roots_close S hw F hW c hadm i V hV hVw hΔ hbe Z hZ ν hν) θ hθ a ha0 ts hts0 hts hθa
    hmax φ hφ

theorem reduction_exists_lift (S : Setting p (m + 1)) (hw : ∀ s, 0 < S.centre.w s)
    (F : MonicSystem S.Lam ι) (hW : (F.map S.red).IsWeierstrass) (c : ι → S.BB)
    (hadm : (F.map S.io).Admissible c S.centre) (i : ι) (V : Centre (Fin (m + 1)) S.k) (hV : S.Dominates V)
    (hVw : ∀ s, 0 < V.w s ∧ V.w s ≤ 1) (hΔ : 0 ≤ S.defect V.Y)
    (hbe : ∀ s, (S.ubar (V.Y s)).toReal ≤ V.w s ∧
      V.w s ≤ (S.ubar (V.Y s)).toReal + 2 * S.defect V.Y) (Z : ℝ) (hZ : 0 ≤ Z) (ν : RealValuation (RootClosure S.Ser))
    (hν : ∀ a : S.Ser, ν (algebraMap S.Ser (RootClosure S.Ser) a) =
      centreValuation (reductionShift V Z hZ) a)
    (a : S.Ser) (ha0 : MvPowerSeries.constantCoeff a = 0) (s₀ : ℝ) (hs₀ : 0 < s₀)
    (hs₀Z : s₀ ≤ 1 + Z) (hroots : ∀ θ ∈ (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots, (s₀ : WithTop ℝ) ≤ ν (θ - algebraMap S.Ser (RootClosure S.Ser) a))
    (e : ℕ) (he : F.deg ≤ p ^ e) :
    ∃ a' : S.Ser, MvPowerSeries.constantCoeff a' = 0 ∧
      (s₀ : WithTop ℝ) ≤ centreValuation (reductionShift V Z hZ) a' ∧
      ENNReal.ofReal (1 - S.defect V.Y - (F.deg : ℝ) / ((p ^ e : ℕ) : ℝ)) ≤
        (plusSetting S (c i) (reduction_const_isIntegral S F hW c hadm i)
        (reduction_const_nonunit S F hW c hadm i)).ubar (MvPowerSeries.X 0 - tailEmb S.k (m + 1) (a + a')) := by
  exact reductionLift_exists S hw F hW i (c i) (reduction_const_isIntegral S F hW c hadm i)
    (reduction_const_nonunit S F hW c hadm i) (reduction_plus_facts S F hW c hadm i).2.1
    (reduction_plus_facts S F hW c hadm i).2.2.1 V hVw hΔ Z hZ ν hν a ha0 s₀ hs₀ hroots e he

theorem reduction_translation_bound (S : Setting p (m + 1)) (hw : ∀ s, 0 < S.centre.w s)
    (F : MonicSystem S.Lam ι) (hW : (F.map S.red).IsWeierstrass) (c : ι → S.BB)
    (hadm : (F.map S.io).Admissible c S.centre) (i : ι) (V : Centre (Fin (m + 1)) S.k) (hV : S.Dominates V)
    (hVw : ∀ s, 0 < V.w s ∧ V.w s ≤ 1) (hΔ : 0 ≤ S.defect V.Y)
    (hbe : ∀ s, (S.ubar (V.Y s)).toReal ≤ V.w s ∧
      V.w s ≤ (S.ubar (V.Y s)).toReal + 2 * S.defect V.Y) (Z : ℝ) (hZ : 0 ≤ Z) (ν : RealValuation (RootClosure S.Ser))
    (hν : ∀ a : S.Ser, ν (algebraMap S.Ser (RootClosure S.Ser) a) =
      centreValuation (reductionShift V Z hZ) a)
    (θ : RootClosure S.Ser) (hθ : θ ∈ (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots) (a : S.Ser)
    (ha0 : MvPowerSeries.constantCoeff a = 0) (ts : ℝ) (hts0 : 0 < ts) (hts : ts < 1 + Z)
    (hθa : ν (θ - algebraMap S.Ser (RootClosure S.Ser) a) = ts)
    (hmax : ∀ a' : S.Ser, MvPowerSeries.constantCoeff a' = 0 → ν (θ - algebraMap S.Ser (RootClosure S.Ser) a') ≤ ts)
    (e : ℕ) (he : F.deg ≤ p ^ e)
    (hlift : ENNReal.ofReal (1 - S.defect V.Y - (F.deg : ℝ) / ((p ^ e : ℕ) : ℝ)) ≤
      (plusSetting S (c i) (reduction_const_isIntegral S F hW c hadm i)
        (reduction_const_nonunit S F hW c hadm i)).ubar (MvPowerSeries.X 0 - tailEmb S.k (m + 1) a)) :
    1 + Z ≤ ts + (4 * S.defect V.Y + 2 * (F.deg : ℝ) / ((p ^ e : ℕ) : ℝ)) / p := by
  exact reductionTB_bound S hw F hW c hadm i V hV hVw hΔ hbe Z hZ ν hν θ hθ a ha0 ts hts0 hts hθa
    hmax e he hlift
    (fun φ hφ => reduction_maximal_translation_initial S hw F hW c hadm i V hV hVw hΔ hbe Z hZ ν hν θ
      hθ a ha0 ts hts0 hts hθa hmax φ hφ)
    (reduction_roots_close S hw F hW c hadm i V hV hVw hΔ hbe Z hZ ν hν)

theorem reduction_exists_close_translation (S : Setting p (m + 1)) (hw : ∀ s, 0 < S.centre.w s)
    (F : MonicSystem S.Lam ι) (hW : (F.map S.red).IsWeierstrass) (c : ι → S.BB)
    (hadm : (F.map S.io).Admissible c S.centre) (i : ι) (V : Centre (Fin (m + 1)) S.k) (hV : S.Dominates V)
    (hVw : ∀ s, 0 < V.w s ∧ V.w s ≤ 1) (hΔ : 0 ≤ S.defect V.Y)
    (hbe : ∀ s, (S.ubar (V.Y s)).toReal ≤ V.w s ∧
      V.w s ≤ (S.ubar (V.Y s)).toReal + 2 * S.defect V.Y) (Z : ℝ) (hZ : 0 ≤ Z) (ν : RealValuation (RootClosure S.Ser))
    (hν : ∀ a : S.Ser, ν (algebraMap S.Ser (RootClosure S.Ser) a) =
      centreValuation (reductionShift V Z hZ) a)
    (s : ℝ) (hs : s < 1 + Z - 4 * S.defect V.Y / p) :
    ∃ a : S.Ser, MvPowerSeries.constantCoeff a = 0 ∧
      ∀ θ ∈ (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots, (s : WithTop ℝ) < ν (θ - algebraMap S.Ser (RootClosure S.Ser) a) := by
  exact reductionClose_exists S F i hW V hVw Z hZ ν hν (S.defect V.Y) hΔ
    (reduction_roots_close S hw F hW c hadm i V hV hVw hΔ hbe Z hZ ν hν)
    (fun a e => ENNReal.ofReal (1 - S.defect V.Y - (F.deg : ℝ) / ((p ^ e : ℕ) : ℝ)) ≤
      (plusSetting S (c i) (reduction_const_isIntegral S F hW c hadm i)
        (reduction_const_nonunit S F hW c hadm i)).ubar
          (MvPowerSeries.X 0 - tailEmb S.k (m + 1) a))
    (fun a ha0 s₀ hs₀ hs₀Z hroots e he => reduction_exists_lift S hw F hW c hadm i V hV hVw hΔ hbe
      Z hZ ν hν a ha0 s₀ hs₀ hs₀Z hroots e he)
    (fun θ hθ a ha0 ts hts0 hts hθa hmax e he hl => reduction_translation_bound S hw F hW c hadm i
      V hV hVw hΔ hbe Z hZ ν hν θ hθ a ha0 ts hts0 hts hθa hmax e he hl) s hs

theorem reduction_plus_dominates (S : Setting p (m + 1)) (hw : ∀ s, 0 < S.centre.w s)
    (F : MonicSystem S.Lam ι) (hW : (F.map S.red).IsWeierstrass) (c : ι → S.BB)
    (hadm : (F.map S.io).Admissible c S.centre) (i : ι) (V : Centre (Fin (m + 1)) S.k) (hV : S.Dominates V)
    (hVw : ∀ s, 0 < V.w s ∧ V.w s ≤ 1) (hΔ : 0 ≤ S.defect V.Y)
    (hbe : ∀ s, (S.ubar (V.Y s)).toReal ≤ V.w s ∧
      V.w s ≤ (S.ubar (V.Y s)).toReal + 2 * S.defect V.Y) (Z : ℝ) (hZ : 0 ≤ Z) (ν : RealValuation (RootClosure S.Ser))
    (hν : ∀ a : S.Ser, ν (algebraMap S.Ser (RootClosure S.Ser) a) =
      centreValuation (reductionShift V Z hZ) a)
    (a : S.Ser) (ha0 : MvPowerSeries.constantCoeff a = 0)
    (ha : ∀ θ ∈ (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots, (1 : WithTop ℝ) < ν (θ - algebraMap S.Ser (RootClosure S.Ser) a)) :
    (plusSetting S (c i) (reduction_const_isIntegral S F hW c hadm i)
        (reduction_const_nonunit S F hW c hadm i)).Dominates
        (reductionPlusCentre V a ha0 (fun s => V.w s + Z) fun s => add_nonneg (V.nonneg s) hZ) ∧
      (plusSetting S (c i) (reduction_const_isIntegral S F hW c hadm i)
        (reduction_const_nonunit S F hW c hadm i)).Dominates
        (reductionPlusCentre V a ha0 (fun s => min (V.w s + Z) 1)
          fun s => le_min (add_nonneg (V.nonneg s) hZ) zero_le_one) ∧
      ∃ V'' : Centre (Fin (m + 1)) S.k, V''.Y = V.Y ∧ V''.w = (fun s => min (V.w s + Z) 1) ∧
        ∀ l : ℕ, 1 ≤ l → l ≤ F.deg →
          (Polynomial.taylor a ((F.f i).map S.red)).coeff (F.deg - l) ∈ V''.ideal l := by
  exact reductionPlus_dominates S hw F hW c hadm i (reduction_const_isIntegral S F hW c hadm i)
    (reduction_const_nonunit S F hW c hadm i) V hV Z hZ ν hν a ha0 ha
    (reduction_plus_facts S F hW c hadm i).2.1

theorem reduction_inv_le_of_defect_pos [Finite ι] [NeZero N] (g : Gauge N) (hg : g.Good p) (hmN : m + 1 ≤ N) (S : Setting.{u} p (m + 1))
    (hw : ∀ s, 0 < S.centre.w s) (F : MonicSystem S.Lam ι) (hW : (F.map S.red).IsWeierstrass)
    (c : ι → S.BB) (hadm : (F.map S.io).Admissible c S.centre) (V : Centre (Fin (m + 1)) S.k) (hV : S.Dominates V)
    (hVw : ∀ s, 0 < V.w s ∧ V.w s ≤ 1) (hΔ : 0 ≤ S.defect V.Y)
    (hbe : ∀ s, (S.ubar (V.Y s)).toReal ≤ V.w s ∧
      V.w s ≤ (S.ubar (V.Y s)).toReal + 2 * S.defect V.Y)
    (hpsi : g.psi V.w ≤ g.psi S.centre.w - gaugeKappa (m + 1) * g.c ⟨m, by omega⟩ * S.defect V.Y)
    (hΔpos : 0 < S.defect V.Y) :
    (F.map S.red).inv g ≤
      ENNReal.ofReal (g.psi S.centre.w - gaugeKappa (m + 1) * g.c ⟨m, by omega⟩ *
        S.defect V.Y / 2) := by
  exact reductionDefectPos_inv_le g hg hmN S F V hpsi hΔpos
    (fun i Z hZ ν hν s hs => reduction_exists_close_translation S hw F hW c hadm i V hV hVw hΔ hbe
      Z hZ ν hν s hs)
    (fun i Z hZ ν hν a ha0 ha => (reduction_plus_dominates S hw F hW c hadm i V hV hVw hΔ hbe
      Z hZ ν hν a ha0 ha).2.2)

theorem reduction_exists_translation_of_lifts (S : Setting.{u} p (m + 1))
    (F : MonicSystem S.Lam ι) (hW : (F.map S.red).IsWeierstrass) (c : ι → S.BB)
    (hadm : (F.map S.io).Admissible c S.centre) (i : ι) (d : ℕ → ℝ)
    (hd : ∀ j, 0 < d j ∧ d j ≤ 1) (hd0 : Filter.Tendsto d Filter.atTop (nhds 0))
    (a : ℕ → S.Ser) (ha0 : ∀ j, MvPowerSeries.constantCoeff (a j) = 0) (lb : ℕ → ℝ)
    (hlb : Filter.Tendsto lb Filter.atTop (nhds 1))
    (hlift : ∀ j, ENNReal.ofReal (lb j) ≤
      (plusSetting (S.filled (d j)) (c i) (reduction_const_isIntegral S F hW c hadm i)
        (reduction_const_nonunit S F hW c hadm i)).ubar
          (MvPowerSeries.X 0 - tailEmb S.k (m + 1) (a j))) :
    ∃ ĉ : S.Lam, PowerSeries.constantCoeff (R := S.k) (MvPowerSeries.constantCoeff ĉ) = 0 ∧
      S.io ĉ - c i ∈ S.centre.ideal 1 := by
  exact reductionLifts_exists_translation S (c i) (reduction_const_isIntegral S F hW c hadm i)
    (reduction_const_nonunit S F hW c hadm i) d hd hd0 a ha0 lb hlb hlift

theorem reduction_dim_zero (S : Setting.{u} p 0) (F : MonicSystem S.Lam ι)
    (hW : (F.map S.red).IsWeierstrass) (c : ι → S.BB)
    (hadm : (F.map S.io).Admissible c S.centre) : HasGoodReductionTranslation S F c := by
  exact reductionDimZero_hasGoodReductionTranslation S F hW c hadm

theorem reduction_admissible_of_translation {n : ℕ} (S : Setting.{u} p n)
    (F : MonicSystem S.Lam ι) (c : ι → S.BB) (hadm : (F.map S.io).Admissible c S.centre)
    (Xc : Fin n → S.Lam) (hX : S.IsCoordinates Xc)
    (hev : ∀ s, 0 < S.centre.w s → S.ev (Xc s) = 0) (C' : Centre (Fin n) S.K')
    (hY : C'.Y = S.recentred Xc) (hw' : C'.w = S.centre.w) (hE : S.centre.Equiv C')
    (ĉ : ι → S.Lam)
    (hĉ0 : ∀ i, PowerSeries.constantCoeff (R := S.k) (MvPowerSeries.constantCoeff (ĉ i)) = 0)
    (hĉ : ∀ i, S.io (ĉ i) - c i ∈ S.centre.ideal 1) :
    (∃ V : Centre (Fin n) S.k, V.Y = (fun s => S.red (Xc s)) ∧ V.w = S.centre.w ∧
        (F.map S.red).Admissible (fun i => S.red (ĉ i)) V) ∧
      ∀ i (l : ℕ), 1 ≤ l → l ≤ F.deg →
        (Polynomial.taylor (ĉ i) (F.f i)).coeff (F.deg - l) ∈
          Ideal.span {h | ∃ b : Fin n →₀ ℕ, (l : ℝ) ≤ exponentWeight S.centre.w b ∧
            ∏ s, Xc s ^ b s = h} := by
  exact translationAdmissible_of_goodReduction S F c hadm Xc hX hev C' hY hw' hE ĉ hĉ0 hĉ

end MonicSystem

end LargeCharacteristic

end

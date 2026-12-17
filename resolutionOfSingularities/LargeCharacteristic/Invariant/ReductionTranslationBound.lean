import LargeCharacteristic.Invariant.ReductionStepsDefs
import LargeCharacteristic.Invariant.ReductionConst
import LargeCharacteristic.LimitLemma.InseparableStep
import LargeCharacteristic.LimitLemma.TauLemma
import LargeCharacteristic.Invariant.ReductionTauUpper
import LargeCharacteristic.Invariant.ReductionTranslationLower

noncomputable section

namespace LargeCharacteristic

open LimitLemma MonicSystem

variable {p m : ℕ} [Fact p.Prime] {ι : Type*}

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

theorem reductionTB_exists_derivation (S : Setting p (m + 1)) (V : Centre (Fin (m + 1)) S.k)
    (Z : ℝ) (hZ : 0 ≤ Z) (A₁ : MvPolynomial (Fin (m + 1)) S.k)
    (hA₁p : ∀ h : FractionRing (MvPolynomial (Fin (m + 1)) S.k),
      h ^ p ≠ algebraMap (MvPolynomial (Fin (m + 1)) S.k) _ A₁) :
    ∃ (Dt : TauDerivation S.k (Fin (m + 1)) (fun s => V.w s + Z)) (o : ℕ),
      Dt.IsShiftOrTaylor p o ∧
        PowerSeries.coeff 1 (Dt.tr (A₁ : MvPowerSeries (Fin (m + 1)) S.k)) ≠ 0 := by
  obtain ⟨D, o, hDo, hne⟩ := inseparable_exists_tauDerivation (fun s => V.w s + Z)
    (fun s => add_nonneg (V.nonneg s) hZ) A₁ 1 one_ne_zero (by
      rintro ⟨f, hf⟩
      apply hA₁p f
      rw [hf, map_one, div_one])
  have h1 : PowerSeries.coeff 1 (D.tr ((1 : MvPolynomial (Fin (m + 1)) S.k) :
      MvPowerSeries (Fin (m + 1)) S.k)) = 0 := by
    rw [MvPolynomial.coe_one, map_one, PowerSeries.coeff_one, if_neg one_ne_zero]
  have hdA : PowerSeries.coeff 1 (D.tr (A₁ : MvPowerSeries (Fin (m + 1)) S.k)) ≠ 0 := by
    rw [h1, mul_zero, MvPolynomial.coe_one, mul_one] at hne
    exact hne
  exact ⟨D, o, hDo, hdA⟩

theorem reductionTB_lower (S : Setting p (m + 1)) (hw : ∀ s, 0 < S.centre.w s)
    (F : MonicSystem S.Lam ι) (hW : (F.map S.red).IsWeierstrass) (c : ι → S.BB)
    (hadm : (F.map S.io).Admissible c S.centre) (i : ι) (V : Centre (Fin (m + 1)) S.k)
    (hV : S.Dominates V) (hVw : ∀ s, 0 < V.w s ∧ V.w s ≤ 1) (hΔ : 0 ≤ S.defect V.Y)
    (hbe : ∀ s, (S.ubar (V.Y s)).toReal ≤ V.w s ∧
      V.w s ≤ (S.ubar (V.Y s)).toReal + 2 * S.defect V.Y) (Z : ℝ) (hZ : 0 ≤ Z)
    (ν : RealValuation (RootClosure S.Ser))
    (hν : ∀ a : S.Ser, ν (algebraMap S.Ser (RootClosure S.Ser) a) =
      centreValuation (reductionShift V Z hZ) a)
    (θ : RootClosure S.Ser)
    (hθ : θ ∈ (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots) (a : S.Ser)
    (ha0 : MvPowerSeries.constantCoeff a = 0) (ts : ℝ) (hts0 : 0 < ts) (hts : ts < 1 + Z)
    (hθa : ν (θ - algebraMap S.Ser (RootClosure S.Ser) a) = ts)
    (hmax : ∀ a' : S.Ser, MvPowerSeries.constantCoeff a' = 0 →
      ν (θ - algebraMap S.Ser (RootClosure S.Ser) a') ≤ ts)
    (e : ℕ) (he : F.deg ≤ p ^ e)
    (hlift : ENNReal.ofReal (1 - S.defect V.Y - (F.deg : ℝ) / ((p ^ e : ℕ) : ℝ)) ≤
      (plusSetting S (c i) (reductionConst_isIntegral S F c hadm i)
        (reductionConst_nonunit S F hW c hadm i)).ubar (MvPowerSeries.X 0 - tailEmb S.k (m + 1) a))
    (φ : S.Ser ≃ₐ[S.k] S.Ser) (hφ : ∀ s, φ (V.Y s) = MvPowerSeries.X s)
    (e' : ℕ) (he' : 1 ≤ e') (hq : p ^ e' ∣ F.deg) (A₁ : MvPolynomial (Fin (m + 1)) S.k)
    (hA₁w : ∀ d ∈ A₁.support, exponentWeight (fun s => V.w s + Z) d = ((p ^ e' : ℕ) : ℝ) * ts)
    (hA₁p : ∀ h : FractionRing (MvPolynomial (Fin (m + 1)) S.k),
      h ^ p ≠ algebraMap (MvPolynomial (Fin (m + 1)) S.k) _ A₁)
    (hwp : tauDerivation_weightPart (fun s => V.w s + Z) ts ((F.deg : ℝ) * ts)
        ((Polynomial.taylor a ((F.f i).map S.red)).map φ.toRingHom) =
      (Polynomial.X ^ (p ^ e') - Polynomial.C (A₁ : MvPowerSeries (Fin (m + 1)) S.k)) ^ (F.deg / p ^ e'))
    (hA₁ν : ((((p ^ e' : ℕ) : ℝ) * ts : ℝ) : WithTop ℝ) <
      ν ((θ - algebraMap S.Ser (RootClosure S.Ser) a) ^ (p ^ e') -
        algebraMap S.Ser (RootClosure S.Ser) (φ.symm (A₁ : MvPowerSeries (Fin (m + 1)) S.k))))
    (Dt : TauDerivation S.k (Fin (m + 1)) (fun s => V.w s + Z)) (o : ℕ)
    (hDt : Dt.IsShiftOrTaylor p o)
    (hdA : PowerSeries.coeff 1 (Dt.tr (A₁ : MvPowerSeries (Fin (m + 1)) S.k)) ≠ 0)
    (th : Fin F.deg → RootClosure S.Ser)
    (hth : (Polynomial.taylor a ((F.f i).map S.red)).map (algebraMap S.Ser (RootClosure S.Ser)) =
      ∏ b, (Polynomial.X - Polynomial.C (th b)))
    (b₀ : Fin F.deg) (hb₀ : th b₀ = θ - algebraMap S.Ser (RootClosure S.Ser) a)
    (A' : Subalgebra S.Ser (RootClosure S.Ser)) (hA' : A' = Algebra.adjoin S.Ser (Set.range th))
    (E : IntermediateField (FractionRing S.Ser) (RootClosure S.Ser))
    (hE : E = IntermediateField.adjoin (FractionRing S.Ser) (Set.range th))
    (Vt : RealValuation (RootClosure (PowerSeries A')))
    (hVt : ∀ (G : PowerSeries A') (r : ℝ),
      (r : WithTop ℝ) ≤ Vt (algebraMap (PowerSeries A') _ G) ↔
        ∀ l : ℕ, ((r - l * (Dt.shift + (4 * S.defect V.Y + 2 * (F.deg : ℝ) / ((p ^ e : ℕ) : ℝ))) : ℝ) :
          WithTop ℝ) ≤ ν ((PowerSeries.coeff l G : A') : RootClosure S.Ser))
    (ψ : E →+* RootClosure (PowerSeries A'))
    (hψ1 : ∀ g : S.Ser, ψ (algebraMap S.Ser E g) =
      algebraMap (PowerSeries A') _ (PowerSeries.map (algebraMap S.Ser A') (Dt.conj φ g)))
    (hψ2 : ∀ u : E, Vt (ψ u) = ν u)
    (hψ3 : ∀ b, ∃ u : E, (u : RootClosure S.Ser) = th b ∧
      ((Polynomial.taylor a ((F.f i).map S.red)).map
        ((algebraMap (PowerSeries A') (RootClosure (PowerSeries A'))).comp
          ((PowerSeries.map (algebraMap S.Ser A')).comp (Dt.conj φ)))).eval (ψ u) = 0) :
    (((F.deg : ℝ) * (1 + Z) : ℝ) : WithTop ℝ) ≤ Vt (Polynomial.eval
        (algebraMap (PowerSeries A') (RootClosure (PowerSeries A'))
          (PowerSeries.C (⟨th b₀, hA' ▸ Algebra.subset_adjoin (Set.mem_range_self b₀)⟩ : A')))
        ((Polynomial.taylor a ((F.f i).map S.red)).map
          ((algebraMap (PowerSeries A') (RootClosure (PowerSeries A'))).comp
            ((PowerSeries.map (algebraMap S.Ser A')).comp (Dt.conj φ))))) := by
  exact reductionTBL_lower S hw F hW c hadm i V hV hVw hΔ hbe Z hZ ν hν θ hθ a ha0 ts hts0 hts hθa
    hmax e he hlift φ hφ e' he' hq A₁ hA₁w hA₁p hwp hA₁ν Dt o hDt hdA th hth b₀ hb₀ A' hA' E hE Vt
    hVt ψ hψ1 hψ2 hψ3

theorem reductionTB_upper (S : Setting p (m + 1)) (hw : ∀ s, 0 < S.centre.w s)
    (F : MonicSystem S.Lam ι) (hW : (F.map S.red).IsWeierstrass) (c : ι → S.BB)
    (hadm : (F.map S.io).Admissible c S.centre) (i : ι) (V : Centre (Fin (m + 1)) S.k)
    (hV : S.Dominates V) (hVw : ∀ s, 0 < V.w s ∧ V.w s ≤ 1) (hΔ : 0 ≤ S.defect V.Y)
    (hbe : ∀ s, (S.ubar (V.Y s)).toReal ≤ V.w s ∧
      V.w s ≤ (S.ubar (V.Y s)).toReal + 2 * S.defect V.Y) (Z : ℝ) (hZ : 0 ≤ Z)
    (ν : RealValuation (RootClosure S.Ser))
    (hν : ∀ a : S.Ser, ν (algebraMap S.Ser (RootClosure S.Ser) a) =
      centreValuation (reductionShift V Z hZ) a)
    (θ : RootClosure S.Ser)
    (hθ : θ ∈ (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots) (a : S.Ser)
    (ha0 : MvPowerSeries.constantCoeff a = 0) (ts : ℝ) (hts0 : 0 < ts) (hts : ts < 1 + Z)
    (hθa : ν (θ - algebraMap S.Ser (RootClosure S.Ser) a) = ts)
    (hmax : ∀ a' : S.Ser, MvPowerSeries.constantCoeff a' = 0 →
      ν (θ - algebraMap S.Ser (RootClosure S.Ser) a') ≤ ts)
    (e : ℕ) (he : F.deg ≤ p ^ e)
    (hlift : ENNReal.ofReal (1 - S.defect V.Y - (F.deg : ℝ) / ((p ^ e : ℕ) : ℝ)) ≤
      (plusSetting S (c i) (reductionConst_isIntegral S F c hadm i)
        (reductionConst_nonunit S F hW c hadm i)).ubar (MvPowerSeries.X 0 - tailEmb S.k (m + 1) a))
    (φ : S.Ser ≃ₐ[S.k] S.Ser) (hφ : ∀ s, φ (V.Y s) = MvPowerSeries.X s)
    (e' : ℕ) (he' : 1 ≤ e') (hq : p ^ e' ∣ F.deg) (A₁ : MvPolynomial (Fin (m + 1)) S.k)
    (hA₁w : ∀ d ∈ A₁.support, exponentWeight (fun s => V.w s + Z) d = ((p ^ e' : ℕ) : ℝ) * ts)
    (hA₁p : ∀ h : FractionRing (MvPolynomial (Fin (m + 1)) S.k),
      h ^ p ≠ algebraMap (MvPolynomial (Fin (m + 1)) S.k) _ A₁)
    (hwp : tauDerivation_weightPart (fun s => V.w s + Z) ts ((F.deg : ℝ) * ts)
        ((Polynomial.taylor a ((F.f i).map S.red)).map φ.toRingHom) =
      (Polynomial.X ^ (p ^ e') - Polynomial.C (A₁ : MvPowerSeries (Fin (m + 1)) S.k)) ^ (F.deg / p ^ e'))
    (hA₁ν : ((((p ^ e' : ℕ) : ℝ) * ts : ℝ) : WithTop ℝ) <
      ν ((θ - algebraMap S.Ser (RootClosure S.Ser) a) ^ (p ^ e') -
        algebraMap S.Ser (RootClosure S.Ser) (φ.symm (A₁ : MvPowerSeries (Fin (m + 1)) S.k))))
    (Dt : TauDerivation S.k (Fin (m + 1)) (fun s => V.w s + Z)) (o : ℕ)
    (hDt : Dt.IsShiftOrTaylor p o)
    (hdA : PowerSeries.coeff 1 (Dt.tr (A₁ : MvPowerSeries (Fin (m + 1)) S.k)) ≠ 0)
    (th : Fin F.deg → RootClosure S.Ser)
    (hth : (Polynomial.taylor a ((F.f i).map S.red)).map (algebraMap S.Ser (RootClosure S.Ser)) =
      ∏ b, (Polynomial.X - Polynomial.C (th b)))
    (b₀ : Fin F.deg) (hb₀ : th b₀ = θ - algebraMap S.Ser (RootClosure S.Ser) a)
    (A' : Subalgebra S.Ser (RootClosure S.Ser)) (hA' : A' = Algebra.adjoin S.Ser (Set.range th))
    (E : IntermediateField (FractionRing S.Ser) (RootClosure S.Ser))
    (hE : E = IntermediateField.adjoin (FractionRing S.Ser) (Set.range th))
    (Vt : RealValuation (RootClosure (PowerSeries A')))
    (hVt : ∀ (G : PowerSeries A') (r : ℝ),
      (r : WithTop ℝ) ≤ Vt (algebraMap (PowerSeries A') _ G) ↔
        ∀ l : ℕ, ((r - l * (Dt.shift + (4 * S.defect V.Y + 2 * (F.deg : ℝ) / ((p ^ e : ℕ) : ℝ))) : ℝ) :
          WithTop ℝ) ≤ ν ((PowerSeries.coeff l G : A') : RootClosure S.Ser))
    (ψ : E →+* RootClosure (PowerSeries A'))
    (hψ1 : ∀ g : S.Ser, ψ (algebraMap S.Ser E g) =
      algebraMap (PowerSeries A') _ (PowerSeries.map (algebraMap S.Ser A') (Dt.conj φ g)))
    (hψ2 : ∀ u : E, Vt (ψ u) = ν u)
    (hψ3 : ∀ b, ∃ u : E, (u : RootClosure S.Ser) = th b ∧
      ((Polynomial.taylor a ((F.f i).map S.red)).map
        ((algebraMap (PowerSeries A') (RootClosure (PowerSeries A'))).comp
          ((PowerSeries.map (algebraMap S.Ser A')).comp (Dt.conj φ)))).eval (ψ u) = 0)
    (hthb : ∀ b, (ts : WithTop ℝ) ≤ ν (th b)) :
    Vt (Polynomial.eval
        (algebraMap (PowerSeries A') (RootClosure (PowerSeries A'))
          (PowerSeries.C (⟨th b₀, hA' ▸ Algebra.subset_adjoin (Set.mem_range_self b₀)⟩ : A')))
        ((Polynomial.taylor a ((F.f i).map S.red)).map
          ((algebraMap (PowerSeries A') (RootClosure (PowerSeries A'))).comp
            ((PowerSeries.map (algebraMap S.Ser A')).comp (Dt.conj φ))))) ≤
      (((F.deg : ℝ) * ts + ((F.deg / p ^ e' : ℕ) : ℝ) *
        (4 * S.defect V.Y + 2 * (F.deg : ℝ) / ((p ^ e : ℕ) : ℝ)) : ℝ) : WithTop ℝ) := by
  exact reductionTauUpper_bound S hw F hW c hadm i V hV hVw hΔ hbe Z hZ ν hν θ hθ a ha0 ts hts0 hts
    hθa hmax e he hlift φ hφ e' he' hq A₁ hA₁w hA₁p hwp hA₁ν Dt o hDt hdA th hth b₀ hb₀ A' hA' E hE
    Vt hVt ψ hψ1 hψ2 hψ3 hthb

end LargeCharacteristic

end

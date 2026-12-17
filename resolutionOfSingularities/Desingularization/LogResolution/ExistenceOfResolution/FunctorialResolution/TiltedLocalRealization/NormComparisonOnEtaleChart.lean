import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.LogLiftConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.LowerBoundsAndNormalCrossings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.GlobalBound
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.CentreMembership
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.ChartTilt
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.FiniteGeneratorsOfNorm
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.HenselianTiltLift
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.NormTransport
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.PrimesUnderOpenImmersion
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.ValuationBounds
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.NormComparisonOnEtaleChart
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.norm_comparison_on_etale_chart {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J : X.V.IdealSheafData) (D : ℕ) (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallStable X J)
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (hχ : χ.IsStrictWithColours X L γ)
    (χ₄ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (Ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χ.C χ₄.C) (hΨ : Ψ.Φ.Etale)
    (ψq : (χ.S ⧸ Ideal.span {χ.C.equation p}) →+* (χ₄.S ⧸ Ideal.span {χ₄.C.equation p}))
    (hψq : ψq.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Ψ.Φ)
    (hψc : χ₄.c = Spec.map (CommRingCat.ofHom ψq) ≫ χ.c)
    (hoi : IsOpenImmersion (Spec.map (CommRingCat.ofHom ψq)))
    (χ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L₁ : Fin s → Finset (Fin χ₁.n)) (γ₁ : Fin χ₁.n → ℕ) (hχ₁ : χ₁.IsStrictWithColours X L₁ γ₁)
    (tb₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ₁.S) (Jb₁ : tb₁.Vb.X.IdealSheafData) (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsTiltIdeal X J D χ₁ L₁ tb₁ Jb₁)
    (Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χ₁.C χ₄.C)
    (φq : (χ₁.S ⧸ Ideal.span {χ₁.C.equation p}) →+* (χ₄.S ⧸ Ideal.span {χ₄.C.equation p}))
    (hφq : φq.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ.Φ)
    (hφc : χ₄.c = Spec.map (CommRingCat.ofHom φq) ≫ χ₁.c)
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hac : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp)
    (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp) (j : χ.S →+* WittVector p O) (τb : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* O)
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ.C j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb))
    (Q : Ideal χ₄.S) [hQp : Q.IsPrime] (hQ : Q.comap Ψ.Φ = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.valuationLtOneIdeal Vp).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb)) :
    ∃ a : χ.S, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J ^ D ≤ (Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb a) : ℝ) ∧
      ∀ (j' : χ.S →+* WittVector p O) (τb' : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* O),
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j' → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ.C j' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb') → (∀ x, Vp.v (τb' x) < 1 ↔ Vp.v (τb x) < 1) →
        (Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb' a) : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j' J ^ D := by
  classical
  set f : χ.S := ∏ i, χ.C.coord i ^ χ.C.α i with hf
  have hmemQ : ∀ x, Ψ.Φ x ∈ Q ↔ Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb x) < 1 := fun x => by
    rw [← Ideal.mem_comap, hQ]; rfl
  have hpQ : ((p : ℕ) : χ₄.S) ∈ Q := by
    have := (hmemQ ((p : ℕ) : χ.S)).2 (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.chartTilt_natCast_p, map_zero]; exact zero_lt_one)
    rwa [map_natCast] at this
  have hFQ : χ₄.C.equation p ∈ Q := by
    have h1 : Ψ.Φ (χ.C.equation p) ∈ Q := by
      rw [hmemQ]; unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation
      rw [map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.chartTilt_natCast_p, zero_sub, Valuation.map_neg, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.chartTilt_monomial, Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (Vp.le_one _)) hc.1.2
    rw [Ψ.map_relation] at h1
    exact (hQp.mem_or_mem h1).resolve_left (fun hv => hQp.ne_top (Ideal.eq_top_of_isUnit_mem _ hv Ψ.v_unit))
  have hspan : Ideal.span {Ψ.Φ (χ.C.equation p)} = Ideal.span {χ₄.C.equation p} := by
    rw [Ψ.map_relation]; exact Ideal.span_singleton_mul_left_unit Ψ.v_unit _
  have H1 : ∀ b t : χ₄.S, t ∉ Q → ∃ (a s : χ.S) (u : χ₄.S), Ψ.Φ s ∉ Q ∧ u ∉ Q ∧
      u * (Ψ.Φ s * b - t * Ψ.Φ a) ∈ Ideal.span {Ψ.Φ (χ.C.equation p)} := by
    rw [hspan]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.exists_fraction_of_openImmersion_quotient Ψ.Φ (χ.C.equation p) (χ₄.C.equation p) ψq hψq hoi Q hFQ
  have hdesc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.exists_descent_pow p Ψ.Φ (χ.C.equation p) f χ.C.g rfl Q H1
  obtain ⟨η, hη⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.exists_tilt_lift_of_etale Vp hac Ψ.Φ hΨ τb Q hpQ hQ
  haveI : IsNoetherianRing (χ₁.S ⧸ Ideal.span {((p : ℕ) : χ₁.S)}) := by
    obtain ⟨N, φ, hφ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.finiteType_tilt_of_strict X χ₁ L₁ γ₁ hχ₁
    exact isNoetherianRing_of_surjective _ _ φ hφ
  obtain ⟨G, h0G, hG⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.exists_finite_generators_norm tb₁ Jb₁
  obtain ⟨g₁, hg₁, hg₁max⟩ := Finset.exists_max_image G (fun g => Vp.v ((η.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Φ.Φ)) g)) ⟨0, h0G⟩
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Φ.Φ g₁)
  obtain ⟨N, hN⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.exists_monomial_pow_tiltBounded X J D hJ χ L γ hχ
  obtain ⟨a, s₀, u, d, hs₀, hu, hm⟩ := hdesc (N + 1) b
  have key : ∀ (j' : χ.S →+* WittVector p O) (τb' : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* O)
      (η' : (χ₄.S ⧸ Ideal.span {((p : ℕ) : χ₄.S)}) →+* O), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j' → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ.C j' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb') →
      η'.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Ψ.Φ) = τb' → (∀ x, Vp.v (τb' x) < 1 ↔ Vp.v (τb x) < 1) →
      Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb' s₀) = 1 ∧
      Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb' s₀ * (η'.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Φ.Φ)) g₁ - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb' a) ≤ Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb')) ^ (N + 1) ∧
      (Vp.v ((η'.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Φ.Φ)) g₁) : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j' J ^ D ∧
      ((Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb')) ^ N : ℝ≥0) : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j' J ^ D ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j' J ^ D = ((G.sup fun g => Vp.v ((η'.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Φ.Φ)) g) : ℝ≥0) : ℝ) := by
    intro j' τb' η' hj' hc' hη' hctr
    have hQ' : Q.comap Ψ.Φ = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.valuationLtOneIdeal Vp).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb') := by
      rw [hQ]; ext x; exact (hctr _).symm
    have hcen := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.mem_iff_valuation_lt_one Vp Ψ ψq hψq hoi Q hFQ τb' hQ' hc'.1 η' hη'
    have hcomp : ∀ x, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom η' (Ψ.Φ x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb' x := fun x => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.chartTilt_apply_tiltMap, hη']
    have hb' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom η' b = (η'.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Φ.Φ)) g₁ := by
      show η' (Ideal.Quotient.mk _ b) = _; rw [hb]; rfl
    have htp := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.isTiltPoint_of_logLift Vp Ψ η' (by rw [hη']; exact hc'.1)
    have hnt := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.norm_transport_along_common_chart X J D hJ χ L γ hχ χ₄ Ψ ψq hψq hψc χ₁ L₁ tb₁ Jb₁ hT Φ φq hφq hφc O Vp hac hF1 η'
      htp.1 j' hj' (by rw [hη']; exact hc')
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← hcomp]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.valuation_eq_one_of_not_mem Vp.v Vp.le_one (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom η') Q hcen _ hs₀
    · have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.valuation_le_pow p Vp.v Vp.le_one (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom η') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.chartTilt_natCast_p η') Q hcen _ _ u d (N + 1) hu hm
      rw [map_sub, map_mul, hcomp, hcomp, hb', hcomp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.chartTilt_monomial] at this
      exact this
    · rw [hnt, hG]
      exact_mod_cast Finset.le_sup (f := fun g => Vp.v ((η'.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Φ.Φ)) g)) hg₁
    · have := hN O Vp hac hF1 j' τb' hj' hc'
      rw [map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.chartTilt_monomial, map_pow] at this
      exact_mod_cast this
    · rw [hnt, hG]
  obtain ⟨h1, h2, h3, h4, h5⟩ := key j τb η hj hc hη (fun _ => Iff.rfl)
  refine ⟨a, ?_, ?_⟩
  · have hϖ0 : 0 < Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb)) := by
      refine pos_iff_ne_zero.2 fun h0 => hc.1.1 (Vp.eq_zero _ h0)
    have hlt : Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb s₀ * (η.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Φ.Φ)) g₁ - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb a) <
        Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb s₀ * (η.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Φ.Φ)) g₁) := by
      rw [map_mul, h1, one_mul]
      have hmax : ((G.sup fun g => Vp.v ((η.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Φ.Φ)) g)) : ℝ≥0) = Vp.v ((η.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Φ.Φ)) g₁) :=
        le_antisymm (Finset.sup_le hg₁max) (Finset.le_sup (f := fun g => Vp.v ((η.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Φ.Φ)) g)) hg₁)
      have h6 : Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb)) ^ N ≤ Vp.v ((η.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Φ.Φ)) g₁) := by
        rw [← hmax]; exact_mod_cast h4.trans h5.le
      exact lt_of_le_of_lt h2 (lt_of_lt_of_le (pow_lt_pow_right_of_lt_one₀ hϖ0 hc.1.2 (Nat.lt_succ_self N)) h6)
    have heq : Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb a) = Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb s₀ * (η.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Φ.Φ)) g₁) := by
      have := Valuation.map_sub_eq_of_lt_left Vp.v hlt
      rwa [sub_sub_cancel] at this
    rw [heq, map_mul, h1, one_mul]
    have hmax : ((G.sup fun g => Vp.v ((η.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Φ.Φ)) g)) : ℝ≥0) = Vp.v ((η.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Φ.Φ)) g₁) :=
      le_antisymm (Finset.sup_le hg₁max) (Finset.le_sup (f := fun g => Vp.v ((η.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Φ.Φ)) g)) hg₁)
    rw [h5, hmax]
  · intro j' τb' hj' hc' hctr
    have hQ' : Q.comap Ψ.Φ = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.valuationLtOneIdeal Vp).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb') := by
      rw [hQ]; ext x; exact (hctr _).symm
    obtain ⟨η', hη'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.exists_tilt_lift_of_etale Vp hac Ψ.Φ hΨ τb' Q hpQ hQ'
    obtain ⟨k1, k2, k3, k4, -⟩ := key j' τb' η' hj' hc' hη' hctr
    have hϖ1 : Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb')) ^ (N + 1) ≤ Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb')) ^ N :=
      pow_le_pow_of_le_one zero_le (Vp.le_one _) (Nat.le_succ N)
    have hA : Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb' s₀ * (η'.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Φ.Φ)) g₁) = Vp.v ((η'.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Φ.Φ)) g₁) := by
      rw [map_mul, k1, one_mul]
    have hle : (Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb' a) : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j' J ^ D := by
      have e1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb' a = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb' s₀ * (η'.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Φ.Φ)) g₁ -
          (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb' s₀ * (η'.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Φ.Φ)) g₁ - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb' a) := by ring
      rw [e1]
      have hm1 : (Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb' s₀ * (η'.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Φ.Φ)) g₁) : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j' J ^ D := by
        rw [hA]; exact k3
      have hm2 : (Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb' s₀ * (η'.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.reductionModP p Φ.Φ)) g₁ - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb' a) : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j' J ^ D := by
        refine le_trans ?_ k4
        exact_mod_cast k2.trans hϖ1
      have hnn : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j' J ^ D := pow_nonneg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.chartIdealUntiltNorm_nonneg Vp χ j' J) D
      lift _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j' J ^ D to ℝ≥0 using hnn with r hr
      exact_mod_cast Valuation.map_sub_le Vp.v (by exact_mod_cast hm1) (by exact_mod_cast hm2)
    exact hle

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltedLocalRealization.NormComparisonOnEtaleChart

import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.TiltMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.BoundednessConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.IntegralClosure
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.TiltIdealSheaves
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.PowerBound
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.FiniteTypeLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.LocalIntegralClosureTest
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.ValuationNormOfPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.BallPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IdealIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IdealIntegralClosureSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.GlobalBound
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.valuationLtOneIdeal (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : Ideal O where
  carrier := {y | Vp.v y < 1}
  zero_mem' := by simp
  add_mem' {x y} hx hy := lt_of_le_of_lt (Vp.v.map_add x y) (max_lt hx hy)
  smul_mem' c x hx := by
    show Vp.v (c * x) < 1
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (Vp.le_one c)) hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.mem_valuationLtOneIdeal_iff (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (y : O) : y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.valuationLtOneIdeal Vp ↔ Vp.v y < 1 := Iff.rfl

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.valuationLtOneIdeal_isPrime (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.valuationLtOneIdeal Vp).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.mem_valuationLtOneIdeal_iff, map_one]; exact lt_irrefl _
  · intro x y hxy
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.mem_valuationLtOneIdeal_iff, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.mem_valuationLtOneIdeal_iff]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.mem_valuationLtOneIdeal_iff, map_mul] at hxy
    by_contra h
    rw [not_or, not_lt, not_lt] at h
    have hx : Vp.v x = 1 := le_antisymm (Vp.le_one x) h.1
    have hy : Vp.v y = 1 := le_antisymm (Vp.le_one y) h.2
    rw [hx, hy, one_mul] at hxy
    exact lt_irrefl _ hxy

end

variable {p : ℕ} [hp : Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.chartIdealUntiltNorm_nonneg {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}}
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) (J : V.IdealSheafData) : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J :=
  Real.sSup_nonneg (by rintro _ ⟨s, _, rfl⟩; exact NNReal.coe_nonneg _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.finiteType_tilt_of_strict {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ)
    (hL : χ.IsStrictWithColours X L γ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.IsFiniteTypeOverZMod p (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) := by
  obtain ⟨-, -, ⟨f, hf⟩, -⟩ := hL
  have h1 : ((Ideal.Quotient.mk (Ideal.span {((p : ℕ) : χ.S)})).comp f).FiniteType :=
    RingHom.FiniteType.comp (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective) hf
  have h2 : (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : χ.S)})).comp f =
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.zmodToQuotientByP p χ.S).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.localIntegersToZMod p) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.localIntegers_ringHom_ext p _ _
  rw [h2] at h1
  let e : ZMod p ≃+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p := ULift.ringEquiv.symm
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.isFiniteTypeOverZMod_of_finiteType e.toRingHom e.surjective _ (RingHom.FiniteType.of_comp_finiteType h1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.valuation_map_le_of_mem_integralClosure_pow {A O : Type u} [CommRing A] [CommRing O] (v : Valuation O ℝ≥0) (hv1 : ∀ x, v x ≤ 1)
    (φ : A →+* O) (K : Ideal A) (m : ℝ≥0) (hK : ∀ a ∈ K, v (φ a) ≤ m) (D : ℕ) (y : A)
    (hy : y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureIdeal (K ^ D)) : v (φ y) ≤ m ^ D := by
  have h1 : φ y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureIdeal ((K ^ D).map φ) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.map_integralClosureIdeal_le φ _ (Ideal.mem_map_of_mem φ hy)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.mem_integralClosureIdeal_iff] at h1
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.valuation_le_of_integralDependence v hv1 ?_ h1
  intro b hb
  rw [Ideal.map_pow] at hb
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.valuation_le_pow_of_mem_pow v hv1 ?_ D b hb
  intro c hc
  change c ∈ Ideal.span (φ '' (K : Set A)) at hc
  induction hc using Submodule.span_induction with
  | mem x hx => obtain ⟨a, ha, rfl⟩ := hx; exact hK a ha
  | zero => rw [map_zero]; exact zero_le
  | add x y _ _ hx hy => exact (v.map_add x y).trans (max_le hx hy)
  | smul a x _ hx =>
    rw [smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left zero_le (hv1 _)).trans hx

end

section

open AlgebraicGeometry CategoryTheory NNReal

variable {p : ℕ} [hp : Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.tilt_bounded_global {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (J : X.V.IdealSheafData) (D : ℕ) (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBallStable X J) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p)
    (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (hχ : χ.IsStrictWithColours X L γ)
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp)
    (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp) (j : χ.S →+* WittVector p O) (τb : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* O)
    (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ.C j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb)) (a : χ.S)
    (ha : ∀ (j' : χ.S →+* WittVector p O) (τb' : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* O),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j' → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds Vp χ.C j' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb') → (∀ x, Vp.v (τb' x) < 1 ↔ Vp.v (τb x) < 1) →
      (Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb' a) : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j' J ^ D) :
    ∃ g : χ.S, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.IsTiltBounded X J D χ g ∧ Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb g) = Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb a) := by
  classical
  obtain ⟨q, hq, T', hne, hT'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.exists_tilt_power_bound X J hJ χ L γ hχ
  haveI : IsDomain (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) := hχ.1
  set mk := Ideal.Quotient.mk (Ideal.span {((p : ℕ) : χ.S)}) with hmk
  set xa : χ.S := ∏ i, χ.C.coord i ^ χ.C.α i with hxa
  set P : Ideal (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.valuationLtOneIdeal Vp).comap τb with hP
  have hPp : P.IsPrime := Ideal.comap_isPrime τb (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.valuationLtOneIdeal Vp)
  set K : Ideal (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.tiltIdeal (p := p) T' with hK
  have hxalφ : ∀ φ : (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) →+* O, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom φ) = φ (mk xa) := by
    intro φ
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom, hxa, hmk, map_prod, map_pow]
  have hxa0 : mk xa ≠ 0 := by
    intro h0
    apply hc.1.1
    rw [hxalφ, h0, map_zero]
  have hw : ∀ w : Valuation (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) ℝ≥0, (∀ x, w x ≤ 1) →
      w.supp ∈ minimalPrimes (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) → (∀ x, w x < 1 ↔ x ∈ P) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.valuationNorm w (Ideal.span {mk (a ^ q)}) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.valuationNorm w (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureIdeal (K ^ D)) := by
    intro w hw1 hmin hctr
    obtain ⟨φ, hφ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.exists_ringHom_valuation_eq Vp hF1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.finiteType_tilt_of_strict X χ L γ hχ) w hw1
    have hsupp : w.supp ≤ ⊥ := hmin.2 ⟨Ideal.isPrime_bot, le_refl _⟩ bot_le
    have htp : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint Vp χ.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom φ) := by
      refine ⟨?_, ?_⟩
      · rw [hxalφ]
        intro h0
        apply hxa0
        have hm : mk xa ∈ w.supp := by
          show w (mk xa) = 0
          rw [← hφ, h0, map_zero]
        exact (Ideal.mem_bot).1 (hsupp hm)
      · rw [hxalφ, hφ, hctr, hP, Ideal.mem_comap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.mem_valuationLtOneIdeal_iff, ← hxalφ]
        exact hc.1.2
    obtain ⟨k, hk, hkc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBalls.exists_chartUntiltPoint_of_isTiltPoint Vp χ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom φ) htp
    have hb := ha k φ hk hkc (fun x => by rw [hφ, hctr x]; rfl)
    have hT := hT' O Vp hAC hF1 k φ hk hkc
    obtain ⟨t0, ht0, hsup⟩ := Finset.exists_mem_eq_sup T' hne (fun t => Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom φ t))
    have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.valuationNorm w (Ideal.span {mk (a ^ q)}) ≤ w (mk (a ^ q)) := by
      refine csSup_le ⟨_, 0, Submodule.zero_mem _, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hy
      show (w (c * mk (a ^ q)) : ℝ) ≤ w (mk (a ^ q))
      rw [map_mul]
      exact_mod_cast mul_le_of_le_one_left zero_le (hw1 c)
    have hmem : mk t0 ^ D ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureIdeal (K ^ D) :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.le_integralClosureIdeal _ (Ideal.pow_mem_pow (by rw [hK, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.tiltIdeal]; exact Ideal.subset_span ⟨t0, ht0, rfl⟩) D)
    have h2 : (w (mk t0 ^ D) : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.valuationNorm w (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureIdeal (K ^ D)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.le_valuationNorm hw1 hmem
    refine h1.trans (le_trans ?_ h2)
    have e1 : (w (mk (a ^ q)) : ℝ) = (Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom φ a) : ℝ) ^ q := by
      rw [← hφ]; simp only [map_pow, NNReal.coe_pow]; rfl
    have e2 : (w (mk t0 ^ D) : ℝ) = (Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom φ t0) : ℝ) ^ D := by
      rw [← hφ]; simp only [map_pow, NNReal.coe_pow]; rfl
    rw [e1, e2, ← hsup, hT, ← pow_mul, mul_comm q D, pow_mul]
    exact pow_le_pow_left₀ (by exact_mod_cast zero_le) hb q
  obtain ⟨sb, hsP, hsI⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltValuationCriterion.local_valuative_integral_closure_test p (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)}) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.finiteType_tilt_of_strict X χ L γ hχ)
    (Ideal.span {mk (a ^ q)}) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureIdeal (K ^ D)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.integrallyClosedIdeal_integralClosureIdeal _) P hPp hw (mk (a ^ q)) (Ideal.subset_span rfl)
  obtain ⟨s0, rfl⟩ := Ideal.Quotient.mk_surjective sb
  refine ⟨s0 * a, ?_, ?_⟩
  · intro O'' _ _ _ V'' h1'' h2'' j'' τb'' hj'' hc''
    have hT := hT' O'' V'' h1'' h2'' j'' τb'' hj'' hc''
    set M := T'.sup fun t => V''.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb'' t) with hM
    have hbd : V''.v (τb'' (mk s0 * mk (a ^ q))) ≤ M ^ D := by
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.valuation_map_le_of_mem_integralClosure_pow V''.v V''.le_one τb'' K M ?_ D _ hsI
      intro y hy
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.valuation_le_sup_of_mem_span V''.v V''.le_one T' (fun t => τb'' (mk t)) ?_
      have h3 := Ideal.mem_map_of_mem τb'' hy
      rwa [hK, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.tiltIdeal, Ideal.map_span, Set.image_image] at h3
    have hbd' : V''.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb'' s0) * V''.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb'' a) ^ q ≤ M ^ D := by
      simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom, map_mul, map_pow] using hbd
    have hq' : (V''.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb'' (s0 * a)) : ℝ) ^ q ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm V'' χ j'' J ^ D) ^ q := by
      have hx1 := V''.le_one (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb'' s0)
      calc (V''.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb'' (s0 * a)) : ℝ) ^ q
          = ((V''.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb'' s0) ^ q * V''.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb'' a) ^ q : ℝ≥0) : ℝ) := by
            rw [map_mul, map_mul, NNReal.coe_mul, mul_pow]; push_cast; ring
        _ ≤ ((V''.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb'' s0) * V''.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb'' a) ^ q : ℝ≥0) : ℝ) := by
            exact_mod_cast mul_le_mul_of_nonneg_right (pow_le_of_le_one zero_le hx1 hq.ne') zero_le
        _ ≤ ((M ^ D : ℝ≥0) : ℝ) := by exact_mod_cast hbd'
        _ = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm V'' χ j'' J ^ D) ^ q := by
            rw [NNReal.coe_pow, hT, ← pow_mul, ← pow_mul, mul_comm]
    exact (pow_le_pow_iff_left₀ (by exact_mod_cast zero_le) (pow_nonneg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.chartIdealUntiltNorm_nonneg V'' χ j'' J) D) hq.ne').1 hq'
  · have h1 : Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltPointChartHom τb s0) = 1 := by
      refine le_antisymm (Vp.le_one _) ?_
      by_contra hlt
      rw [not_le] at hlt
      exact hsP ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.mem_valuationLtOneIdeal_iff Vp _).2 hlt)
    rw [map_mul, map_mul, h1, one_mul]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltLowerBound.GlobalBound

import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.AdmissibilityConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.ChainSteps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.IntegralClosureSuprema
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.IntegralClosure
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.ValuationBounds
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IdealIntegralClosure
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IdealIntegralClosureSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntegralClosurePowIdealSheaf
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.FrobeniusPowers
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

section

variable {R : Type u} [CommRing R] (μ : R → ℝ≥0)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.normSup (A : Set R) : ℝ := sSup ((fun a : R => (μ a : ℝ)) '' A)

variable {μ} (hle : ∀ x, μ x ≤ 1)
include hle

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.bddAbove_norm_image (A : Set R) : BddAbove ((fun a : R => (μ a : ℝ)) '' A) :=
  ⟨1, by rintro _ ⟨a, -, rfl⟩; exact_mod_cast hle a⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.le_normSup {A : Set R} {b : R} (hb : b ∈ A) : (μ b : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.normSup μ A :=
  le_csSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.bddAbove_norm_image hle A) ⟨b, hb, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.normSup_le {A : Set R} (hA : A.Nonempty) {r : ℝ} (h : ∀ a ∈ A, (μ a : ℝ) ≤ r) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.normSup μ A ≤ r :=
  csSup_le (hA.image _) (by rintro _ ⟨b, hb, rfl⟩; exact h b hb)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.normSup_nonneg (A : Ideal R) : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.normSup μ (A : Set R) :=
  le_trans (by positivity) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.le_normSup hle A.zero_mem)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.normSup_mono {A B : Ideal R} (h : A ≤ B) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.normSup μ (A : Set R) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.normSup μ (B : Set R) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.normSup_le hle ⟨0, A.zero_mem⟩ fun a ha => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.le_normSup hle (h ha)

variable (hmul : ∀ x y, μ (x * y) = μ x * μ y) (h1 : μ 1 = 1)
include hmul

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.normSup_mul_le_normSup_mul (A B : Ideal R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.normSup μ (A : Set R) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.normSup μ (B : Set R) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.normSup μ ((A * B : Ideal R) : Set R) := by
  rcases (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.normSup_nonneg hle B).lt_or_eq with hB | hB
  · rw [← le_div_iff₀ hB]
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.normSup_le hle ⟨0, A.zero_mem⟩ fun a ha => ?_
    rw [le_div_iff₀ hB]
    rcases (show (0 : ℝ) ≤ μ a from by positivity).lt_or_eq with ha0 | ha0
    · rw [← le_div_iff₀' ha0]
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.normSup_le hle ⟨0, B.zero_mem⟩ fun b hb => ?_
      rw [le_div_iff₀' ha0]
      have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.le_normSup hle (Ideal.mul_mem_mul ha hb)
      rwa [hmul, NNReal.coe_mul] at this
    · rw [← ha0, zero_mul]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.normSup_nonneg hle _
  · rw [← hB, mul_zero]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.normSup_nonneg hle _

include h1 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.pow_normSup_le_normSup_pow (A : Ideal R) : ∀ n : ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.normSup μ (A : Set R) ^ n ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.normSup μ ((A ^ n : Ideal R) : Set R)
  | 0 => by
    rw [pow_zero, pow_zero, Ideal.one_eq_top]
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.le_normSup hle (Submodule.mem_top : (1 : R) ∈ (⊤ : Ideal R))
    rwa [h1, NNReal.coe_one] at this
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact (mul_le_mul_of_nonneg_right (pow_normSup_le_normSup_pow A n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.normSup_nonneg hle A)).trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.normSup_mul_le_normSup_mul hle hmul _ _)

variable (hadd : ∀ x y, μ (x + y) ≤ max (μ x) (μ y)) (hneg : ∀ x, μ (-x) = μ x) (h0 : μ 0 = 0)
include hadd hneg h0 h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.normSup_integralClosureIdeal_pow (A : Ideal R) (a : ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.normSup μ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureIdeal (A ^ a) : Ideal R) : Set R) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.normSup μ (A : Set R) ^ a := by
  apply le_antisymm
  · have hm := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.normSup_nonneg hle A
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.normSup_le hle ⟨0, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureIdeal (A ^ a)).zero_mem⟩ fun y hy => ?_
    obtain ⟨n, c, hc, he⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.mem_integralClosureIdeal_iff _ y).mp hy
    have hA : ∀ z ∈ A, μ z ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.normSup μ (A : Set R)).toNNReal := fun z hz =>
      (Real.le_toNNReal_iff_coe_le hm).mpr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.le_normSup hle hz)
    have hAa : ∀ z ∈ A ^ a, μ z ≤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.normSup μ (A : Set R)).toNNReal ^ a := fun z hz =>
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.le_pow_of_mem_pow μ hmul hadd h0 hle A _ hA a z hz
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealTransfer.le_of_integral_equation μ hmul hadd hneg h0 hle (A ^ a) _ hAa y n c hc (by rw [he, h0])
    rw [← Real.toNNReal_pow hm] at this
    exact (Real.le_toNNReal_iff_coe_le (pow_nonneg hm a)).mp this
  · exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.pow_normSup_le_normSup_pow hle hmul h1 A a).trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.normSup_mono hle (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.le_integralClosureIdeal _))

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.map_integralClosureIdeal_ringEquiv {A B : Type u} [CommRing A] [CommRing B] (e : A ≃+* B) (J : Ideal A) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureIdeal J).map (e : A →+* B) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosureIdeal (J.map (e : A →+* B)) := by
  ext y
  rw [Ideal.mem_map_iff_of_surjective (e : A →+* B) e.surjective, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.mem_integralClosureIdeal_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.mem_integralClosureIdeal_iff J x).mp hx).map _
  · intro hy
    refine ⟨e.symm y, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.mem_integralClosureIdeal_iff J _).mpr ?_, by simp⟩
    have := hy.map (e.symm : B →+* A)
    rwa [Ideal.map_map, show ((e.symm : B →+* A).comp (e : A →+* B)) = RingHom.id A from by ext; simp,
      Ideal.map_id] at this

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.specGlobalSectionsEquiv (R : Type u) [CommRing R] : Γ(Spec (CommRingCat.of R), (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen R).1) ≃+* R :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.globalIdealOfSpec_eq_map {R : Type u} [CommRing R] (K : (Spec (CommRingCat.of R)).IdealSheafData) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec K = ((K.ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen R)).map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.specGlobalSectionsEquiv R : _ →+* R) : Set R) := by
  ext y
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec
  constructor
  · intro hy
    obtain ⟨x, hx, hxy⟩ := hy
    have e : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.specGlobalSectionsEquiv R) : _ →+* R) x = y := hxy
    have h2 := Ideal.mem_map_of_mem ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.specGlobalSectionsEquiv R) : _ →+* R) hx
    rw [e] at h2
    exact h2
  · intro hy
    have hy' : y ∈ Ideal.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.specGlobalSectionsEquiv R).symm (K.ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen R)) := by
      rw [← Ideal.map_comap_of_equiv]; exact hy
    refine ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.specGlobalSectionsEquiv R).symm y, hy', ?_⟩
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.specGlobalSectionsEquiv R).apply_symm_apply y

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.integralClosurePowOnChartExists : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.IntegralClosurePowOnChartExists.{u} p := by
  intro s X χ KC _ hsupp a _
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosurePow (KC ^ a) 1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.isIntegrallyClosed_integralClosurePow_one _, fun y hy => hsupp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.support_pow_subset KC a
    (Scheme.IdealSheafData.support_antitone (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdealExistence.le_integralClosurePow_one (KC ^ a)) hy)),
    fun O _ _ _ Vp _ _ j hj => ?_⟩
  obtain ⟨-, hmul, hadd, -, h0', hle, hwd, -, -, hunit, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp (j (χ.C.equation p)) hj.2
  let μ : (χ.S ⧸ Ideal.span {χ.C.equation p}) → ℝ≥0 := fun r =>
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j (Ideal.Quotient.mk_surjective r).choose)
  have hμ : ∀ t : χ.S, μ (Ideal.Quotient.mk _ t) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j t) := by
    intro t
    apply hwd
    have h1 : (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) t)).choose - t ∈
        Ideal.span {χ.C.equation p} :=
      Ideal.Quotient.eq.mp (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) t)).choose_spec
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h1
    rw [← map_sub, ← hc, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hle' : ∀ x, μ x ≤ 1 := fun x => hle _
  have hmul' : ∀ x y, μ (x * y) = μ x * μ y := by
    intro x y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, hμ, hμ, hμ, map_mul, hmul]
  have h1' : μ 1 = 1 := by rw [← map_one (Ideal.Quotient.mk _), hμ, map_one]; exact hunit 1 isUnit_one
  have hadd' : ∀ x y, μ (x + y) ≤ max (μ x) (μ y) := by
    intro x y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_add, hμ, hμ, hμ, map_add]
    exact hadd _ _
  have hneg' : ∀ x, μ (-x) = μ x := by
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_neg, hμ, hμ, map_neg, neg_eq_neg_one_mul, hmul, hunit _ isUnit_one.neg, one_mul]
  have h0 : μ 0 = 0 := by
    rw [← map_zero (Ideal.Quotient.mk (Ideal.span {χ.C.equation p})), hμ, map_zero]
    exact (h0' 0).mpr (Ideal.zero_mem _)
  have hU : ∀ K : (Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).IdealSheafData,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ.asChartOfDomain j K = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.normSup μ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec K) := by
    intro K
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.normSup
    have hc : K.comap χ.asChartOfDomain.c = K := Scheme.IdealSheafData.comap_id K
    congr 1
    ext r
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨Ideal.Quotient.mk _ t, ?_, congrArg (fun x : ℝ≥0 => (x : ℝ)) (hμ t)⟩
      rw [← hc]; exact ht
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
      refine ⟨t, ?_, congrArg (fun x : ℝ≥0 => (x : ℝ)) (hμ t)⟩
      rw [hc]; exact hx
  rw [hU, hU, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.globalIdealOfSpec_eq_map, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.globalIdealOfSpec_eq_map, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.integralClosurePow_ideal, pow_one, Scheme.IdealSheafData.ideal_pow,
    Pi.pow_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.map_integralClosureIdeal_ringEquiv, Ideal.map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.normSup_integralClosureIdeal_pow hle' hmul' h1' hadd' hneg' h0]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdmissibleConstantsConstruction.FrobeniusPowers

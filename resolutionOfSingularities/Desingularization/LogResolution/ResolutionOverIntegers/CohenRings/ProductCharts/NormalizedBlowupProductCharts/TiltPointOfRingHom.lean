import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoveSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.FractionNormOnTilt
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves (le_localizationAt coe_ne_zero_of_not_mem mem_localizationAt)
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {kb K : Type u} [Field kb] [Field K] [Algebra kb K]

theorem exists_tiltPoint_of_ringHom (V : PerfectCompleteValuation p O) (A : Subalgebra kb K) (φ : A →+* O) :
    ∃ ζ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V kb K, ζ'.R = localizationAt A (RingHom.ker φ) ∧
      ∀ (f : A) (h : (f : K) ∈ ζ'.R), ζ'.η ⟨f, h⟩ = algebraMap O (FractionRing O) (φ f) := by
  classical
  have := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation V
  let P := RingHom.ker φ
  have hP : P.IsPrime := RingHom.ker_isPrime φ
  let R' := localizationAt A P
  let _ : Algebra A R' := (Subalgebra.inclusion (le_localizationAt A P)).toRingHom.toAlgebra
  have : IsLocalization P.primeCompl R' := by
    refine ⟨⟨fun y => ?_, fun z => ?_, fun {x y} h => ⟨1, ?_⟩⟩⟩
    · have hy : (y : A) ∉ P := y.2
      have hinv : ((y : A) : K)⁻¹ ∈ R' := Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩)
      exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (by
        show ((y : A) : K) * ((y : A) : K)⁻¹ = 1; exact mul_inv_cancel₀ (coe_ne_zero_of_not_mem hy)))
    · obtain ⟨a, b, hb, e⟩ := (mem_localizationAt hP).1 z.2
      refine ⟨(a, ⟨b, hb⟩), Subtype.ext ?_⟩
      show (z : K) * b = a
      rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)]
    · rw [show x = y from Subtype.ext (congrArg Subtype.val h :)]
  let g : A →+* FractionRing O := (algebraMap O (FractionRing O)).comp φ
  have hg0 : ∀ b : A, b ∉ P → g b ≠ 0 := fun b hb h => hb (by
    rw [RingHom.mem_ker]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ExistsChartFormOfTiltPoint.inj (by rw [map_zero]; exact h))
  have hg : ∀ y : P.primeCompl, IsUnit (g y) := fun y => isUnit_iff_ne_zero.mpr (hg0 y y.2)
  let η' : R' →+* FractionRing O := IsLocalization.lift hg
  have hη'A : ∀ x : A, η' (algebraMap A R' x) = g x := IsLocalization.lift_eq hg
  have hfrac : ∀ z : R', ∃ a b : A, b ∉ P ∧ (z : K) * b = a := fun z => by
    obtain ⟨a, b, hb, e⟩ := (mem_localizationAt hP).1 z.2
    exact ⟨a, b, hb, by rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)]⟩
  have hη'z : ∀ (z : R') (a b : A), (z : K) * b = a → η' z * g b = g a := by
    intro z a b e
    rw [← hη'A, ← hη'A, ← map_mul]; congr 1; exact Subtype.ext e
  have ker : ∀ z : R', η' z = 0 ↔ ¬ IsUnitIn R' (z : K) := by
    intro z
    obtain ⟨a, b, hb, e⟩ := hfrac z
    have hz := hη'z z a b e
    constructor
    · intro h0 hU
      have hga : g a = 0 := by rw [← hz, h0, zero_mul]
      obtain ⟨-, hne, hinv⟩ := hU
      obtain ⟨c, d, hd, e2⟩ := hfrac ⟨_, hinv⟩
      have e2' : (z : K)⁻¹ * d = c := e2
      have hK : ((a * c : A) : K) = ((b * d : A) : K) := by
        have hzz := mul_inv_cancel₀ hne
        push_cast; rw [← e, ← e2']; linear_combination ((b : K) * d) * hzz
      have hac : a * c = b * d := Subtype.ext hK
      have : g (b * d) = 0 := by rw [← hac, map_mul, hga, zero_mul]
      rw [map_mul] at this
      exact (mul_ne_zero (hg0 b hb) (hg0 d hd)) this
    · intro hn
      by_contra h0
      apply hn
      have hga : g a ≠ 0 := fun h => h0 (by
        have : η' z * g b = 0 := by rw [hz, h]
        exact (mul_eq_zero.mp this).resolve_right (hg0 b hb))
      have haP : a ∉ P := fun h => hga (by
        rw [RingHom.mem_ker] at h; show algebraMap O (FractionRing O) (φ a) = 0; rw [h, map_zero])
      have hz' : (z : K) = a / b := by rw [← e, mul_div_cancel_right₀ _ (coe_ne_zero_of_not_mem hb)]
      refine ⟨z.2, ?_, ?_⟩
      · rw [hz']; exact div_ne_zero (coe_ne_zero_of_not_mem haP) (coe_ne_zero_of_not_mem hb)
      · rw [hz', inv_div]; exact (mem_localizationAt hP).2 ⟨b, a, haP, rfl⟩
  exact ⟨⟨R', η', ker⟩, rfl, fun f _ => hη'A f⟩

def ltOneIdeal (V : PerfectCompleteValuation p O) : Ideal O where
  carrier := {y | V.v y < 1}
  add_mem' := fun {a b} ha hb => lt_of_le_of_lt (V.v.map_add a b) (max_lt ha hb)
  zero_mem' := by show V.v 0 < 1; rw [map_zero]; exact zero_lt_one
  smul_mem' := fun c x hx => by
    show V.v (c * x) < 1
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (V.le_one c)) hx

theorem mem_ltOneIdeal (V : PerfectCompleteValuation p O) (y : O) : y ∈ ltOneIdeal V ↔ V.v y < 1 := Iff.rfl

theorem ltOneIdeal_isPrime (V : PerfectCompleteValuation p O) : (ltOneIdeal V).IsPrime where
  ne_top' := fun h => by
    have : (1 : O) ∈ ltOneIdeal V := h ▸ Submodule.mem_top
    rw [mem_ltOneIdeal, map_one] at this; exact lt_irrefl _ this
  mem_or_mem' := fun {x y} h => by
    rw [mem_ltOneIdeal, map_mul] at h
    rcases lt_or_eq_of_le (V.le_one x) with hx | hx
    · exact Or.inl hx
    · right; rw [mem_ltOneIdeal]; rwa [hx, one_mul] at h

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductChartLift

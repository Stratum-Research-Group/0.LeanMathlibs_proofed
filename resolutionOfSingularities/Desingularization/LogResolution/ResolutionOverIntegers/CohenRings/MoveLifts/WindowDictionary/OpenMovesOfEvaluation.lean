import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoveSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.OpenMovesAtResidueField
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GaussNormAndLiesOver
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GaussNormWordExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.PowerMatchedWindowDictionary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltFrame
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.ToricResolutionHypotheses
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ValuativePointCenter
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RestrictionToStratumClosure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedPresentationCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedCoordsRingHomExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.BotSubalgebraHom
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

namespace ResidueFieldGaussNorm

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves (le_localizationAt coe_ne_zero_of_not_mem mem_localizationAt isDomain v_le_of_v_coeff_le_real exists_isPowerSeriesEval exists_lt_v_of_isPowerSeriesEval)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {kb K : Type u} [Field kb] [Field K] [Algebra kb K]

theorem exists_openMove_of_eval (V : PerfectCompleteValuation p O) (A : Subalgebra kb K) (q : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation kb K) (ζ : TiltPoint V kb K)
    (hA : A ≤ ζ.R) (hO : ∀ x : A, ∃ c : O, ζ.η ⟨x, hA x.2⟩ = algebraMap O (FractionRing O) c)
    (hco : ∀ f ∈ A, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (A : Set K) (q.τ f))
    (a : Fin q.N → O) (ψ : MvPowerSeries (Fin q.N) O →+* O) (ha : ∀ i, V.v (a i) < 1)
    (hψ : IsPowerSeriesEval V a ψ) :
    ∃ ζ' : TiltPoint V kb K, IsOpenMove V A q ζ ζ' ∧ (∃ P : Ideal A, P.IsPrime ∧ ζ'.R = localizationAt A P) ∧
      ∀ (f : A) (h : (f : K) ∈ ζ'.R), ζ'.η ⟨f, h⟩ = algebraMap O (FractionRing O) (ψ (expansionSeries V A q ζ hA hO hco f)) := by
  classical
  have := isDomain V
  let φ : A →+* O := ψ.comp ((MvPowerSeries.map (integralResidueMap V A ζ hA hO)).comp (expansionIn A q hco))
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
    rw [RingHom.mem_ker]; exact ExistsChartFormOfTiltPoint.inj (by rw [map_zero]; exact h))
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
  let ζ' : TiltPoint V kb K := ⟨R', η', ker⟩
  have hval : ∀ f : A, ζ'.η ⟨f, le_localizationAt A P f.2⟩ = algebraMap O (FractionRing O) (φ f) :=
    fun f => hη'A f
  refine ⟨ζ', ⟨hA, le_localizationAt A P, hco, a, ψ, ha, hψ, fun f hf => ⟨expansionSeries V A q ζ hA hO hco ⟨f, hf⟩,
    fun d hd => (coeff_expansionSeries V A q ζ hA hO hco ⟨f, hf⟩ d hd).symm, fun hf' => hval ⟨f, hf⟩⟩⟩, ⟨P, hP, rfl⟩,
    fun f h => hval f⟩

theorem locAt_birational_eq (A : Subalgebra kb K) (P : Ideal A) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.localizationAt A P = localizationAt A P := rfl

theorem locAt_mem_spec {A R : Subalgebra kb K} (hR : R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec A) {P : Ideal R} (hP : P.IsPrime) :
    localizationAt R P ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec A := by
  obtain ⟨Q, hQ, rfl⟩ := hR
  let P' : Ideal A := P.comap (Subalgebra.inclusion (le_localizationAt A Q)).toRingHom
  have hP' : P'.IsPrime := Ideal.comap_isPrime _ P
  refine ⟨P', hP', ?_⟩
  show localizationAt (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.localizationAt A Q) P = localizationAt A P'
  have hunit : ∀ b : A, b ∉ Q → ∀ hb : (b : K) ∈ localizationAt A Q, (⟨b, hb⟩ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.localizationAt A Q) ∉ P := by
    intro b hb hb' hbP
    have hinv : ((b : K))⁻¹ ∈ localizationAt A Q := (mem_localizationAt hQ).2 ⟨1, b, hb, by simp⟩
    have h1 : (⟨b, hb'⟩ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.localizationAt A Q) * ⟨(b : K)⁻¹, hinv⟩ = 1 :=
      Subtype.ext (by show (b : K) * (b : K)⁻¹ = 1; exact mul_inv_cancel₀ (coe_ne_zero_of_not_mem hb))
    exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (h1 ▸ P.mul_mem_right _ hbP))
  ext x
  rw [mem_localizationAt hP, mem_localizationAt hP']
  constructor
  · rintro ⟨a, b, hb, rfl⟩
    obtain ⟨a1, a2, ha2, ea⟩ := (mem_localizationAt hQ).1 a.2
    obtain ⟨b1, b2, hb2, eb⟩ := (mem_localizationAt hQ).1 b.2
    have hb1 : (b1 : K) ≠ 0 := by
      intro h0; apply hb
      have : (b : K) = 0 := by rw [eb, h0, zero_div]
      rw [show b = 0 from Subtype.ext this]; exact P.zero_mem
    refine ⟨a1 * b2, a2 * b1, ?_, ?_⟩
    · intro hm
      change (⟨((a2 * b1 : A) : K), _⟩ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.localizationAt A Q) ∈ P at hm
      have e : (⟨((a2 * b1 : A) : K), le_localizationAt A Q (a2 * b1).2⟩ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.localizationAt A Q) =
          ⟨a2, le_localizationAt A Q a2.2⟩ * ⟨b2, le_localizationAt A Q b2.2⟩ * b := by
        apply Subtype.ext
        show ((a2 : K) * b1) = (a2 : K) * b2 * b
        rw [eb, mul_assoc, mul_div_cancel₀ _ (coe_ne_zero_of_not_mem hb2)]
      rw [e] at hm
      rcases hP.mem_or_mem hm with h | h
      · rcases hP.mem_or_mem h with h' | h'
        · exact hunit a2 ha2 _ h'
        · exact hunit b2 hb2 _ h'
      · exact hb h
    · rw [ea, eb]; push_cast
      field_simp [coe_ne_zero_of_not_mem ha2, coe_ne_zero_of_not_mem hb2, hb1]
  · rintro ⟨a, b, hb, rfl⟩
    exact ⟨⟨a, le_localizationAt A Q a.2⟩, ⟨b, le_localizationAt A Q b.2⟩, hb, rfl⟩

end ResidueFieldGaussNorm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

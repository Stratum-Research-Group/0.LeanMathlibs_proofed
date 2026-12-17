import Desingularization.LogResolution.PurelyInseparableApproximation.PolynomialPBasisAction
import Desingularization.LogResolution.FFiniteResolution.GroundChange.AmbientBlock
import Desingularization.LogResolution.FFiniteResolution.GroundChange.PBasisRingEquiv
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange
open Desingularization.LogResolution.ThickLocalUniformization

section
variable {p : ℕ} {K : Type u} [Field K] {v : Valuation K ℝ≥0}

def groundDataToGroundField (G : AnchorMovingBasis.Ground p K v) : Desingularization.LogResolution.AlgClosedValuedFields.GroundField p K v := ⟨G.kap, G.e, G.s, G.pb, G.fg, G.triv⟩

def groundFieldToGroundData (G : Desingularization.LogResolution.AlgClosedValuedFields.GroundField p K v) : AnchorMovingBasis.Ground p K v := ⟨G.kap, G.e, G.s, G.pb, G.fg, G.triv⟩

@[simp] theorem groundDataToGroundField_subfield (G : AnchorMovingBasis.Ground p K v) : (groundDataToGroundField G).kap = G.kap := rfl
@[simp] theorem groundFieldToGroundData_subfield (G : Desingularization.LogResolution.AlgClosedValuedFields.GroundField p K v) : (groundFieldToGroundData G).kap = G.kap := rfl

theorem isNormalized_groundDataToGroundField [Fact p.Prime] (G : AnchorMovingBasis.Ground p K v) (h : AnchorMovingBasis.IsNormalized G) :
    Desingularization.LogResolution.DeckTransformations.IsNormalizedGroundField p (groundDataToGroundField G) := h

end

theorem valuation_algebraMap_zmod_eq_one (p : ℕ) [Fact p.Prime] {K : Type u} [Field K] [Algebra (ULift.{u} (ZMod p)) K]
    (v : Valuation K ℝ≥0) (c : ULift.{u} (ZMod p)) (hc : c ≠ 0) : v (algebraMap (ULift.{u} (ZMod p)) K c) = 1 := by
  have hd : c.down ≠ 0 := fun h => hc (ULift.ext h)
  have h1 : c ^ (p - 1) = 1 := ULift.ext (by simpa using ZMod.pow_card_sub_one_eq_one hd)
  have h2 : (v (algebraMap (ULift.{u} (ZMod p)) K c)) ^ (p - 1) = 1 := by
    rw [← map_pow, ← map_pow, h1, map_one, map_one]
  have hp : p - 1 ≠ 0 := by
    have := (Fact.out : p.Prime).two_le
    omega
  exact (pow_eq_one_iff_of_nonneg (by positivity) hp).mp h2

variable (p : ℕ) [Fact p.Prime]

theorem polyActOfLargeTranscendence_of_existsPolynomialPBasisAction (hB : Desingularization.LogResolution.DeckTransformations.ExistsPolynomialPBasisAction.{u} (ULift.{u} (ZMod p)) p) :
    AnchorMovingBasis.PolyActOfLargeTranscendence.{u} (ULift.{u} (ZMod p)) p := by
  intro K _ _ v G hv ht hN hc
  exact hB K v (groundDataToGroundField G) (valuation_algebraMap_zmod_eq_one p v) hv ht (isNormalized_groundDataToGroundField G hN) hc

theorem polynomialFamilyExists_of_existsPolynomialPBasisAction (hB : Desingularization.LogResolution.DeckTransformations.ExistsPolynomialPBasisAction.{u} (ULift.{u} (ZMod p)) p) : PolynomialFamilyExists.{u} p :=
  polynomialFamilyExists_of_polyActOfLargeTranscendence p (polyActOfLargeTranscendence_of_existsPolynomialPBasisAction p hB) (exists_normalizedGround_of_fFinite p)

section
open Desingularization.LogResolution.DeckTransformations

theorem polynomialFamilyExists_of_primeFieldHypotheses (h0 : ExistsInitialState (ULift.{u} (ZMod p)) p) (hT : HasNormalFormEverywhere (ULift.{u} (ZMod p)) p)
    (hS : NormalFormExists (ULift.{u} (ZMod p)) p) (hA : OrthonormalFrameExtension (ULift.{u} (ZMod p)) p) (hD : ∀ κ, FrameEnlargesToDatum (ULift.{u} (ZMod p)) p κ)
    (hF : FinitePairsOfWound (ULift.{u} (ZMod p)) p) (hI : ExistsInvariantDescentLevel (ULift.{u} (ZMod p)) p) (hFl : ExistsFlatDescentLevel (ULift.{u} (ZMod p)) p)
    (hG : PolyActOfCountable (ULift.{u} (ZMod p)) p) (hDk : DeckTransformPropertiesAtAllLevels (ULift.{u} (ZMod p)) p) (hAl : PolynomialFamilyOfDeckTransformationProperties (ULift.{u} (ZMod p)) p)
    (hAx : PolyActOrNextState (ULift.{u} (ZMod p)) p) (hE : NotWoundAtEnd (ULift.{u} (ZMod p)) p) : PolynomialFamilyExists.{u} p :=
  polynomialFamilyExists_of_existsPolynomialPBasisAction p (existsPolynomialPBasisAction_of_normalForm_descent h0 hT hS hA hD hF hI hFl hG hDk hAl hAx hE)

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange

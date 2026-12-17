import Desingularization.LogResolution.FFiniteResolution.GroundChange.FrameDatum
open scoped NNReal IntermediateField
universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange
open Desingularization.LogResolution.ThickLocalUniformization

variable (p : ℕ) [Fact p.Prime]

def ExistsNormalizedGroundOfFFinite : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), IsCompleteValuation w →
    ∀ (κ : Subfield Ω) (L : IntermediateField κ Ω), IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L) → IsThick p (Desingularization.restrict w L) →
      IsNormalized p w κ L → Desingularization.LogResolution.LocalMonomialization.HasPosCorank w L →
      ∃ G : AnchorMovingBasis.Ground p L (Desingularization.restrict w L), AnchorMovingBasis.IsNormalized G ∧
        ((Desingularization.rationalRank (Desingularization.restrict w L) + Desingularization.residueTrdeg G.kap (Desingularization.restrict w L) : ℕ) : Cardinal.{u}) < Algebra.trdeg G.kap L

theorem polynomialFamilyExists_of_polyActOfLargeTranscendence (hB : AnchorMovingBasis.PolyActOfLargeTranscendence (ULift.{u} (ZMod p)) p) (hBr : ExistsNormalizedGroundOfFFinite.{u} p) : PolynomialFamilyExists.{u} p := by
  intro Ω _ _ _ w hc κ L hκ hL ht hN hpos
  letI : Algebra (ULift.{u} (ZMod p)) L :=
    ((ZMod.castHom (dvd_refl p) L).comp (ULift.ringEquiv.{0, u} (R := ZMod p)).toRingHom).toAlgebra
  obtain ⟨G, hG⟩ := hBr Ω w hc κ L hκ hL ht hN hpos
  exact hB L (Desingularization.restrict w L) G hL.2.2 ht hG.1 hG.2

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange

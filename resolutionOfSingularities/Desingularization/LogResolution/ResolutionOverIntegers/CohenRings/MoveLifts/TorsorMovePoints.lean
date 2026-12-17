import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.LocalTranslations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.BasicOpenPointOver
import Mathlib.RingTheory.MvPolynomial.Ideal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

namespace MoveBallIsometry

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal MvPolynomial

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S] {r' nB : ℕ}

theorem torsorCoordRing_ringHom_ext {T : Type*} [CommRing T] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) {f g : TorsorCoordRing p C r' →+* T}
    (hS : ∀ s, f (ofChartRing (p := p) (r' := r') C s) = g (ofChartRing (p := p) (r' := r') C s))
    (hX : ∀ i, f (algebraMap _ _ (X i : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C))) =
      g (algebraMap _ _ (X i : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C)))) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers ((∏ i ∈ C.xs, X (Sum.inl i)) * ∏ e : Fin r', X (Sum.inr e) :
    MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C)))
  apply MvPolynomial.ringHom_ext
  · intro x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hS s
  · intro i
    exact hX i

theorem exists_isMovePoint (V : PerfectCompleteValuation p O) {C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S} (τL : LocalTranslation p C r' nB) {ϖ₀ : O}
    (ρ : TorsorCoordRing p C r' →+* O ⧸ Ideal.span {ϖ₀}) (β : Fin nB → O) (hβ : ∀ b, V.v (β b) < 1) :
    ∃ ρB, IsMovePoint τL ρ β ρB := by
  have hu := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.isUnit_eval₂Hom_of_constantCoeff_eq_one V ϖ₀ ρ β hβ τL.h τL.h0
  refine ⟨IsLocalization.Away.lift τL.h hu, fun e => ?_, fun b => ?_⟩
  · rw [IsLocalization.Away.lift_eq]
    simp
  · rw [IsLocalization.Away.lift_eq]
    simp

end MoveBallIsometry

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallIsometry
export Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls (valuationMaximalIdeal isUnit_of_v_eq_one isUnit_eval₂Hom_of_constantCoeff_eq_one)
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallIsometry

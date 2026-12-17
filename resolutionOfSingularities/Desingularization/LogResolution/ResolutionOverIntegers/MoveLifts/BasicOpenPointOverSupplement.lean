import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ChartDistLeIffEqualReductions
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.BasicOpenPointOver
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Mathlib.RingTheory.MvPolynomial.Ideal
namespace Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.BasicOpenPointOverSupplement
section

section

open NNReal MvPolynomial

universe u w

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S] {r' nB : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.torsorLaurentRing_hom_ext {T : Type*} [CommRing T] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) {f g : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p C r' →+* T}
    (hS : ∀ s, f (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ofChartRing (p := p) (r' := r') C s) = g (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ofChartRing (p := p) (r' := r') C s))
    (hX : ∀ i, f (algebraMap _ _ (X i : MvPolynomial (Fin n ⊕ Fin r') (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C))) =
      g (algebraMap _ _ (X i : MvPolynomial (Fin n ⊕ Fin r') (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C)))) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers ((∏ i ∈ C.xs, X (Sum.inl i)) * ∏ e : Fin r', X (Sum.inr e) :
    MvPolynomial (Fin n ⊕ Fin r') (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.SpecialFiberRing p C)))
  apply MvPolynomial.ringHom_ext
  · intro x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact hS s
  · intro i
    exact hX i

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.exists_isBasicOpenPointOver (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} (τL : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.LocalTorsorMap p C r' nB) {ϖ₀ : O}
    (ρ : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLaurentRing p C r' →+* O ⧸ Ideal.span {ϖ₀}) (β : Fin nB → O) (hβ : ∀ b, V.v (β b) < 1) :
    ∃ ρB, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsBasicOpenPointOver τL ρ β ρB := by
  have hu := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.MoveLiftsAlongBalls.isUnit_eval₂Hom_of_constantCoeff_eq_one V ϖ₀ ρ β hβ τL.h τL.h0
  refine ⟨IsLocalization.Away.lift τL.h hu, fun e => ?_, fun b => ?_⟩
  · rw [IsLocalization.Away.lift_eq]
    simp
  · rw [IsLocalization.Away.lift_eq]
    simp

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.BasicOpenPointOverSupplement

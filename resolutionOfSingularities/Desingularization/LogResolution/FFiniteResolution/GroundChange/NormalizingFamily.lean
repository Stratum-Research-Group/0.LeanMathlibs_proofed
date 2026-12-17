import Desingularization.LogResolution.FFiniteResolution.GroundChange.FrameEnlargementSphericallyComplete
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

variable (p : ℕ)

def ExistsNormalizingFamily : Prop :=
  ∀ (E Pf : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] [CompleteSpace E] [NormedField Pf]
    [IsUltrametricDist Pf] [CompleteSpace Pf] (κ : Type u) [Field κ] (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf)
    (x : Fin F.m → Pf), (∀ y, ‖ι y‖ = ‖y‖) → IsFrameValues p F ι x → IsPIndependentOverClosure p F ι x → (∀ i, evalFrame ι x (F.relationsAtZero i) = 0) →
    (∀ y ∈ closureAdjoinRange ι x, ∃ c : MvPowerSeries (Fin F.m) E, Desingularization.NonarchimedeanAnalysis.IsRestricted c ∧ (∀ I, ‖coeff I c‖ ≤ ‖y‖) ∧ evalFrame ι x c = y) →
    ∃ (n : ℕ) (Q : Fin n → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ),
      ∀ (F' : FrobeniusFiniteFrame p E κ) (x' : Fin F'.m → Pf) (e : Fin F.m ↪ Fin F'.m) (e1 : Fin F.M1 ↪ Fin F'.M1)
        (ψ : Fin F'.m ⊕ Fin F'.M1 → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ),
        FrameEnlargement F ι x F' x' e e1 ψ → (∀ i, ∃ j, ψ j = Q i) →
          ∀ G : MvPowerSeries (Fin F'.m) E, Desingularization.NonarchimedeanAnalysis.IsRestricted G → evalFrame ι x' G = 0 → F'.MemIdealRelationsAtZeroWithUnit G

variable {p}

lemma evalFrame_eq_zero_of_memIdealRelationsAtZeroWithUnit {E Pf κ : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [IsUltrametricDist Pf]
    [CompleteSpace Pf] [Field κ] (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (x : Fin F.m → Pf) (hι : ∀ y, ‖ι y‖ ≤ ‖y‖)
    (hfv : IsFrameValues p F ι x) (h0 : ∀ i, evalFrame ι x (F.relationsAtZero i) = 0) {G : MvPowerSeries (Fin F.m) E}
    (hG : F.MemIdealRelationsAtZeroWithUnit G) : evalFrame ι x G = 0 := by
  obtain ⟨q, q0, hq, hq0, rfl⟩ := hG
  have hx1 := hfv.2.1
  have hX : Desingularization.NonarchimedeanAnalysis.IsRestricted (X ⟨0, F.m_pos⟩ - 1 : MvPowerSeries (Fin F.m) E) := isRestricted_sub (isRestricted_X _) isRestricted_one
  rw [evalFrame_add hι hx1 (isRestricted_sum _ _ fun i _ => isRestricted_mul (hq i) (isRestricted_relationsAtZero F i)) (isRestricted_mul hq0 hX),
    evalFrame_sum hι hx1 _ _ fun i _ => isRestricted_mul (hq i) (isRestricted_relationsAtZero F i), evalFrame_mul hι hx1 hq0 hX,
    evalFrame_sub hι hx1 (isRestricted_X _) isRestricted_one, evalFrame_X, evalFrame_one, hfv.1, sub_self, mul_zero, add_zero]
  exact Finset.sum_eq_zero fun i _ => by rw [evalFrame_mul hι hx1 (hq i) (isRestricted_relationsAtZero F i), h0 i, mul_zero]

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix

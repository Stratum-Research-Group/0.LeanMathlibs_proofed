import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.TorsorMapInverseGraded
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.HomogeneousExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TorsorGrading

universe u w

namespace LocalTranslationGrading

open MvPolynomial

theorem mul_mem_homogeneousSubgroup {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S] {j : ℕ} {W : Type} [AddCommGroup W]
    (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) (𝒜 : (Fin j → ℤ) → AddSubgroup S) [SetLike.GradedMonoid 𝒜] (wS : (Fin j → ℤ) →+ W)
    (wL : Fin n ⊕ Fin r' → W) {w₁ w₂ : W} {x y : TorsorCoordRing p C r'} (hx : x ∈ homogeneousSubgroup p C r' 𝒜 wS wL w₁)
    (hy : y ∈ homogeneousSubgroup p C r' 𝒜 wS wL w₂) : x * y ∈ homogeneousSubgroup p C r' 𝒜 wS wL (w₁ + w₂) := by
  unfold homogeneousSubgroup at *
  induction hy using AddSubgroup.closure_induction with
  | mem y hy' =>
    induction hx using AddSubgroup.closure_induction with
    | mem x hx' =>
      apply AddSubgroup.subset_closure
      obtain ⟨l, s, ap, am, hs, ham, hw, he⟩ := hx'
      obtain ⟨l', s', ap', am', hs', ham', hw', he'⟩ := hy'
      refine ⟨l + l', s * s', ap + ap', am + am', SetLike.GradedMul.mul_mem hs hs',
        fun i hi => by simp [ham i hi, ham' i hi], ?_, ?_⟩
      · rw [← hw, ← hw', map_add]
        have : ∀ v, (((ap + ap') v : ℕ) - ((am + am') v : ℕ) : ℤ) • wL v =
            ((ap v : ℤ) - (am v : ℤ)) • wL v + ((ap' v : ℤ) - (am' v : ℤ)) • wL v := by
          intro v; rw [← add_smul]; congr 1; simp only [Pi.add_apply, Nat.cast_add]; ring
        simp only [this, Finset.sum_add_distrib]; abel
      · have hS : ofChartRing (p := p) (r' := r') C (s * s') = ofChartRing (p := p) (r' := r') C s * ofChartRing (p := p) (r' := r') C s' := by
          simp only [ofChartRing, map_mul]
        simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, hS]
        linear_combination (y * ∏ v, (algebraMap _ (TorsorCoordRing p C r') (X v : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C))) ^ am' v) * he +
          (ofChartRing (p := p) (r' := r') C s * ∏ v, (algebraMap _ (TorsorCoordRing p C r') (X v : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C))) ^ ap v) * he'
    | zero => rw [zero_mul]; exact zero_mem _
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | neg a _ ha => rw [neg_mul]; exact neg_mem ha
  | zero => rw [mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | neg a _ ha => rw [mul_neg]; exact neg_mem ha

end LocalTranslationGrading

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.HomogeneousInvolutionAndDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.HomogeneousInverse
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses


universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas 

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood  Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses MvPolynomial

namespace WeightedPiece
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas  

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.WeightedPiece.mul_mem_weightedPiece {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S] {j : ℕ} {W : Type} [AddCommGroup W]
    (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (Jx : Finset (Fin n)) (r' : ℕ) (𝒜 : (Fin j → ℤ) → AddSubgroup S) [SetLike.GradedMonoid 𝒜]
    (wS : (Fin j → ℤ) →+ W) (wL : ↥Jx ⊕ Fin r' → W) {w₁ w₂ : W} {x y : TorsorAlgebra p C Jx r'}
    (hx : x ∈ weightSubgroup p C Jx r' 𝒜 wS wL w₁) (hy : y ∈ weightSubgroup p C Jx r' 𝒜 wS wL w₂) :
    x * y ∈ weightSubgroup p C Jx r' 𝒜 wS wL (w₁ + w₂) := by
  unfold weightSubgroup at *
  induction hy using AddSubgroup.closure_induction with
  | mem y hy' =>
    induction hx using AddSubgroup.closure_induction with
    | mem x hx' =>
      apply AddSubgroup.subset_closure
      obtain ⟨l, s, ap, am, hs, hw, he⟩ := hx'
      obtain ⟨l', s', ap', am', hs', hw', he'⟩ := hy'
      refine ⟨l + l', s * s', ap + ap', am + am', SetLike.GradedMul.mul_mem hs hs', ?_, ?_⟩
      · rw [← hw, ← hw', map_add]
        have : ∀ v, (((ap + ap') v : ℕ) - ((am + am') v : ℕ) : ℤ) • wL v =
            ((ap v : ℤ) - (am v : ℤ)) • wL v + ((ap' v : ℤ) - (am' v : ℤ)) • wL v := by
          intro v; rw [← add_smul]; congr 1; simp only [Pi.add_apply, Nat.cast_add]; ring
        simp only [this, Finset.sum_add_distrib]; abel
      · have hS : ofChartRing p C Jx r' (s * s') = ofChartRing p C Jx r' s * ofChartRing p C Jx r' s' := by
          simp only [ofChartRing, map_mul]
        simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, hS]
        linear_combination (y * ∏ v, torsorVar p C Jx r' v ^ am' v) * he +
          (ofChartRing p C Jx r' s * ∏ v, torsorVar p C Jx r' v ^ ap v) * he'
    | zero => rw [zero_mul]; exact zero_mem _
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | neg a _ ha => rw [neg_mul]; exact neg_mem ha
  | zero => rw [mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | neg a _ ha => rw [mul_neg]; exact neg_mem ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.WeightedPiece.one_mem_weightedPiece {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S] {j : ℕ} {W : Type} [AddCommGroup W]
    (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (Jx : Finset (Fin n)) (r' : ℕ) (𝒜 : (Fin j → ℤ) → AddSubgroup S) [SetLike.GradedMonoid 𝒜]
    (wS : (Fin j → ℤ) →+ W) (wL : ↥Jx ⊕ Fin r' → W) : (1 : TorsorAlgebra p C Jx r') ∈ weightSubgroup p C Jx r' 𝒜 wS wL 0 := by
  apply AddSubgroup.subset_closure
  refine ⟨0, 1, 0, 0, SetLike.GradedOne.one_mem, by simp, by simp [ofChartRing]⟩

end WeightedPiece

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.WeightedPiece in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.weightedPiece_mul_mem_graded (p : ℕ) [Fact p.Prime] : WeightSubgroupIsGraded.{u} p := by
  intro n j S _ W _ C Jx r' 𝒜 _ wS wL
  exact ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.WeightedPiece.one_mem_weightedPiece C Jx r' 𝒜 wS wL, fun w w' x y hx hy => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.WeightedPiece.mul_mem_weightedPiece C Jx r' 𝒜 wS wL hx hy⟩

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.WeightedPiece Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TorsorGrading Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LocalTranslationGrading in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.invertible_of_weightZero_cofactor (p : ℕ) [Fact p.Prime] : ExistsHomogeneousInvolutionOfGradedMonoid.{u} p := by
  intro n nB j S _ W _ C r' 𝒜 _ wS wL τE hT hA hH
  obtain ⟨hh, htau⟩ := hH
  have hmul : ∀ (w₁ w₂ : W) (x y : TorsorAlgebra p C C.xs r'), x ∈ weightSubgroup p C C.xs r' 𝒜 wS wL w₁ →
      y ∈ weightSubgroup p C C.xs r' 𝒜 wS wL w₂ → x * y ∈ weightSubgroup p C C.xs r' 𝒜 wS wL (w₁ + w₂) :=
    fun _ _ _ _ hx hy => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.WeightedPiece.mul_mem_weightedPiece C C.xs r' 𝒜 wS wL hx hy
  have hh' : HasCoeffsOfWeight (weightSubgroup p C C.xs r' 𝒜 wS wL) 0 τE.h := hh
  have hX : ∀ b, HasWeightInLocalization (weightSubgroup p C C.xs r' 𝒜 wS wL) τE.h 0
      (-algebraMap _ (Localization.Away τE.h) (X b : MvPolynomial (Fin nB) (TorsorAlgebra p C C.xs r'))) := by
    intro b
    refine hasWeightInLocalization_neg hmul hh' τE.h0 (hasWeightInLocalization_algebraMap hmul hh' τE.h0 fun d => ?_)
    classical
    rw [coeff_X']; split_ifs
    · exact one_mem_grade_zero hmul hh' τE.h0
    · exact zero_mem _
  have hist : HasWeightInLocalization (weightSubgroup p C C.xs r' 𝒜 wS wL) τE.h 0
      (eval₂Hom τE.tau (fun b => -algebraMap _ (Localization.Away τE.h) (X b : MvPolynomial (Fin nB) (TorsorAlgebra p C C.xs r'))) τE.h) := by
    rw [coe_eval₂Hom, eval₂_eq]
    refine hasWeightInLocalization_sum hmul hh' τE.h0 _ _ fun d _ => ?_
    have h1 : HasWeightInLocalization (weightSubgroup p C C.xs r' 𝒜 wS wL) τE.h 0 (τE.tau (τE.h.coeff d)) := htau 0 _ (hh d)
    have h2 := hasWeightInLocalization_prod_of_weight_zero hmul hh' τE.h0 d.support
      (fun i => (-algebraMap _ (Localization.Away τE.h) (X i : MvPolynomial (Fin nB) (TorsorAlgebra p C C.xs r'))) ^ d i)
      (fun i _ => by simpa using hasWeightInLocalization_pow hmul hh' τE.h0 (hX i) (d i))
    simpa using hasWeightInLocalization_mul hmul hh' τE.h0 h1 h2
  obtain ⟨k, nn, hnn, hk⟩ := hist
  obtain ⟨hn0, rest⟩ := InvolutionOfAdditive.exists_involution_of_additive τE.h τE.h0 τE.tau hT hA k nn hk
  exact ⟨nn, hn0, hnn, rest⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

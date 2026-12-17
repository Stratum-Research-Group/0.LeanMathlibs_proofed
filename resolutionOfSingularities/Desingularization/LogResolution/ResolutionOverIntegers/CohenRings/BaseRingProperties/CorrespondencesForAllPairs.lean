import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.UntiltRingLift
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.PolydiscFactorization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.ChartDistance IsLocalRing NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def PointsExistForAllSides (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] : Prop :=
  ∀ (n : ℕ) (S : Type u) [CommRing S] (C : StrictLogChart p n S) (k K : Type u) [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
    (sd : DoubleChartSide p C κ k K), sd.HasCenters V

def SncCorrespondsForAllPairs (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] : Prop :=
  ∀ (n : ℕ) (S : Type u) [CommRing S] (Co Cs : StrictLogChart p n S) (ko Ko ks Ks : Type u) [CommRing ko] [Field Ko] [Algebra ko Ko]
    [FaithfulSMul ko Ko] [CommRing ks] [Field Ks] [Algebra ks Ks] [FaithfulSMul ks Ks] (b : Bool) (so : DoubleChartSide p Co κ ko Ko)
    (ss : DoubleChartSide p Cs κ ks Ks), MatchedPair V b so ss → IsSncAtCenterOfCorresponding V b so ss

def NormsCorrespondForAllPairs (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] : Prop :=
  ∀ (n : ℕ) (S : Type u) [CommRing S] (Co Cs : StrictLogChart p n S) (ko Ko ks Ks : Type u) [CommRing ko] [Field Ko] [Algebra ko Ko]
    [FaithfulSMul ko Ko] [CommRing ks] [Field Ks] [Algebra ks Ks] [FaithfulSMul ks Ks] (b : Bool) (so : DoubleChartSide p Co κ ko Ko)
    (ss : DoubleChartSide p Cs κ ks Ks), MatchedPair V b so ss → ExistsSncCoordsWithEqualNorms V b so ss

def UnitBallsCorrespondForAllPairs (V : PerfectCompleteValuation p O) (κ : Type u) [Field κ] : Prop :=
  ∀ (n : ℕ) (S : Type u) [CommRing S] (Co Cs : StrictLogChart p n S) (ko Ko ks Ks : Type u) [CommRing ko] [Field Ko] [Algebra ko Ko]
    [FaithfulSMul ko Ko] [CommRing ks] [Field Ks] [Algebra ks Ks] [FaithfulSMul ks Ks] (b : Bool) (so : DoubleChartSide p Co κ ko Ko)
    (ss : DoubleChartSide p Cs κ ks Ks), MatchedPair V b so ss → UnitBallsCorrespond V b so ss

variable (V : PerfectCompleteValuation p O) {Λ κ : Type u} [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p] {red₀ : Λ →+* κ} {e m : ℕ}
  {s₀ : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : FrobeniusLiftBase Λ p κ red₀ s₀ t φ) (bx : CompletionAndChartHypotheses Λ κ) (hT : CenterLeIffTiltCenterLeOfPrincipalBoundary V Λ κ hB)
include bx hT

theorem sncCorrespondence_of_points_and_snc (hP : MonicPolynomialsHaveRoots V → BoundedSeminormsArePullbacks V κ → PointsExistForAllSides V κ) (hG : MonicPolynomialsHaveRoots V → BoundedSeminormsArePullbacks V κ → SncCorrespondsForAllPairs V κ) :
    SncIffTiltSncOnChartOfBoundedSeminorms V Λ κ hB := by
  intro hF1 hAC K Kb _ _ _ _ _ _ jj F Fb red D T Tb h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 P τP R Rb ⟨j, τ, hj, hτ, hc⟩ hU hTc
  have h : DoubleChartHypotheses V t F Fb red D T Tb := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  have pu := hP hAC hF1 _ _ _ _ _ (untiltSide hB bx h)
  have pt := hP hAC hF1 _ _ _ _ _ (tiltSide hB bx h)
  obtain ⟨jt, hjt, rfl⟩ := exists_liesOnChart_tiltChart_comp_eq hc.1
  have cu := (isCenterOfUntiltPointIn_iff_untiltSide_isCenter hB bx h pu hj R).1 hU
  have ct := (isCenterOfTiltPointIn_iff_tiltSide_isCenter hB bx h pt hjt hτ Rb).1 hTc
  obtain ⟨P₁⟩ := nonempty_matchedPair_tiltSide_untiltSide hB bx h hAC hF1 pu pt hT
  obtain ⟨P₂⟩ := nonempty_matchedPair_untiltSide_tiltSide hB bx h hAC hF1 pu pt hT
  rw [isSncAt_congr (pullback_eq_boundaryIdeal_of_mem_blowupModel (untiltSide hB bx h) F h2 h7 pu cu.1), isSncAt_congr (pullback_eq_boundaryIdeal_of_mem_blowupModel (tiltSide hB bx h) Fb h4 h8 pt ct.1)]
  exact ⟨hG hAC hF1 _ _ _ _ _ _ _ _ _ _ _ P₁ jt j Rb R ⟨hjt, hj.2.1, hc⟩ ct cu,
    hG hAC hF1 _ _ _ _ _ _ _ _ _ _ _ P₂ j jt R Rb ⟨hj.2.1, hjt, hc⟩ cu ct⟩

theorem normCorrespondence_of_points_and_norms (hP : MonicPolynomialsHaveRoots V → BoundedSeminormsArePullbacks V κ → PointsExistForAllSides V κ) (hG : MonicPolynomialsHaveRoots V → BoundedSeminormsArePullbacks V κ → NormsCorrespondForAllPairs V κ) :
    ExistsSncCoordsSameNormsOnChart V Λ κ hB := by
  intro hAC hF1 K Kb _ _ _ _ _ _ jj F Fb red D T Tb h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 P τP R Rb ⟨j, τ, hj, hτ, hc⟩ hU hTc _ hs
  have h : DoubleChartHypotheses V t F Fb red D T Tb := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  have pu := hP hAC hF1 _ _ _ _ _ (untiltSide hB bx h)
  have pt := hP hAC hF1 _ _ _ _ _ (tiltSide hB bx h)
  obtain ⟨jt, hjt, rfl⟩ := exists_liesOnChart_tiltChart_comp_eq hc.1
  have cu := (isCenterOfUntiltPointIn_iff_untiltSide_isCenter hB bx h pu hj R).1 hU
  have ct := (isCenterOfTiltPointIn_iff_tiltSide_isCenter hB bx h pt hjt hτ Rb).1 hTc
  obtain ⟨P₁⟩ := nonempty_matchedPair_tiltSide_untiltSide hB bx h hAC hF1 pu pt hT
  rw [isSncAt_congr (pullback_eq_boundaryIdeal_of_mem_blowupModel (untiltSide hB bx h) F h2 h7 pu cu.1)] at hs
  rw [pullback_eq_boundaryIdeal_of_mem_blowupModel (untiltSide hB bx h) F h2 h7 pu cu.1, pullback_eq_boundaryIdeal_of_mem_blowupModel (tiltSide hB bx h) Fb h4 h8 pt ct.1]
  obtain ⟨C₁, C₂, hr, a, b, H⟩ := hG hAC hF1 _ _ _ _ _ _ _ _ _ _ _ P₁ jt j Rb R ⟨hjt, hj.2.1, hc⟩ ct cu hs
  refine ⟨C₁, C₂, hr, a, b, fun P' τ' R' Rb' ⟨j', σ, hj', hσ, hc'⟩ hU' _ hle i => ?_⟩
  obtain ⟨jt', hjt', rfl⟩ := exists_liesOnChart_tiltChart_comp_eq hc'.1
  obtain ⟨ws, hws⟩ := exists_over_untiltPoint hB P'
  obtain ⟨wo, hwo⟩ := exists_over_tiltPoint hσ
  rw [← hws.2, ← hwo.2]
  exact H jt' j' wo ws R' ⟨hjt', hj'.2.1, hc'⟩ (tiltSide_hasValuesOf_of_liesOver hB bx h hσ hwo) (untiltSide_hasValuesOf_of_liesOver hB bx h hj' hws)
    ((isCenterOfUntiltPointIn_iff_untiltSide_isCenter hB bx h pu hj' R').1 hU') hle i

theorem ballCorrespondence_of_points_and_balls (hP : MonicPolynomialsHaveRoots V → BoundedSeminormsArePullbacks V κ → PointsExistForAllSides V κ) (hG : MonicPolynomialsHaveRoots V → BoundedSeminormsArePullbacks V κ → UnitBallsCorrespondForAllPairs V κ) :
    UnitBallCorrespondenceOnChart V Λ κ hB := by
  intro hAC hF1 K Kb _ _ _ _ _ _ jj F Fb red D T Tb h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 P τP R Rb ⟨j, τ, hj, hτ, hc⟩ hU hTc _ hs
    Q τQ ⟨j', σ, hj', hσ, hc'⟩
  have h : DoubleChartHypotheses V t F Fb red D T Tb := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  have pu := hP hAC hF1 _ _ _ _ _ (untiltSide hB bx h)
  have pt := hP hAC hF1 _ _ _ _ _ (tiltSide hB bx h)
  obtain ⟨jt, hjt, rfl⟩ := exists_liesOnChart_tiltChart_comp_eq hc.1
  obtain ⟨jt', hjt', rfl⟩ := exists_liesOnChart_tiltChart_comp_eq hc'.1
  have cu := (isCenterOfUntiltPointIn_iff_untiltSide_isCenter hB bx h pu hj R).1 hU
  have ct := (isCenterOfTiltPointIn_iff_tiltSide_isCenter hB bx h pt hjt hτ Rb).1 hTc
  obtain ⟨P₁⟩ := nonempty_matchedPair_tiltSide_untiltSide hB bx h hAC hF1 pu pt hT
  rw [isSncAt_congr (pullback_eq_boundaryIdeal_of_mem_blowupModel (untiltSide hB bx h) F h2 h7 pu cu.1)] at hs
  rw [untiltSide_inUnitBall_iff hB bx h pu hj hj' cu, sameUnitDisk_iff_tiltSide_ball hB bx h pt hjt hjt' hτ hσ ct]
  exact hG hAC hF1 _ _ _ _ _ _ _ _ _ _ _ P₁ jt j Rb R ⟨hjt, hj.2.1, hc⟩ ct cu hs jt' j' ⟨hjt', hj'.2.1, hc'⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence

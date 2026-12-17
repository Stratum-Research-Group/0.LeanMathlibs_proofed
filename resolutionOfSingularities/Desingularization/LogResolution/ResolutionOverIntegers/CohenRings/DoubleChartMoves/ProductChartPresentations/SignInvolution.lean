import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.FormallyUnramifiedAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.WeightDecomposition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.ProductChartFrames
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.PolynomialExtensionOfTubeChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.GradedFormallyUnramified
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.PBasisOfUnramified
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.TiltChartHypotheses
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

namespace WeightDecomposition

theorem prod_pow_mem_piece {kb KY : Type u} [Field kb] [Field KY] [Algebra kb KY] {j n : ℕ} (G : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusGrading kb KY j)
    (x : Fin n → KY) (g : Fin n → Fin j → ℤ) (hx : ∀ i, x i ∈ G.pc (g i)) (e : Fin n → ℕ) :
    (∏ i, x i ^ e i) ∈ G.pc (∑ i, e i • g i) := by
  classical
  have key : ∀ s : Finset (Fin n), (∏ i ∈ s, x i ^ e i) ∈ G.pc (∑ i ∈ s, e i • g i) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simpa using G.one
    · intro a s ha ih
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact G.mul _ _ _ _ (pow_mem_piece (hx a) _) ih
  exact key _

end WeightDecomposition

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.WeightDecomposition Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CoefficientMapExtension in
set_option maxHeartbeats 1600000 in
theorem signInvolutionExists (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.ExistsWeightZeroUnramifiedLocalization Vp Λ kb := by
  classical
  intro red mt t K₀ KV _ _ _ _ _ _ l FV TD ek F₀ N X' V L KY _ _ ib N1 β wβ G bx τ H₁ πA s sb sb' θB zB hCF hFL hLC hSA hN hek
    hp hG hΛ hind htop hτ hX hk hdet hrow hbx hH₁cc hH₁w hπA hs hsbs hbv hsb't hsb'b hsb's hθB hθw hzB
  have hH₁ne : H₁ ≠ 0 := fun h => by rw [h, map_zero] at hH₁cc; exact zero_ne_one hH₁cc
  have hRbFG := hFL red t FV TD ek L.doubleChart hΛ hek
  have hfin := hCF kb TD.Kb KY N1 ib β L.doubleChart.D.Rb (L.evalAt ib β H₁) hRbFG.1 hRbFG.2 htop
  have unrQ := WeightDecomposition.formallyUnramified_atPrime_of_uniformizer_mem hLC L ib β G bx τ H₁ πA s sb sb' θB zB hfin.1 hk hind hH₁ne hX hdet hπA hs hsbs hbv
    hsb't hsb'b hsb's hθB hzB
  obtain ⟨FY, -, hι, hβ, -, hch⟩ := existsFrameOnProductCharts Vp Λ kb red t FV TD ek 1 (fun _ => L.doubleChart) KY ib N1 β wβ (fun _ => H₁)
    (fun _ => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β L.doubleChart.D.Rb (L.evalAt ib β H₁)) one_pos hind htop (fun _ => hH₁ne) (fun _ => hH₁w) (fun _ => rfl)
  have hinvA := (hch 0).2
  have hcoord := ChartCoordinates.coordinates_compatible L.doubleChart
  have hpcH : L.evalAt ib β H₁ ∈ FY.G.pc 0 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.WeightDecomposition.aeval_mem_piece_of_isWeighted ib β L.doubleChart.D.Rb TD.T.Fb.G FY.G wβ hι hβ hH₁w
  have hh0 : L.evalAt ib β H₁ ≠ 0 := HomogeneousParts.aeval_map_ne_zero_of_algebraicIndependent ib β hind _ H₁ hH₁ne
  have hXh : ∀ a, ∃ g, ib (TD.tiltCoord a) ∈ FY.G.pc g := fun a => by
    obtain ⟨g, hg⟩ := hcoord.2.2.2.2 (L.doubleChart.P.σ.symm (Sum.inl a))
    exact ⟨g, hι _ _ (by rw [← hcoord.1 a]; exact hg)⟩
  have hz : ∀ a, ∃ g, (zB a : KY) ∈ FY.G.pc g := by
    intro a
    rw [hzB]
    rcases a with a | i | b
    · exact hXh a
    · obtain ⟨w, k, P, hP, hθP⟩ := hθw i
      refine ⟨w + -(k • (0 : Fin (l + TD.r) → ℤ)), ?_⟩
      have hne : L.evalAt ib β H₁ ^ k ≠ 0 := pow_ne_zero _ hh0
      have hθeq : (θB i : KY) = L.evalAt ib β P * (L.evalAt ib β H₁ ^ k)⁻¹ := by
        rw [← hθP, mul_inv_cancel_right₀ hne]
      show (θB i : KY) ∈ _
      rw [hθeq]
      exact FY.G.mul _ _ _ _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.WeightDecomposition.aeval_mem_piece_of_isWeighted ib β L.doubleChart.D.Rb TD.T.Fb.G FY.G wβ hι hβ hP)
        (FY.G.inv _ _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.WeightDecomposition.pow_mem_piece hpcH k))
    · refine Fin.addCases (fun k => ?_) (fun b => ?_) b
      · obtain ⟨g, hg⟩ := hcoord.2.2.2.2 (L.doubleChart.P.σ.symm (Sum.inr (Sum.inr (Sum.inr k))))
        refine ⟨g, ?_⟩
        show L.productCoord ib β G (Fin.castAdd _ k) ∈ _
        rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart.productCoord, Fin.append_left]
        exact hι _ _ hg
      · obtain ⟨w, hw⟩ := hrow b
        refine ⟨w, ?_⟩
        show L.productCoord ib β G (Fin.natAdd _ b) ∈ _
        rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart.productCoord, Fin.append_right]
        refine Submodule.sum_mem _ (fun b' _ => ?_)
        have hm := FY.G.mul _ _ _ _ (hι _ _ (hw b')) (hβ b')
        rwa [sub_add_cancel] at hm
  have hπh : ∃ g, (πA : KY) ∈ FY.G.pc g := by
    choose g hg using hXh
    refine ⟨∑ i, TD.α i • g i, ?_⟩
    rw [hπA, (ChartCoordinates.tie_of_mem_charts L.doubleChart.mem).2.2.2.1, map_prod]
    simp only [map_pow]
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.WeightDecomposition.prod_pow_mem_piece FY.G _ g hg TD.α
  have hft : Module.Finite (productChart ib β L.doubleChart.D.Rb (L.evalAt ib β H₁))
      (KaehlerDifferential ℤ (productChart ib β L.doubleChart.D.Rb (L.evalAt ib β H₁))) := by
    obtain ⟨hm, hpb⟩ := (hSA red t FV TD ek F₀ N X' V L KY ib N1 β G H₁ hind htop hH₁ne hdet).2
    have hq : ringExpChar kb = p := by
      haveI : ExpChar kb p := ExpChar.prime Fact.out
      exact ringExpChar.eq kb p
    rw [hq] at hpb
    haveI := charP_of_injective_algebraMap (algebraMap kb (productChart ib β L.doubleChart.D.Rb (L.evalAt ib β H₁))).injective p
    exact TiltFrameReduction.finite_kaehlerDifferential_of_isPBasisRing p _ hpb
  obtain ⟨f, hf0, hf1, hfunr⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.gradedFormallyUnramifiedAfterInverting kb KY FY.G
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β L.doubleChart.D.Rb (L.evalAt ib β H₁)) zB πA hinvA hz hπh hft unrQ
  obtain ⟨P, k, hP⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CoefficientMapExtension.exists_mul_pow_eq_coeffMapEval ib β L.doubleChart.D.Rb (L.evalAt ib β H₁) H₁ rfl hh0 f f.2
  have hPpc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.coeffMapEval ib β L.doubleChart.D.Rb P ∈ FY.G.pc 0 := by
    rw [← hP]; simpa using FY.G.mul _ _ _ _ hf0 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.WeightDecomposition.pow_mem_piece hpcH k)
  obtain ⟨F, hFw, hFe⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.WeightDecomposition.exists_isWeighted_zero_aeval_eq ib β L.doubleChart.D.Rb TD.T.Fb.G FY.G wβ hι hβ L.doubleChart.invRb P hPpc
  have hF0 : F ≠ 0 := by
    intro hF
    rw [hF, map_zero] at hFe
    have hf : f = 0 := by
      have hz0 : (f : KY) * L.evalAt ib β H₁ ^ k = 0 := by rw [hP, ← hFe]
      exact (Subalgebra.coe_eq_zero _).1 ((mul_eq_zero.1 hz0).resolve_right (pow_ne_zero _ hh0))
    rw [hf, zero_sub] at hf1
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hf1
    have hu : IsUnit πA := IsUnit.of_mul_eq_one (-a) (by rw [mul_neg, mul_comm, ha, neg_neg])
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure.WeightDecomposition.not_isUnit_uniformizer_productChart ib β L.doubleChart.D.Rb hind hH₁cc L.doubleChart.D.πRb (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UniformizerNonUnit.not_isUnit_tiltUniformizer L.doubleChart) πA hπA hu
  exact ⟨F, k, f, hF0, hFw, by rw [hP, ← hFe]; rfl, hf1, hfunr⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure

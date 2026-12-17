import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CoefficientMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalBaseChangeMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.SquareLocalization
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.CanonicalityAtNodes
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.CenterExtension
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.ColumnInvariantDirection
import Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.GradedChartBounds
import Desingularization.FunctorialResolution.LaurentCharts.CentreNodes
import Desingularization.FunctorialResolution.LaurentCharts.CentreStepCharts
import Desingularization.FunctorialResolution.LaurentCharts.ColumnChartDefinitions
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
namespace Desingularization.FunctorialResolution.LaurentCharts.ChildChartCanonicalBaseChange
universe u

section

open AddMonoidAlgebra

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.childChart_canonical_of_smooth_base_change (h5 : _root_.Desingularization.FunctorialResolution.LaurentCharts.SmoothBaseChangeSmoothAtPrimes.{u}) : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupCanonicalStep.{u} := by
  intro k _ A _ _ _ r hkA Sj IW pw CI Dom cidx b A' _ _ _ P' _ hkA' b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφb₁ hφb₂ hφ₁ hφ₂ a ha B
    N N' hb hN hN' hCan L L' hL hL'
  have hI := hN.2.2.1
  have hI' := hN'.2.2.1
  have hC := hN.2.1
  have hC' := hN'.2.1
  obtain ⟨c1, m1, hc1, hm1, hV1⟩ := hCan.1
  obtain ⟨c2, m2, hc2, hm2, hV2⟩ := hCan.2.1
  have hS := hCan.2.2.1
  obtain ⟨ψ₁, hψ₁, hfl₁⟩ := hCan.2.2.2.2.2.2.2.1
  obtain ⟨ψ₂, hψ₂, hfl₂⟩ := hCan.2.2.2.2.2.2.2.2
  change single m1 c1 ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart at hm1
  change single m2 c2 ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart at hm2
  change Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart) = Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c1 m1}) at hV1
  change Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart) = Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c2 m2}) at hV2
  have hψ₁' : ∀ x : N.chart, ((ψ₁ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) :=
    fun x => (hψ₁ x).trans (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.ofCoeff_mapRange_eq φ₁ _)
  have hψ₂' : ∀ x : N'.chart, ((ψ₂ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) :=
    fun x => (hψ₂ x).trans (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.ofCoeff_mapRange_eq φ₂ _)
  have hA : ∀ x : A, single 0 (algebraMap A (FractionRing A) x) ∈ N.chart := fun x => by
    have h : (single 0 (algebraMap A (FractionRing A) x) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := by rw [hC]; exact ⟨_, N.baseSubalgebra.algebraMap_mem x, rfl⟩
    exact h.1
  have hA' : ∀ x : A, single 0 (algebraMap A (FractionRing A) x) ∈ N'.chart := fun x => by
    have h : (single 0 (algebraMap A (FractionRing A) x) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) ∈
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart N'.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) := by rw [hC']; exact ⟨_, N'.baseSubalgebra.algebraMap_mem x, rfl⟩
    exact h.1
  have hle1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart ≤ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart) := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hle2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart ≤ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart) := fun x hx => Algebra.subset_adjoin (Or.inr hx)
  have CV1 := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.gradedCenter_extension h5 b₁ hb₁ φ₁ hφb₁ hφ₁ a N.chart hI.1 hA N.residual N.exceptionalGenerators hI.2.2.1 b B rfl ψ₁ hψ₁ _ hc1 hm1 hV1 hle1
  have CV2 := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.gradedCenter_extension h5 b₂ hb₂ φ₂ hφb₂ hφ₂ a N'.chart hI'.1 hA' N'.residual N'.exceptionalGenerators hI'.2.2.1 b B rfl ψ₂ hψ₂ _ hc2 hm2 hV2
    hle2
  have hss : N.depth = N'.depth := Nat.succ_injective hCan.2.2.2.1
  have hρ1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ N.residual ∈ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart) := hle1 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange hI.2.2.1.2.2.1)
  have hρ2 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ N'.residual ∈ Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart) := hle2 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange hI'.2.2.1.2.2.1)
  have hlt2 : N.depth < N'.depth + 1 := by omega
  have hbd := hCan.2.2.2.2.1 N.depth (Nat.lt_succ_self _) hlt2
  have hsp : Ideal.span {(⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ N.residual, hρ1⟩ : Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart))} = Ideal.span {(⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ N'.residual, hρ2⟩ : Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart))} := by
    rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.idealSpan_singleton _ hρ1, ← _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.idealSpan_singleton _ hρ2]
    have e1 : (fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r => ofCoeff (Finsupp.mapRange φ₁ φ₁.map_zero f.coeff)) ''
        N.toInversionNode.generatorSets ⟨N.depth, Nat.lt_succ_self _⟩ = {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ N.residual} := by
      show _ '' _root_.Desingularization.FunctorialResolution.LaurentCharts.exceptionalGeneratorSets N.exceptionalGenerators N.residual ⟨N.depth, _⟩ = _
      rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.columnGenerators_last N.exceptionalGenerators N.residual _ rfl, Set.image_singleton, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.ofCoeff_mapRange_eq]
    have e2 : (fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r => ofCoeff (Finsupp.mapRange φ₂ φ₂.map_zero f.coeff)) ''
        N'.toInversionNode.generatorSets ⟨N.depth, hlt2⟩ = {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ N'.residual} := by
      have hz : _root_.Desingularization.FunctorialResolution.LaurentCharts.exceptionalGeneratorSets N'.exceptionalGenerators N'.residual ⟨N.depth, hlt2⟩ = {N'.residual} := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.columnGenerators_last N'.exceptionalGenerators N'.residual hlt2 hss
      show _ '' _root_.Desingularization.FunctorialResolution.LaurentCharts.exceptionalGeneratorSets N'.exceptionalGenerators N'.residual ⟨N.depth, hlt2⟩ = _
      rw [hz, Set.image_singleton, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.ofCoeff_mapRange_eq]
    rw [← e1, ← e2]
    exact hbd
  have hE := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.gradedCenter_congr _ hρ1 hρ2 hsp b
  have hcent12 : ∀ x : N.chart, x ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre N.chart N.residual b →
      (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r), hle1 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange x.2)⟩ : Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart)) ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ N'.residual) b :=
    fun x hx => hE ▸ _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.mem_gradedCenter_extension hψ₁' hle1 CV1 x hx
  have hcent21 : ∀ x : N'.chart, x ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre N'.chart N'.residual b →
      (⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₂ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r), hle2 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange x.2)⟩ : Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart)) ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre (Algebra.adjoin k ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₁ B N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r)) ∪ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ₂ B N'.chart)) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ₁ N.residual) b :=
    fun x hx => hE.symm ▸ _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.mem_gradedCenter_extension hψ₂' hle2 CV2 x hx
  have d12 := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.columnInvariant_direction hI hI' hC' φ₁ φ₂ B _ _ hS hc2 hm2 hV2 hle1 hle2 ψ₂ hψ₂' hcent12 CV2 hL hL'
  have d21 := _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.columnInvariant_direction hI' hI hC φ₂ φ₁ B _ _ hS hc1 hm1 hV1 hle2 hle1 ψ₁ hψ₁' hcent21 CV1 hL' hL
  refine ⟨?_, fun l hl l' hl' => ?_⟩
  · have ha0 : algebraMap A' (FractionRing A') a ≠ 0 := by
      intro h0
      refine ha ?_
      rw [(IsFractionRing.injective A' (FractionRing A')) (h0.trans (map_zero _).symm)]
      exact P'.zero_mem
    have hST := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.exists_pow_mul_mem_of_mem_adjoin_inv hkA' ((φ₁ '' (N.baseSubalgebra : Set (FractionRing A))) ∪ φ₂ '' (N'.baseSubalgebra : Set (FractionRing A))) a ha0
    have l1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.exists_uniform_pow_mul_mem a _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.coordinateScales L) φ₁ fun g hg => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.exists_pow_mul_mem_span a hST _ _ (d12 g hg)
    have l2 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.exists_uniform_pow_mul_mem a _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N'.coordinateScales L') φ₂ fun g hg => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.exists_pow_mul_mem_span a hST _ _ (d21 g hg)
    refine l1.elim fun M1 hM1 => l2.elim fun M2 hM2 => ⟨a ^ (M1 + M2), ?_, ?_, ?_⟩
    · exact fun h => ha (‹P'.IsPrime›.mem_of_pow_mem _ h)
    · intro x hx
      have h1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.pow_mul_mem_span_of_forall a _ _ M1 (fun y (hy : y ∈ φ₁ '' {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.coordinateScales L}) =>
        hy.elim fun g hg => hg.2 ▸ hM1 g hg.1) x hx
      rw [Submodule.restrictScalars_mem, Algebra.smul_def, map_pow, pow_add, mul_comm (_ ^ M1), mul_assoc]
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.subalgebra_coe_mul_mem (⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.algebraMap_pow_mem _ a M2⟩ : Algebra.adjoin A' _) h1
    · intro x hx
      have h1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.pow_mul_mem_span_of_forall a _ _ M2 (fun y (hy : y ∈ φ₂ '' {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N'.coordinateScales L'}) =>
        hy.elim fun g hg => hg.2 ▸ hM2 g hg.1) x hx
      rw [Submodule.restrictScalars_mem, Algebra.smul_def, map_pow, pow_add, mul_assoc]
      exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.subalgebra_coe_mul_mem (⟨_, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.algebraMap_pow_mem _ a M1⟩ : Algebra.adjoin A' _) h1
  · have hX1 := (_root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupChart_step k A r hkA Sj IW pw CI (fun _ => True) cidx b N (fun _ _ _ _ _ _ => trivial) hb
      ⟨trivial, hN.2⟩ L hL l hl).2
    have hX2 := (_root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupChart_step k A r hkA Sj IW pw CI (fun _ => True) cidx b N' (fun _ _ _ _ _ _ => trivial) hb
      ⟨trivial, hN'.2⟩ L' hL' l' hl').2
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.CanonicalChildCharts.childChart_canonical_of_nodes φ₁ φ₂ B hφ₁ hφ₂ N N' hb hI hI' hL hL' hCan hc1 hm1 hV1 hc2 hm2 hV2 hS ψ₁ hψ₁ hfl₁ ψ₂ hψ₂
      hfl₂ hle1 hle2 CV1 CV2 hcent12 hcent21 d12 hl hl' hX1 hX2

end

end Desingularization.FunctorialResolution.LaurentCharts.ChildChartCanonicalBaseChange

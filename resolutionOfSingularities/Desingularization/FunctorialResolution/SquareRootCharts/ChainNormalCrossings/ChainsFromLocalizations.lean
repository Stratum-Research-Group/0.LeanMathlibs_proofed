import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras
import Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.RefinedChartJacobians
import Desingularization.FunctorialResolution.ArtinianChainConstruction.JetOverlaps
import Desingularization.FunctorialResolution.ArtinianChainConstruction.RegularityDescent
import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.ChainConstruction.LocalDescentRegularity
import Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.AdjoinInverse
import Desingularization.FunctorialResolution.ChainConstruction.ValuationBoundedSets
import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.IntegralClosureOfBlowupAlgebra
import Desingularization.FunctorialResolution.SncCharts.Definitions
import Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.AdjoinInverseCharts
import Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.Definitions
namespace Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.ChainsFromLocalizations
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

section

noncomputable section

section

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.LocalCriteria.snc_at_prime_of_localization {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    (IS : Ideal A) (V : Subalgebra A K → Set K) (X' Xg : Subalgebra A K) (G J0 : Set K) (j t t' : K) (hjG : j ∈ G)
    (hjnz : j ∈ nonZeroDivisors K) (ht : t ∈ X') (hu : IsUnit t)
    (hloc : _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse X' t = _root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg t')
    (hB : V (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse X' t) = (Submodule.span (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse X' t) G : Set K))
    (hA2 : V (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg t') = (Submodule.span (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg t') J0 : Set K))
    (hA1 : ∀ j ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg t') J0, j ∈ nonZeroDivisors K →
      ∀ (Pp : Ideal (_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg t' : Set K) J0 j)) [Pp.IsPrime],
        IS.map (algebraMap A _) ≤ Pp →
          _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime Pp) (IS.map (algebraMap A (Localization.AtPrime Pp))) Fin.elim0)
    (P : Ideal (_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) (X' : Set K) G j)) [hPp : P.IsPrime]
    (hIS : IS.map (algebraMap A (_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) (X' : Set K) G j)) ≤ P)
    (htP : (⟨t, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.le_integralClosureOfBlowupAlgebra X' G j ht⟩ : _root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) (X' : Set K) G j) ∉ P) :
    _root_.Desingularization.FunctorialResolution.SncCharts.IsSimpleNormalCrossing (Localization.AtPrime P) (IS.map (algebraMap A (Localization.AtPrime P))) Fin.elim0 := by
  have hspanEq : (Submodule.span (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse X' t) G : Set K) = Submodule.span (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg t') J0 := by
    rw [← hB, hloc, hA2]
  have hS : (Submodule.span (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse X' t) G : Set K) = Submodule.span (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse X' t) J0 :=
    hspanEq.trans (_root_.Desingularization.FunctorialResolution.ChainConstruction.span_congr_ring hloc.symm J0)
  have hjmem : j ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg t') J0 := by
    have h1 : j ∈ (Submodule.span (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse X' t) G : Set K) := Submodule.subset_span hjG
    rw [hspanEq] at h1
    exact h1
  have hchart : Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) (X' : Set K) G j : Set K) ∪ {Ring.inverse t}) =
      _root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse Xg t' : Set K) J0 j := by
    have e1 : Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) (X' : Set K) G j : Set K) ∪ {Ring.inverse t}) =
        _root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) (_root_.Desingularization.FunctorialResolution.ChainConstruction.adjoinInverse X' t : Set K) G j :=
      _root_.Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.adjoin_inverse_normalizedBlowup X' G j ht hu
    rw [e1, ← hloc]
    exact congrArg (fun B : Subalgebra A K => (integralClosure B K).restrictScalars A)
      (_root_.Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.adjoin_eq_of_span _ _ _ j hS)
  have hsnc := _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.normalCrossings_of_subalgebra_eq hchart IS (hA1 j hjmem hjnz)
  obtain ⟨P', hP', hPP', E, hE⟩ := _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.exists_atPrime_equiv_adjoin_inverse (_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) (X' : Set K) G j)
    (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.le_integralClosureOfBlowupAlgebra X' G j ht) hu P htP
  have hISP' : IS.map (algebraMap A (Algebra.adjoin A ((_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) (X' : Set K) G j : Set K) ∪
      {Ring.inverse t}))) ≤ P' := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    exact hPP' _ (hIS (Ideal.mem_map_of_mem _ ha))
  have h' := @hsnc P' hP' hISP'
  exact _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.isSimpleNormalCrossing_map_ringEquiv E.symm (fun a => by rw [RingEquiv.symm_apply_eq]; exact (hE a).symm) IS h'

end

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.chain_snc_of_descent_and_localized_snc (hD : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.RegularityDescendsToLocalizedCharts.{u}) (hA1 : _root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.LocalizedChartSnc.{u}) : _root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.ChainSncOverCenter.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ hft hred 𝔈 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hU1 hU2
    hDim hFF hP hYc mc cc hspan hunit mn nnG mJ JG hN hXp hJG hV
  have : IsArtinianRing K := hR.1
  intro i l l' P hPi hIS
  have hle1 : _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l ≤ (⟨mc, cc, mn, nnG, mJ, JG⟩ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A K).thirdChartAlgebra i l l' :=
    _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.le_integralClosureOfBlowupAlgebra (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) (Set.range (JG i l)) (JG i l l')
  have hIS𝔓 : IS.map (algebraMap A (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l)) ≤ P.comap (Subalgebra.inclusion hle1) := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    exact hIS (Ideal.mem_map_of_mem _ ha)
  obtain ⟨c, c', hc, hc', hc𝔈, hc'𝔈, hu, ρ, hXX, g, hg, hgnz, t, ht, t', ht𝔓, htnz, ht'nz, ht'Xg, hloc⟩ :=
    hXp i l (P.comap (Subalgebra.inclusion hle1)) inferInstance hIS𝔓
  have hBt := _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.jacobianValueSet_localization_refinedChart (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.jet_valuation_localization_of_regular_descent hD) k p A K hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hU1 hU2
    hDim hFF hP mc cc hspan hunit mn nnG mJ JG hN hXp hJG hV i l t ht htnz
  have hAt := hD k p A K hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hU1 hU2 hDim hFF hP mc cc
    hspan hunit c c' hc hc' hc𝔈 hc'𝔈 hu ρ hXX g hg hgnz t' ht'Xg ht'nz
  have hA1t := hA1 k p A K hft hred 𝔈 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hU1 hU2 hDim hFF hP hYc mc
    cc hspan hunit c c' hc hc' hc𝔈 hc'𝔈 hu ρ hXX g hg hgnz t' ht'Xg ht'nz
  have htP : (⟨t, _root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.ChartAlgebras.le_integralClosureOfBlowupAlgebra _ _ _ ht⟩ : _root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := A) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l : Set K)
      (Set.range (JG i l)) (JG i l l')) ∉ P := by
    intro h
    apply ht𝔓
    rw [Ideal.mem_comap, Subalgebra.inclusion_mk]
    exact h
  exact _root_.Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.LocalCriteria.snc_at_prime_of_localization IS (_root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.secondBlowupChartAlgebra (A := A) cc nnG i l) (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g)
    (Set.range (JG i l)) (_root_.Desingularization.FunctorialResolution.ChainConstruction.valuationBoundedSet S Ach J d (_root_.Desingularization.FunctorialResolution.ArtinianChainConstruction.localizedChartAlgebra k Q 𝔈 IS s e cc c c' hc hc' hu ρ g)) (JG i l l') t t' ⟨l', rfl⟩
    (hJG i l l').2 ht (IsArtinianRing.isUnit_of_mem_nonZeroDivisors htnz) hloc hBt hAt.1 hA1t P (hPp := hPi) hIS htP

end

end

end Desingularization.FunctorialResolution.SquareRootCharts.ChainNormalCrossings.ChainsFromLocalizations

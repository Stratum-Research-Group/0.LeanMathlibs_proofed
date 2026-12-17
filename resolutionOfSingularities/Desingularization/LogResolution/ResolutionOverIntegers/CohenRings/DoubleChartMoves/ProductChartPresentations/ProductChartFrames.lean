import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.AlgebraicIndependenceHomogeneous
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorusVarietyExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ProductChartBoundaryVariety
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure
universe u

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)
theorem existsFrameOnProductCharts {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.ExistsFrameOnProductCharts Vp Λ kb := by
  classical
  intro red mt t KV _ _ l FV TD ek m CD KY _ _ ib N1 β wβ H A hm hind hgen hH0 hHw hA
  have : FaithfulSMul kb TD.Kb :=
    (faithfulSMul_iff_algebraMap_injective kb TD.Kb).2 (algebraMap kb TD.Kb).injective
  obtain ⟨F, hFX, hFπ, hFpc⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.existsTorusVarietyWithSameBoundary kb TD.Kb TD.T.Fb
  obtain ⟨-, -, -, -, -, -, -, hpullb, -, -, -, -, -, -, hchAAb, -, hXb, -⟩ := TD.clauses
  let h : Fin m → KY := fun a =>
    MvPolynomial.aeval β (MvPolynomial.map (ib.toRingHom.comp (CD a).D.Rb.val.toRingHom) (H a))
  have hA' : ∀ a, A a = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β (CD a).D.Rb (h a) := hA
  have hne : ∀ a, h a ≠ 0 := fun a => HomogeneousParts.aeval_map_ne_zero_of_algebraicIndependent ib β hind _ (H a) (hH0 a)
  have hadj : ∀ a, h a ∈ Algebra.adjoin kb ((ib '' ((CD a).D.Rb : Set TD.Kb)) ∪ Set.range β) :=
    fun a => HomogeneousParts.aeval_map_mem_adjoin ib β _ (H a)
  have hRbch : ∀ a, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart (CD a).D.Rb := fun a => by
    have := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousPrincipalNeighborhoods.isNormalAffineChart_adjoinInverse hchAAb (CD a).hb.2 (CD a).hb_ne
    rw [(CD a).hRb]; exact this
  have hRbspec : ∀ a, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (CD a).D.Rb ⊆ F.X := fun a R hR => by
    rw [hFX, hXb]
    have := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousPrincipalNeighborhoods.spec_adjoinInverse (CD a).hb.2 (CD a).hb_ne
    rw [(CD a).hRb] at hR
    have hR' : R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse TD.AAb ((CD a).hb : TD.Kb)) := hR
    rw [this] at hR'
    exact hR'.1
  have hpc : F.G.pc = TD.T.Fb.G.pc := funext hFpc
  have hinvb : ∀ a, F.G.IsGradedSubalgebra (CD a).D.Rb := fun a => by
    unfold Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusGrading.IsGradedSubalgebra; rw [hpc]; exact (CD a).invRb
  have hS : (Finset.univ.image fun a => ((CD a).D.Rb, h a)).Nonempty :=
    (Finset.univ_nonempty_iff.2 ⟨⟨0, hm⟩⟩).image _
  obtain ⟨FY, hX, hι, hβ, hπ, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChartsFormBoundaryVariety kb TD.Kb KY F ib β wβ
    (Finset.univ.image fun a => ((CD a).D.Rb, h a)) hind hgen hS (by
      intro Ah hAh
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hAh
      refine ⟨hRbch a, hinvb a, hRbspec a, hne a, hadj a,
        MvPolynomial.map (CD a).D.Rb.val.toRingHom (H a), ?_, ?_⟩
      · rw [MvPolynomial.map_map]
      · intro d hd
        obtain ⟨w', hw', hs⟩ := hHw a d (MvPolynomial.support_map_subset _ _ hd)
        refine ⟨w', ?_, hs⟩
        rw [MvPolynomial.coeff_map, hFpc]; exact hw')
  have hι' : ∀ w (f : TD.Kb), f ∈ TD.T.Fb.G.pc w → ib f ∈ FY.G.pc w := fun w f hf =>
    hι w f (by rw [hFpc]; exact hf)
  refine ⟨FY, ?_, hι', hβ, ?_, ?_⟩
  · rw [hX]
    ext R
    simp only [Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and, hA']
    constructor
    · rintro ⟨Ah, ⟨a, rfl⟩, hR⟩; exact ⟨a, hR⟩
    · rintro ⟨a, hR⟩; exact ⟨_, ⟨a, rfl⟩, hR⟩
  · intro R hR
    obtain ⟨hc, hπR⟩ := hπ R hR
    rw [hFX] at hc
    rw [hπR, hFπ, ← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseChart.pullback_eq_of_mem TD.T.Fb.var TD.T.Fb.idl hc, hpullb _ hc]
    exact HomogeneousParts.spanIn_image_spanIn_singleton ib R _
  · intro a
    refine ⟨?_, ?_⟩
    · rw [hA' a]
      exact (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.WeightedProductChart.isAffineChart_productChart_and_spec_eq ib β hind hgen _ (hRbch a) (h a) (hadj a) (hne a)).1
    · refine HomogeneousParts.isGradedSubalgebra_of_eq_adjoin FY.G (A a) _ (hA' a) ?_
      rintro t ((⟨x, hx, rfl⟩ | ⟨b, rfl⟩) | ht)
      · exact HomogeneousParts.map_mem_homogeneousPart TD.T.Fb.G FY.G ib (CD a).D.Rb (A a) hι'
          (fun x hx => by rw [hA' a]; exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨x, hx, rfl⟩))) (CD a).invRb hx
      · exact HomogeneousParts.mem_homogeneousPart_of_mem_component FY.G (A a) _ (hβ b)
          (by rw [hA' a]; exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨b, rfl⟩)))
      · rw [Set.mem_singleton_iff.1 ht]
        have h0 : h a ∈ FY.G.pc 0 := HomogeneousParts.aeval_map_mem_component_zero FY.G β wβ hβ _ (H a) (fun d hd => by
          obtain ⟨w', hw', hs⟩ := hHw a d hd
          exact ⟨w', hι' w' _ hw', hs⟩)
        have h1 := FY.G.inv 0 _ h0
        rw [neg_zero] at h1
        exact HomogeneousParts.mem_homogeneousPart_of_mem_component FY.G (A a) 0 h1
          (by rw [hA' a]; exact Algebra.subset_adjoin (Or.inr rfl))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure

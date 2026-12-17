import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.OpenLogRegularLocus
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood

universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {n : ℕ} (t : Fin n → Λ)

theorem algebraMap_mem_pullback_boundaryIdeal (hMo : ModelProperties Λ) {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} (hBoundaryContainsParameters : BoundaryContainsParameters F t) {W : PointSpace Λ K} (hW : F.IsBlowupModel W)
    {R : Subalgebra Λ K} (hR : R ∈ W) (i : Fin n) : algebraMap Λ K (t i) ∈ pullback F.X F.π R := by
  obtain ⟨-, -, ⟨hOv, -⟩, -, -, -⟩ := hMo.var hW
  obtain ⟨R₀, hR₀, hd⟩ := hOv R hR
  exact Submodule.subset_span ⟨R₀, hR₀, hd, hBoundaryContainsParameters R₀ hR₀ i⟩

theorem exists_isNormalAffineChart_isSncAt (hB : ChartAxioms Λ) (hMo : ModelProperties Λ) (hSN : ExistsBasicOpenIsSncAt Λ t) {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} (hBoundaryContainsParameters : BoundaryContainsParameters F t)
    {W : PointSpace Λ K} (hW : F.IsBlowupModel W) {R : Subalgebra Λ K} (hR : R ∈ W) (hs : IsSncAt (pullback F.X F.π) R) :
    ∃ (B : Subalgebra Λ K) (S : Set K), Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart B ∧ R ∈ spec B ∧ spec B ⊆ W ∧ S.Finite ∧ IsGeneratedOn B (pullback F.X F.π) S ∧
      ∀ R' ∈ spec B, IsSncAt (pullback F.X F.π) R' := by
  obtain ⟨A, S, hA, hRA, hAW, hSf, hg⟩ := exists_chart_isGeneratedOn hMo hW hR
  obtain ⟨s, hsA, hu, hall⟩ := hSN K _ A R S F.p F.p_prime F.p_nonunit hA hRA hSf hg
    (fun R' h => residueChar_mem_pullback hMo hW (hAW h)) (fun R' h i => algebraMap_mem_pullback_boundaryIdeal t hMo hBoundaryContainsParameters hW (hAW h) i) hs
  have hc := hB.away_chart hA hsA hu.2.1
  have hsub : spec (away A s) ⊆ spec A := by rw [hc.2]; exact fun R' h => h.1
  refine ⟨away A s, S, hc.1, by rw [hc.2]; exact ⟨hRA, hu⟩, hsub.trans hAW, hSf,
    isGeneratedOn_away hB hA hsA hu.2.1 hg, fun R' hR' => ?_⟩
  by_cases h1 : (1 : K) ∈ pullback F.X F.π R'
  · exact isSncAt_of_one_mem_pullback hB hMo hW (hAW (hsub hR')) h1
  · exact hall R' hR' h1

theorem exists_isNormalAffineChart_isLogRegular (hB : ChartAxioms Λ) (hMo : ModelProperties Λ) (hGN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.ExistsLogRegularNeighborhood Λ t) {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} (hBoundaryContainsParameters : BoundaryContainsParameters F t)
    {W : PointSpace Λ K} (hW : F.IsBlowupModel W) {R : Subalgebra Λ K} (hR : R ∈ W) (hs : IsLogRegular (pullback F.X F.π) R)
    (hPS : IsPrincipalAt (pullback F.X F.π) R ∨ IsSncAt (pullback F.X F.π) R) :
    ∃ B : Subalgebra Λ K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart B ∧ R ∈ spec B ∧ spec B ⊆ W ∧ ∀ R' ∈ spec B, IsLogRegular (pullback F.X F.π) R' := by
  obtain ⟨A, S, hA, hRA, hAW, hSf, hg⟩ := exists_chart_isGeneratedOn hMo hW hR
  obtain ⟨s, hsA, hu, hall⟩ := hGN K _ A R S F.p F.p_prime F.p_nonunit hA hRA hSf hg
    (fun R' h => residueChar_mem_pullback hMo hW (hAW h)) (fun R' h i => algebraMap_mem_pullback_boundaryIdeal t hMo hBoundaryContainsParameters hW (hAW h) i) hs hPS
  have hc := hB.away_chart hA hsA hu.2.1
  have hsub : spec (away A s) ⊆ spec A := by rw [hc.2]; exact fun R' h => h.1
  refine ⟨away A s, hc.1, by rw [hc.2]; exact ⟨hRA, hu⟩, hsub.trans hAW, fun R' hR' => ?_⟩
  by_cases h1 : (1 : K) ∈ pullback F.X F.π R'
  · exact isLogRegular_of_one_mem_pullback hB hMo hW (hAW (hsub hR')) h1
  · exact hall R' hR' h1

theorem isOpenSubspace_setOf_isSncAt (hB : ChartAxioms Λ) (hMo : ModelProperties Λ) (hSN : ExistsBasicOpenIsSncAt Λ t) {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} (hBoundaryContainsParameters : BoundaryContainsParameters F t)
    {W : PointSpace Λ K} (hW : F.IsBlowupModel W) : IsOpenSubspace {R ∈ W | IsSncAt (pullback F.X F.π) R} W := by
  refine ⟨fun R h => h.1, fun R hR => ?_⟩
  obtain ⟨B, S, hBc, hRB, hBW, -, -, hall⟩ := exists_isNormalAffineChart_isSncAt t hB hMo hSN hBoundaryContainsParameters hW hR.1 hR.2
  exact ⟨B, hBc, hRB, fun R' h => ⟨hBW h, hall R' h⟩⟩

theorem isOpenSubspace_setOf_isStrictNormalCrossingsPrincipal (hB : ChartAxioms Λ) (hMo : ModelProperties Λ) (hSN : ExistsBasicOpenIsSncAt Λ t) {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} (hBoundaryContainsParameters : BoundaryContainsParameters F t)
    {W : PointSpace Λ K} (hW : F.IsBlowupModel W) : IsOpenSubspace {R ∈ W | IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R} W := by
  refine ⟨fun R h => h.1, fun R hR => ?_⟩
  obtain ⟨hRW, hs, g, hg⟩ := hR
  obtain ⟨B, S, hBc, hRB, hBW, hSf, hgen, hall⟩ := exists_isNormalAffineChart_isSncAt t hB hMo hSN hBoundaryContainsParameters hW hRW hs
  obtain ⟨f, hfB, hfu, hf⟩ := exists_away_forall_eq_spanIn_singleton hB hBc hRB hSf hgen hg
  have hc := hB.away_chart hBc hfB hfu.2.1
  refine ⟨away B f, hc.1, by rw [hc.2]; exact ⟨hRB, hfu⟩, fun R' h => ?_⟩
  have h' := h
  rw [hc.2] at h'
  exact ⟨hBW h'.1, hall R' h'.1, g, hf R' h⟩

theorem isOpenSubspace_setOf_isLogRegular (hB : ChartAxioms Λ) (hMo : ModelProperties Λ) (hGN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.ExistsLogRegularNeighborhood Λ t) {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} (hBoundaryContainsParameters : BoundaryContainsParameters F t)
    {W : PointSpace Λ K} (hW : F.IsBlowupModel W)
    (hPS : ∀ R ∈ W, IsLogRegular (pullback F.X F.π) R → IsPrincipalAt (pullback F.X F.π) R ∨ IsSncAt (pullback F.X F.π) R) :
    IsOpenSubspace {R ∈ W | IsLogRegular (pullback F.X F.π) R} W := by
  refine ⟨fun R h => h.1, fun R hR => ?_⟩
  obtain ⟨B, hBc, hRB, hBW, hall⟩ := exists_isNormalAffineChart_isLogRegular t hB hMo hGN hBoundaryContainsParameters hW hR.1 hR.2 (hPS R hR.1 hR.2)
  exact ⟨B, hBc, hRB, fun R' h => ⟨hBW h, hall R' h⟩⟩

theorem isOpenSubspace_setOf_isLogRegularPrincipal (hB : ChartAxioms Λ) (hMo : ModelProperties Λ) (hGN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.ExistsLogRegularNeighborhood Λ t) {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} (hBoundaryContainsParameters : BoundaryContainsParameters F t)
    {W : PointSpace Λ K} (hW : F.IsBlowupModel W) : IsOpenSubspace {R ∈ W | IsLogRegularPrincipal (pullback F.X F.π) R} W := by
  refine ⟨fun R h => h.1, fun R hR => ?_⟩
  obtain ⟨hRW, hGP⟩ := hR
  obtain ⟨A, S, hA, hRA, hAW, hSf, hg⟩ := exists_chart_isGeneratedOn hMo hW hRW
  obtain ⟨s, hsA, hu, hall⟩ := hGN K _ A R S F.p F.p_prime F.p_nonunit hA hRA hSf hg
    (fun R' h => residueChar_mem_pullback hMo hW (hAW h)) (fun R' h i => algebraMap_mem_pullback_boundaryIdeal t hMo hBoundaryContainsParameters hW (hAW h) i) hGP.1 (Or.inl hGP.2)
  have hc := hB.away_chart hA hsA hu.2.1
  have hsub : spec (away A s) ⊆ spec A := by rw [hc.2]; exact fun R' h => h.1
  have hRB : R ∈ spec (away A s) := by rw [hc.2]; exact ⟨hRA, hu⟩
  obtain ⟨g, hgR⟩ := hGP.2
  obtain ⟨f, hfB, hfu, hf⟩ := exists_away_forall_eq_spanIn_singleton hB hc.1 hRB hSf (isGeneratedOn_away hB hA hsA hu.2.1 hg) hgR
  have hc' := hB.away_chart hc.1 hfB hfu.2.1
  refine ⟨away (away A s) f, hc'.1, by rw [hc'.2]; exact ⟨hRB, hfu⟩, fun R' h => ?_⟩
  have h' := h
  rw [hc'.2] at h'
  have hR'W : R' ∈ W := hAW (hsub h'.1)
  refine ⟨hR'W, ?_, g, hf R' h⟩
  by_cases h1 : (1 : K) ∈ pullback F.X F.π R'
  · exact isLogRegular_of_one_mem_pullback hB hMo hW hR'W h1
  · exact hall R' h'.1 h1

end

section
variable {Λ : Type u} [CommRing Λ] {n : ℕ} (t : Fin n → Λ)

theorem sncLocusOpen_of_existsBasicOpenIsSncAt (hB : ChartAxioms Λ) (hMo : ModelProperties Λ) (hSN : ExistsBasicOpenIsSncAt Λ t) : SncLocusOpen Λ t := by
  intro K _ _ _ j F hBoundaryContainsParameters W hW
  exact ⟨isOpenSubspace_setOf_isSncAt t hB hMo hSN hBoundaryContainsParameters hW, isOpenSubspace_setOf_isStrictNormalCrossingsPrincipal t hB hMo hSN hBoundaryContainsParameters hW⟩

theorem logRegularPrincipalLocusOpen_of_existsNeighborhood (hB : ChartAxioms Λ) (hMo : ModelProperties Λ) (hGN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.ExistsLogRegularNeighborhood Λ t) : LogRegularPrincipalLocusOpen Λ t := by
  intro K _ _ _ j F hBoundaryContainsParameters W hW
  exact isOpenSubspace_setOf_isLogRegularPrincipal t hB hMo hGN hBoundaryContainsParameters hW

theorem logRegularLocusOpen_of_existsBasicOpenIsSncAt (hB : ChartAxioms Λ) (hMo : ModelProperties Λ) (hSN : ExistsBasicOpenIsSncAt Λ t) (hGN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood.ExistsLogRegularNeighborhood Λ t) (hGI : LogRegularLocusHomogeneous Λ t) :
    LogRegularLocusOpen Λ t := by
  intro K _ _ _ j F hBoundaryContainsParameters W hW
  exact ⟨fun hPS => isOpenSubspace_setOf_isLogRegular t hB hMo hGN hBoundaryContainsParameters hW hPS, fun hPS => hGI K j F hBoundaryContainsParameters W hW hPS, isOpenSubspace_setOf_isSncAt t hB hMo hSN hBoundaryContainsParameters hW⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization

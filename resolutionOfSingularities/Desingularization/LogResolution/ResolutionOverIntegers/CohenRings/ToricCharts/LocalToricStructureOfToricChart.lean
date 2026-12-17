import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NormalizedBlowupGoodness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LocalToricStructure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.MonomialLatticeOfSnc
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization.LocalToricStrata
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood (ExistsToricChartAtPoint ExistsFacePrime IsLogRegularOfLogBlowupPoint)
universe u

section
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization.NormalizedBlowupChart
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {mt : ℕ} {t : Fin mt → k}

theorem isLogRegular_of_dominates_of_isPrincipalAt (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hLogRegBlowupPoint : IsLogRegularOfLogBlowupPoint k t)
    {X : PointSpace k K} {π₀ : IdealSheaf k K} {V : PointSpace k K} {J : IdealSheaf k K}
    (hX : IsNormalVariety X) (hπ₀ : IsCoherentIdeal X π₀) (hVv : IsNormalVariety V) (hVX : LiesOver V X)
    (hgood : ∀ R ∈ V, IsLogRegular (pullback X π₀) R) (hJ : IsCoherentIdeal V J) (hJm : ∀ R ∈ V, IsMonomialIdealAt (pullback X π₀) J R)
    {S R : Subalgebra k K} (hS : S ∈ normalizedBlowup V J) (hR : R ∈ V) (hSR : Dominates S R) (hpr : IsPrincipalAt (pullback X π₀) R) (hGS : IsGoodLogSetting X π₀ V) (htX : (∀ R ∈ X, ∀ i, algebraMap k K (t i) ∈ π₀ R)) :
    IsLogRegular (pullback X π₀) S := by
  classical
  obtain ⟨hNv, hNmod, -, -⟩ := hN.var hVv hJ
  obtain ⟨R₀, hR₀, hRR₀⟩ := hVX R hR
  have hptR : IsChartPoint R := by obtain ⟨A, hA, hRA, -⟩ := hV.pt hVv hR; exact ⟨A, hA, hRA⟩
  have hptS : IsChartPoint S := by obtain ⟨A, hA, hSA, -⟩ := hV.pt hNv hS; exact ⟨A, hA, hSA⟩
  obtain ⟨hlocR, -, -, hnoeth, -⟩ := hB.pt hptR
  obtain ⟨hlocS, -⟩ := hB.pt hptS
  have hXo : IsOpenSubspace X X := ⟨subset_rfl, fun R hR => hV.pt hX hR⟩
  have hπ₀R₀ : π₀ R₀ ⊆ R₀ := (hI.at_pt hXo hπ₀ hR₀).1
  have hpR : pullback X π₀ R = spanIn R (π₀ R₀) := hI.pull_at hX hR₀ hlocR hRR₀
  have hpS : pullback X π₀ S = spanIn S (π₀ R₀) := hI.pull_at hX hR₀ hlocS (dominates_trans hSR hRR₀)
  have h1 : pullback X π₀ R ⊆ R := by
    rw [hpR]; exact spanIn_subset_of_subset (fun x hx => hRR₀.1 (hπ₀R₀ hx))
  have h2 : ∀ f ∈ pullback X π₀ R, f ∈ pullback X π₀ S := by
    intro f hf; rw [hpR] at hf; rw [hpS]; exact spanIn_subset_spanIn_of_le hSR.1 _ hf
  have h3 : pullback X π₀ S ⊆ spanIn S (pullback X π₀ R) := by
    rw [hpS, hpR]; exact Submodule.span_mono Submodule.subset_span
  obtain ⟨T, hTsub, hTfin, hTspan⟩ :=
    hB.fin_span (A := R) (S := J R ∩ boundaryMonoid (pullback X π₀) R) hnoeth (fun x hx => hx.2.1)
  have hJT : J R = spanIn R T := (hJm R hR).trans hTspan.symm
  obtain ⟨s, hsT, -, hSs⟩ := (hN.at_pt hVv hJ hR hJT).1 ⟨hS, hSR.1⟩
  let C : LogCoordinates R (pullback X π₀ R) := (hgood R hR).some
  have hA : ∀ t : K, ∃ a : Fin C.r → ℤ, t ∈ T → a ∈ C.Q ∧ IsUnitIn R (t / Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.monomial C.e a) := by
    intro t
    by_cases ht : t ∈ T
    · obtain ⟨a, ha, hu⟩ := exists_isUnitIn_div_monomial C (hTsub ht).2
      exact ⟨a, fun _ => ⟨ha, hu⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose a ha using hA
  obtain ⟨n, f, hf⟩ := hTfin.fin_embedding
  let g : ℕ → K := fun i => if i = 0 then s else if h : i - 1 < n then f ⟨i - 1, h⟩ else s
  have hg0 : g 0 = s := by simp [g]
  have hgT : ∀ i, g i ∈ T := by
    intro i
    by_cases h0 : i = 0
    · simp [g, h0, hsT]
    · by_cases h : i - 1 < n
      · simp only [g, h0, h, if_false, dif_pos]; rw [← hf]; exact Set.mem_range_self _
      · simp [g, h0, h, hsT]
  have hTg : ∀ t ∈ T, ∃ i ∈ Set.Iic n, g i = t := by
    intro t ht
    rw [← hf] at ht
    obtain ⟨j, rfl⟩ := ht
    refine ⟨j.1 + 1, Set.mem_Iic.2 j.2, ?_⟩
    simp [g, j.2]
  have hblc := normalizedBlowupChart_eq C.e a hsT (fun t ht => (ha t ht).2) g n hg0 hgT hTg
  rw [hblc] at hSs
  obtain ⟨p, hp, hpn, hpX⟩ := hGS.2.2.2.2.2.1
  obtain ⟨A₀, hA₀, hRA₀, hA₀V⟩ := hV.pt hVv hR
  obtain ⟨S₀, hS₀f, hS₀A, _, hgen₀⟩ := isCoherentIdeal_pullback hI hV hGS A₀ hA₀ hA₀V
  exact hLogRegBlowupPoint K (pullback X π₀) A₀ R S p hp hpn hA₀ hRA₀ ⟨S₀, hS₀f, hS₀A, hgen₀⟩ (fun R' hR' => natCast_mem_pullback hGS hpX (hA₀V hR')) (fun R' hR' i => algebraMap_mem_pullback_of_isGoodLogSetting hGS htX (hA₀V hR') i)
    (fun R' hR' => hgood R' (hA₀V hR')) hptS h2 h3 hpr C (fun i => a (g i)) n
    (fun i => (ha (g i) (hgT i)).1) hSs

end

section
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.ToricChartGenerization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution
variable (k : Type u) [CommRing k] {mt : ℕ} {t : Fin mt → k}

theorem isGoodLogSetting_normalizedBlowup (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hLogRegBlowupPoint : IsLogRegularOfLogBlowupPoint k t) :
    ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (X : PointSpace k K) (π₀ : IdealSheaf k K) (V : PointSpace k K)
      (J : IdealSheaf k K), IsGoodLogSetting X π₀ V → (∀ R ∈ X, ∀ i, algebraMap k K (t i) ∈ π₀ R) → IsCoherentIdeal V J → (∀ R ∈ V, IsMonomialIdealAt (pullback X π₀) J R) →
      (∀ R ∈ V, (1 : K) ∈ J R ∨ IsPrincipalAt (pullback X π₀) R) → IsGoodLogSetting X π₀ (normalizedBlowup V J) := by
  intro K _ _ _ X π₀ V J hGS htX hJ hJm hcase
  obtain ⟨hX, hπ₀, hVv, hVX, hgood, hpX, hPS⟩ := id hGS
  obtain ⟨hNv, hNmod, -, -⟩ := hN.var hVv hJ
  have key : ∀ S ∈ normalizedBlowup V J, IsLogRegular (pullback X π₀) S ∧ (IsPrincipalAt (pullback X π₀) S ∨ IsSncAt (pullback X π₀) S) := by
    intro S hS
    obtain ⟨R, hR, hSR⟩ := hNmod.1 S hS
    rcases hcase R hR with h1 | hpr
    · have := eq_of_one_mem_of_dominates hB hV hI hN hVv hJ hR h1 hS hSR
      subst this
      exact ⟨hgood S hR, hPS S hR⟩
    · refine ⟨isLogRegular_of_dominates_of_isPrincipalAt hB hV hI hN hLogRegBlowupPoint hX hπ₀ hVv hVX hgood hJ hJm hS hR hSR hpr hGS htX, Or.inl ?_⟩
      obtain ⟨A, -, hSA, -⟩ := hV.pt hNv hS
      obtain ⟨B', -, hRB, -⟩ := hV.pt hVv hR
      exact isPrincipalAt_of_dominates hB hV hI hX hVX hR (hB.spec_iff.1 hSA).1 (hB.spec_iff.1 hRB).1 hSR hpr
  exact ⟨hX, hπ₀, hNv, NormalizedBlowupChart.liesOver_trans hNmod.1 hVX, fun S hS => (key S hS).1, hpX, fun S hS => (key S hS).2⟩

end

section
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization.localToricStructure_of_existsToricChartAtPoint (Λ : Type u) [CommRing Λ] {mt : ℕ} (t : Fin mt → Λ) (hB : ChartAxioms Λ) (hVr : VarietyProperties Λ) (hI : IdealSheafProperties Λ)
    (hK : KrullDomainProperty Λ) (hN : NormalizedBlowupProperties Λ) (hGC : ExistsToricChartAtPoint Λ t) (hFP : ExistsFacePrime Λ t) (hLogRegBlowupPoint : IsLogRegularOfLogBlowupPoint Λ t) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LocalToricStructure Λ t where
  ordF := fun K _ _ _ π ξ hp hc => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.ord_mul_div_on_boundaryMonoid (k := Λ) K π ξ hp hc
  fin := fun K _ _ _ X π₀ V h _ => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.components_finite hB hI hVr hK K X π₀ V h
  div := fun K _ _ _ X π₀ V h _ => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalToricChart.div_mem_iff_ord_le hI hVr hK K X π₀ V h
  gen := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization.LocalToricStrata.boundaryMonoid_generization_of_le hB hI hVr hGC hFP
  face := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization.LocalToricStrata.localToricStructure_face Λ hB hVr hI hGC hFP
  uniq := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization.LocalToricStrata.localToricStructure_stratum_unique Λ hB hVr hI hGC hK hFP
  strata := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization.LocalToricStrata.localToricStructure_strata_finite Λ hB hVr hI hGC
  snc := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization.LocalToricStrata.isSncAt_iff_monomialLattice_eq_top Λ hB hVr hI hGC hK hFP
  prim := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization.LocalToricStrata.exists_monomialLattice_apply_eq_one hB hI hVr hGC
  isGoodLogSetting_normalizedBlowup := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization.LocalToricStrata.isGoodLogSetting_normalizedBlowup Λ hB hVr hI hN hLogRegBlowupPoint

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogResolutionFromFiniteNormalization.LocalToricStrata

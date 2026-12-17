import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricLogChart
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ToricPrincipalization.StarIdealWeightedOrder
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.LogChartCombinatorics Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision
open Desingularization.LogResolution.BirationalAlgebra.LogCharts (laurentMonomial)
open Desingularization.LogResolution.BirationalAlgebra.ToricFans (IsFacetFunctional IsFace saturationClosure StarSubdivisionNormalFan)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts (LocalToricStructure)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.StarSubdivision (IsGoodLogSettingWithParameters HasToricLogCharts StarSubdivisionDescription algebraMap_mem_pull_of_spec_subset algebraMap_mem_pull_of_goodSet)
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {X : PointSpace k K} {π₀ : IdealSheaf k K}
  {T : EtaleChartStructure k} {V : PointSpace k K} {η : Subalgebra k K} {w : components V (pullback X π₀) η → ℚ} {m : ℕ} {t : Fin m → k}

theorem exists_threshold_isStarBlowupChart_on_chart (hB : ChartAxioms k) (hVar : VarietyProperties k) (hI : IdealSheafProperties k) (hL : LocalToricStructure k t) (hGC : HasToricLogCharts k t T) (hCG : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.ExistsLogCoordOfLogChart k T)
    (hMonomialEqUnitMulLogMonomial : MonomialEqUnitMulLogCoordMonomial k) (hCC : LogChartComponentsAreFacets k T) (hCF : LogChartFaceIsUnitFace k T) (hN : NormalizedBlowupProperties k) (hLogChartMonomialBlowupChart : LogChartMonomialBlowupChart k T)
    (hCS : LogChartSaturatedBaseChange k T) (hStarSubdivisionNormalFan : StarSubdivisionNormalFan) (hGoodLogSettingParams : IsGoodLogSettingWithParameters t X π₀ V) (hηV : η ∈ V) (hηS : IsStratum (pullback X π₀) η)
    (hw : ∀ ξ, 0 < w ξ) (hint : ∀ m ∈ boundaryMonoid (pullback X π₀) η, ∃ z : ℤ, weightedOrderSum V (pullback X π₀) η w m = z)
    (hcard : 2 ≤ (components V (pullback X π₀) η).ncard) {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ}
    {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}
    (hch : IsToricLogChart T (pullback X π₀) A e Q y W a₀) (hAV : spec A ⊆ V) {R₀ : Subalgebra k K} (hR₀A : R₀ ∈ spec A)
    (hR₀η : R₀ ≤ η) (hpt : ∀ a ∈ Q, IsUnitIn R₀ (laurentMonomial e a) → a = 0)
    (hU : ∀ R₁ ∈ spec A, ∀ ρ ∈ strata V (pullback X π₀), R₁ ≤ ρ → R₀ ≤ ρ) :
    ∃ n, 0 < n ∧ ∀ N, 0 < N → n ∣ N → ∀ R₂ ∈ spec A, R₂ ≤ η →
      components V (pullback X π₀) R₂ = components V (pullback X π₀) R₀ →
      ∀ R' ∈ normalizedBlowup V (starIdeal V (pullback X π₀) η w N), Dominates R' R₂ → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.IsStarBlowupChart X π₀ V η w N R₂ R' := by
  have hGS := hGoodLogSettingParams.1
  have hτ := hGoodLogSettingParams.2
  obtain ⟨D⟩ := StarIdealWeightedOrder.nonempty_logChartCombinatorialData hI hL hCG hMonomialEqUnitMulLogMonomial hCC hGS hτ hηV hw hint hcard hch hAV hR₀A hR₀η hpt
  obtain ⟨N₀, hN₀, cc, hcc, ψ₀, hψ, hPsiSpec⟩ := hStarSubdivisionNormalFan r Q (Fin D.n) D.φ D.wt hch.2.1 D.memQ D.pointed D.inj
    D.facet D.wnn D.two D.face D.integ
  refine ⟨N₀, hN₀, fun N hNpos hdvd R₂ hR₂A hR₂η hcomp R' hR'N hdom => ?_⟩
  obtain ⟨Γ, hΓfin, hΓ, hcov, hface⟩ := hPsiSpec N hNpos hdvd
  have hJ := isCoherentIdeal_starIdeal hB hVar hI hL hGC hCG hMonomialEqUnitMulLogMonomial hGoodLogSettingParams hηV hηS hw hcard N
  have hGen := StarIdealWeightedOrder.isGeneratedOn_starIdeal hI hL hCG hMonomialEqUnitMulLogMonomial hGS hτ hηV hηS hw hch hAV hR₀A hR₀η hU (N := N) (Γ := Γ)
    (fun g hg => ⟨(hΓ g hg).1, by rw [D.wsumE g (hΓ g hg).1]; exact (hΓ g hg).2⟩)
    (fun a ha h => hcov a ha (by rw [← D.wsumE a ha]; exact h))
  have hpt₂ := unitFace_eq_zero_of_components_subset hL hCC hGS hτ hch hAV hR₀A hR₂A hpt (fun x hx => by rw [hcomp]; exact hx)
  have hne : (components V (pullback X π₀) η).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨hgood, hmono, hrest⟩ := StarIdealWeightedOrder.isLogRegular_and_components_of_mem_normalizedBlowup hB hVar hI hL hCG hMonomialEqUnitMulLogMonomial hCC hCF hN hLogChartMonomialBlowupChart hCS hGS hτ hJ hch hAV hR₂A hR₂η
    (StarIdealWeightedOrder.one_notMem_pull_of_le hL hGS hτ (hAV hR₂A) hR₂η hne) hpt₂
    (D.ofCompsEq hcomp) hcc hψ hΓfin (fun g hg => (hΓ g hg).1) hGen hface hR'N hdom
  exact ⟨hgood, hmono, hrest⟩

theorem exists_threshold_isStarBlowupChart_of_components_eq (hB : ChartAxioms k) (hVar : VarietyProperties k) (hI : IdealSheafProperties k) (hL : LocalToricStructure k t) (hGC : HasToricLogCharts k t T)
    (hCG : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.ExistsLogCoordOfLogChart k T) (hMonomialEqUnitMulLogMonomial : MonomialEqUnitMulLogCoordMonomial k) (hCC : LogChartComponentsAreFacets k T) (hCF : LogChartFaceIsUnitFace k T) (hN : NormalizedBlowupProperties k)
    (hLogChartMonomialBlowupChart : LogChartMonomialBlowupChart k T) (hCS : LogChartSaturatedBaseChange k T) (hStarSubdivisionNormalFan : StarSubdivisionNormalFan) (hGoodLogSettingParams : IsGoodLogSettingWithParameters t X π₀ V) (hηV : η ∈ V)
    (hηS : IsStratum (pullback X π₀) η) (hw : ∀ ξ, 0 < w ξ)
    (hint : ∀ m ∈ boundaryMonoid (pullback X π₀) η, ∃ z : ℤ, weightedOrderSum V (pullback X π₀) η w m = z)
    (hcard : 2 ≤ (components V (pullback X π₀) η).ncard) (C : Set (Subalgebra k K)) :
    ∃ n, 0 < n ∧ ∀ N, 0 < N → n ∣ N → ∀ R, R ∈ V → R ≤ η → components V (pullback X π₀) R = C →
      ∀ R' ∈ normalizedBlowup V (starIdeal V (pullback X π₀) η w N), Dominates R' R → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.IsStarBlowupChart X π₀ V η w N R R' := by
  have hGS := hGoodLogSettingParams.1
  have hτ := hGoodLogSettingParams.2
  have hne : (components V (pullback X π₀) η).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hex : ∀ i : {R : Subalgebra k K // R ∈ V ∧ R ≤ η ∧ components V (pullback X π₀) R = C},
      ∃ (A : Subalgebra k K) (r c d : ℕ) (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K)
        (W : Fin d → K) (a₀ : Fin r → ℤ), IsToricLogChart T (pullback X π₀) A e Q y W a₀ ∧ spec A ⊆ V ∧ i.1 ∈ spec A ∧
        (∀ a ∈ Q, IsUnitIn i.1 (laurentMonomial e a) → a = 0) ∧
        (∀ R₁ ∈ spec A, ∀ ρ ∈ strata V (pullback X π₀), R₁ ≤ ρ → i.1 ≤ ρ) :=
    fun i => exists_isToricLogChart_at hB hVar hI hL hGC hGoodLogSettingParams i.2.1 (StarIdealWeightedOrder.one_notMem_pull_of_le hL hGS hτ i.2.1 i.2.2.1 hne)
  choose A r c d e Q y W a₀ hA using hex
  obtain ⟨s, hsfin, hcov⟩ := hVar.subcover (fun i => spec (A i)) hGS.2.2.1
    (fun i => isOpenSubspace_spec (hA i).1.1 (hA i).2.1)
  obtain ⟨n, hn, hP⟩ := exists_pos_forall_dvd_of_finite (fun i N => ∀ R₂ ∈ spec (A i), R₂ ≤ η →
      components V (pullback X π₀) R₂ = components V (pullback X π₀) i.1 →
      ∀ R' ∈ normalizedBlowup V (starIdeal V (pullback X π₀) η w N), Dominates R' R₂ → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.IsStarBlowupChart X π₀ V η w N R₂ R') s hsfin
    (fun i _ => exists_threshold_isStarBlowupChart_on_chart hB hVar hI hL hGC hCG hMonomialEqUnitMulLogMonomial hCC hCF hN hLogChartMonomialBlowupChart hCS hStarSubdivisionNormalFan hGoodLogSettingParams hηV hηS hw hint hcard
      (hA i).1 (hA i).2.1 (hA i).2.2.1 i.2.2.1 (hA i).2.2.2.1 (hA i).2.2.2.2)
  refine ⟨n, hn, fun N hNpos hdvd R hRV hRη hRC R' hR'N hdom => ?_⟩
  have hRi : R ∈ ⋃ i, spec (A i) := Set.mem_iUnion.mpr ⟨⟨R, hRV, hRη, hRC⟩, (hA _).2.2.1⟩
  rw [hcov] at hRi
  obtain ⟨i, hi, hRAi⟩ := Set.mem_iUnion₂.mp hRi
  exact hP i hi N hNpos hdvd R hRAi hRη (hRC.trans i.2.2.2.symm) R' hR'N hdom
end

theorem starSubdivisionDescription_of_starSubdivisionNormalFan (k : Type u) [CommRing k] {m : ℕ} (t : Fin m → k) (T : EtaleChartStructure k) (hB : ChartAxioms k) (hVar : VarietyProperties k) (hI : IdealSheafProperties k) (hL : LocalToricStructure k t)
    (hGC : HasToricLogCharts k t T) (hCG : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.ExistsLogCoordOfLogChart k T) (hMonomialEqUnitMulLogMonomial : MonomialEqUnitMulLogCoordMonomial k) (hCC : LogChartComponentsAreFacets k T) (hCF : LogChartFaceIsUnitFace k T)
    (hN : NormalizedBlowupProperties k) (hLogChartMonomialBlowupChart : LogChartMonomialBlowupChart k T) (hCS : LogChartSaturatedBaseChange k T) (hStarSubdivisionNormalFan : StarSubdivisionNormalFan) : StarSubdivisionDescription k t := by
  intro K _ _ _ X π₀ V hGoodLogSettingParams η hηV hηS w hw hint hcard
  have hGS := hGoodLogSettingParams.1
  have hτ := hGoodLogSettingParams.2
  have hsub := pullback_subset_of_isGoodLogSetting hGS
  have hcls : ((fun R => components V (pullback X π₀) R) '' {R | R ∈ V ∧ R ≤ η}).Finite := by
    apply ((hL.strata K X π₀ V hGS hτ).image (fun R => components V (pullback X π₀) R)).subset
    rintro C ⟨R, ⟨hRV, -⟩, rfl⟩
    obtain ⟨ρ, hρV, hRρ, hρS, -, hρc⟩ := hL.face K X π₀ V hGS hτ R hRV 1 (one_mem_boundaryMonoid (hsub _))
    refine ⟨ρ, ⟨hρV, hρS⟩, ?_⟩
    ext ξ
    constructor
    · intro hξ; exact ⟨hξ.1, hRρ.trans hξ.2.1, hξ.2.2⟩
    · intro hξ; exact ⟨hξ.1, (hρc ξ hξ).mpr (ord_one hL hGS hτ hξ.1 hξ.2.2), hξ.2.2⟩
  obtain ⟨N₀, hN₀, hP⟩ := exists_pos_forall_dvd_of_finite (fun C N => ∀ R, R ∈ V → R ≤ η → components V (pullback X π₀) R = C →
      ∀ R' ∈ normalizedBlowup V (starIdeal V (pullback X π₀) η w N), Dominates R' R → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.IsStarBlowupChart X π₀ V η w N R R') _ hcls
    (fun C _ => exists_threshold_isStarBlowupChart_of_components_eq hB hVar hI hL hGC hCG hMonomialEqUnitMulLogMonomial hCC hCF hN hLogChartMonomialBlowupChart hCS hStarSubdivisionNormalFan hGoodLogSettingParams hηV hηS hw hint hcard C)
  refine ⟨N₀, hN₀, fun N hNpos hdvd => ⟨isCoherentIdeal_starIdeal hB hVar hI hL hGC hCG hMonomialEqUnitMulLogMonomial hGoodLogSettingParams hηV hηS hw hcard N,
    fun R _ => isMonomialIdealAt_starIdeal V (pullback X π₀) η w N R, fun R hRV hRη R' hR'N hdom => ?_⟩⟩
  exact hP _ ⟨R, ⟨hRV, hRη⟩, rfl⟩ N hNpos hdvd R hRV hRη rfl R' hR'N hdom

theorem starSubdivisionDescription_of_etaleChartStructure (k : Type u) [CommRing k] {m : ℕ} (t : Fin m → k) (T : EtaleChartStructure k) (hB : ChartAxioms k) (hVar : VarietyProperties k) (hI : IdealSheafProperties k)
    (hL : LocalToricStructure k t) (hN : NormalizedBlowupProperties k) (hGC : HasToricLogCharts k t T) (hCG : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.ExistsLogCoordOfLogChart k T) (hCC : LogChartComponentsAreFacets k T)
    (hCF : LogChartFaceIsUnitFace k T) (hLogChartMonomialBlowupChart : LogChartMonomialBlowupChart k T) (hCS : LogChartSaturatedBaseChange k T) : StarSubdivisionDescription k t :=
  starSubdivisionDescription_of_starSubdivisionNormalFan k t T hB hVar hI hL hGC hCG (monomialEqUnitMulLogCoordMonomial k) hCC hCF hN hLogChartMonomialBlowupChart hCS
    (Desingularization.LogResolution.BirationalAlgebra.ToricFans.starSubdivisionNormalFan_of_farkasLemma Desingularization.CommutativeAlgebraAndCones.RationalCones.farkasLemma)

theorem starSubdivisionDescription_of_localToricStructure (k : Type u) [CommRing k] {m : ℕ} (t : Fin m → k) (T : EtaleChartStructure k) (hB : ChartAxioms k) (hVar : VarietyProperties k)
    (hI : IdealSheafProperties k) (hL : LocalToricStructure k t) (hN : NormalizedBlowupProperties k) (hGC : HasToricLogCharts k t T) (hCG : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.ExistsLogCoordOfLogChart k T)
    (hCC : LogChartComponentsAreFacets k T) (hCF : LogChartFaceIsUnitFace k T) (hLogChartMonomialBlowupChart : LogChartMonomialBlowupChart k T) (hCS : LogChartSaturatedBaseChange k T) : StarSubdivisionDescription k t :=
  starSubdivisionDescription_of_etaleChartStructure k t T hB hVar hI hL hN hGC hCG hCC hCF hLogChartMonomialBlowupChart hCS

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ToricPrincipalization.StarIdealWeightedOrder

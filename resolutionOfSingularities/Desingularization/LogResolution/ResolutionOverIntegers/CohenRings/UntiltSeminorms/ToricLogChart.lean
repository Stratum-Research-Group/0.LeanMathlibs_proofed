import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.NormalizedBlowupLogRegular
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

theorem exists_isToricLogChart_at (hB : ChartAxioms k) (hVar : VarietyProperties k) (hI : IdealSheafProperties k) (hL : LocalToricStructure k t) (hGC : HasToricLogCharts k t T)
    (hGoodLogSettingParams : IsGoodLogSettingWithParameters t X π₀ V) {R : Subalgebra k K} (hR : R ∈ V) (h1 : (1 : K) ∉ pullback X π₀ R) :
    ∃ (A : Subalgebra k K) (r c d : ℕ) (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K)
      (W : Fin d → K) (a₀ : Fin r → ℤ), IsToricLogChart T (pullback X π₀) A e Q y W a₀ ∧ spec A ⊆ V ∧ R ∈ spec A ∧
      (∀ a ∈ Q, IsUnitIn R (laurentMonomial e a) → a = 0) ∧
      (∀ R₁ ∈ spec A, ∀ ρ ∈ strata V (pullback X π₀), R₁ ≤ ρ → R ≤ ρ) := by
  have hGS := hGoodLogSettingParams.1
  have hτ := hGoodLogSettingParams.2
  have hVv := hGS.2.2.1
  have hFfin : {ρ | ρ ∈ strata V (pullback X π₀) ∧ ¬ R ≤ ρ}.Finite :=
    (hL.strata K X π₀ V hGS hτ).subset fun ρ hρ => hρ.1
  have hUo := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.isOpenSubspace_setOf_not_le hI hVar hVv _ hFfin fun ρ hρ =>
    ⟨hρ.1.1, fun h => hρ.2 (h ▸ le_top)⟩
  obtain ⟨A₁, hA₁, hRA₁, hA₁U⟩ := hUo.2 R ⟨hR, fun ρ hρ h => hρ.2 h⟩
  have hA₁V : spec A₁ ⊆ V := fun x hx => (hA₁U hx).1
  obtain ⟨S, hSfin, hSA, -, hS⟩ := isCoherentIdeal_pullback hI hGS A₁ hA₁ hA₁V
  set C := Classical.choice (hGS.2.2.2.2.1 R hR)
  obtain ⟨s, hsA, hsu, d₀, W₀, a₀, hch⟩ := hGC K (pullback X π₀) A₁ R hA₁ hRA₁ ⟨S, hSfin, hSA, hS⟩ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.exists_prime_mem_pullback_of_spec_subset hGS hA₁V) (algebraMap_mem_pull_of_spec_subset hGoodLogSettingParams hA₁V) (hGS.2.2.2.2.2.2 R hR) h1 C
  have hsp := (hB.away_chart hA₁ hsA hsu.2.1).2
  have hRA : R ∈ spec (away A₁ s) := by rw [hsp]; exact ⟨hRA₁, hsu⟩
  have hAsub : spec (away A₁ s) ⊆ spec A₁ := by rw [hsp]; exact fun x hx => hx.1
  refine ⟨away A₁ s, C.r, C.c, d₀, C.e, C.Q, C.y, W₀, a₀, hch, hAsub.trans hA₁V, hRA, ?_, ?_⟩
  · intro a ha hu
    by_contra h0
    exact (laurentMonomial_mem_nonUnitsIn_of_ne_zero C ha h0).2 hu
  · intro R₁ hR₁ ρ hρ hle
    by_contra hn
    exact (hA₁U (hAsub hR₁)).2 ρ ⟨hρ, hn⟩ hle

theorem isCoherentIdeal_starIdeal (hB : ChartAxioms k) (hVar : VarietyProperties k) (hI : IdealSheafProperties k) (hL : LocalToricStructure k t) (hGC : HasToricLogCharts k t T)
    (hCG : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.ExistsLogCoordOfLogChart k T) (hMonomialEqUnitMulLogMonomial : MonomialEqUnitMulLogCoordMonomial k) (hGoodLogSettingParams : IsGoodLogSettingWithParameters t X π₀ V) (hηV : η ∈ V)
    (hηS : IsStratum (pullback X π₀) η) (hw : ∀ ξ, 0 < w ξ) (hcard : 2 ≤ (components V (pullback X π₀) η).ncard) (N : ℕ) :
    IsCoherentIdeal V (starIdeal V (pullback X π₀) η w N) := by
  have hGS := hGoodLogSettingParams.1
  have hτ := hGoodLogSettingParams.2
  have hVv := hGS.2.2.1
  have hsub := pullback_subset_of_isGoodLogSetting hGS
  apply hI.loc
  intro R hR
  by_cases hRη : R ≤ η
  swap
  · obtain ⟨A, hA, hRA, hAsub⟩ := (hI.closure hVv hηV (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.ne_top_of_two_le_ncard_components hcard)).2.2 R ⟨hR, hRη⟩
    refine ⟨A, {1}, hA, hRA, ⟨Set.singleton_subset_iff.mpr A.one_mem, fun R₁ hR₁ => ?_⟩, 1, rfl, one_ne_zero⟩
    rw [starIdeal_of_not_le (hsub _) (hAsub hR₁).2, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.spanIn_one]
  have hFfin : {ρ | ρ ∈ strata V (pullback X π₀) ∧ ¬ R ≤ ρ}.Finite :=
    (hL.strata K X π₀ V hGS hτ).subset fun ρ hρ => hρ.1
  have hUo := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.isOpenSubspace_setOf_not_le hI hVar hVv _ hFfin fun ρ hρ =>
    ⟨hρ.1.1, fun h => hρ.2 (h ▸ le_top)⟩
  obtain ⟨A₁, hA₁, hRA₁, hA₁U⟩ := hUo.2 R ⟨hR, fun ρ hρ h => hρ.2 h⟩
  have hA₁V : spec A₁ ⊆ V := fun x hx => (hA₁U hx).1
  obtain ⟨S, hSfin, hSA, -, hS⟩ := isCoherentIdeal_pullback hI hGS A₁ hA₁ hA₁V
  have hne : (components V (pullback X π₀) η).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨s, hsA, hsu, d₀, W₀, a₀, hch⟩ :=
    hGC K (pullback X π₀) A₁ R hA₁ hRA₁ ⟨S, hSfin, hSA, hS⟩ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.exists_prime_mem_pullback_of_spec_subset hGS hA₁V) (algebraMap_mem_pull_of_spec_subset hGoodLogSettingParams hA₁V) (hGS.2.2.2.2.2.2 R hR) (StarIdealWeightedOrder.one_notMem_pull_of_le hL hGS hτ hR hRη hne)
      (Classical.choice (hGS.2.2.2.2.1 R hR))
  set C := Classical.choice (hGS.2.2.2.2.1 R hR)
  have hsp := (hB.away_chart hA₁ hsA hsu.2.1).2
  have hRA : R ∈ spec (away A₁ s) := by rw [hsp]; exact ⟨hRA₁, hsu⟩
  have hAsub : spec (away A₁ s) ⊆ spec A₁ := by rw [hsp]; exact fun x hx => hx.1
  have hAV := hAsub.trans hA₁V
  have hU : ∀ R₁ ∈ spec (away A₁ s), ∀ ρ ∈ strata V (pullback X π₀), R₁ ≤ ρ → R ≤ ρ := by
    intro R₁ hR₁ ρ hρ hle
    by_contra hn
    exact (hA₁U (hAsub hR₁)).2 ρ ⟨hρ, hn⟩ hle
  have hWeightMonomialsSubAway : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.weightAtLeastMonomials V (pullback X π₀) η w N C.e C.Q ⊆ away A₁ s := by
    rintro x ⟨a, ha, rfl, -⟩; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.laurentMonomial_mem_of_isToricLogChart hch ha
  obtain ⟨T₀, hT0Subset, hTfin, hTspan⟩ := hB.fin_span (hB.chart hch.1).1 hWeightMonomialsSubAway
  have hEsub : ∀ R₁ ∈ spec (away A₁ s), Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.weightAtLeastMonomials V (pullback X π₀) η w N C.e C.Q ⊆ spanIn R₁ T₀ := by
    intro R₁ hR₁ x hx
    have : x ∈ spanIn (away A₁ s) T₀ := by rw [hTspan]; exact Submodule.subset_span hx
    exact spanIn_subset_spanIn_of_le (le_of_mem_spec hR₁) T₀ this
  obtain ⟨a₁, ha₁, hpos₁⟩ := StarIdealWeightedOrder.exists_weightedOrderSum_laurentMonomial_pos hB hVar hL hI hCG hMonomialEqUnitMulLogMonomial hGS hτ hηV hw hch hRA hR hRη hne
  obtain ⟨n₁, hn₁⟩ := StarIdealWeightedOrder.exists_natCast_le_weightedOrderSum_nsmul hL hI hGS hτ hηV hR hRη (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.laurentMonomial_mem_boundaryMonoid hch hRA (hsub _) ha₁) hpos₁ N
  have hE₁ : laurentMonomial C.e (n₁ • a₁) ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.weightAtLeastMonomials V (pullback X π₀) η w N C.e C.Q :=
    ⟨n₁ • a₁, AddSubmonoid.nsmul_mem _ ha₁ n₁, rfl, hn₁⟩
  have hTne : ∃ f ∈ T₀, f ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hbot : Submodule.span (away A₁ s) T₀ = ⊥ := Submodule.span_eq_bot.mpr hcon
    have hmem : laurentMonomial C.e (n₁ • a₁) ∈ spanIn (away A₁ s) T₀ := by
      rw [hTspan]; exact Submodule.subset_span hE₁
    change laurentMonomial C.e (n₁ • a₁) ∈ Submodule.span (away A₁ s) T₀ at hmem
    rw [hbot, Submodule.mem_bot] at hmem
    exact Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_ne_zero _ _ hmem
  refine ⟨away A₁ s, T₀, hch.1, hRA, ⟨hT0Subset.trans hWeightMonomialsSubAway, fun R₁ hR₁ => ?_⟩, hTne⟩
  by_cases h : R₁ ≤ η
  · rw [StarIdealWeightedOrder.starIdeal_eq_spanIn_weightAtLeastMonomials hL hCG hMonomialEqUnitMulLogMonomial hGS hτ hch hR₁ h N]
    apply Set.Subset.antisymm
    · exact Submodule.span_le.mpr (hEsub R₁ hR₁)
    · exact Submodule.span_mono hT0Subset
  · rw [starIdeal_of_not_le (hsub _) h]
    apply Set.Subset.antisymm
    · obtain ⟨a, ha, hua, hpos⟩ := StarIdealWeightedOrder.exists_isUnitIn_weightedOrderSum_pos_of_not_le hL hI hCG hMonomialEqUnitMulLogMonomial hGS hτ hηV hηS hw hch hAV hRA hRη hU hR₁ h
      obtain ⟨n, hn⟩ := StarIdealWeightedOrder.exists_natCast_le_weightedOrderSum_nsmul hL hI hGS hτ hηV hR hRη (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.laurentMonomial_mem_boundaryMonoid hch hRA (hsub _) ha) hpos N
      have hE : laurentMonomial C.e (n • a) ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.weightAtLeastMonomials V (pullback X π₀) η w N C.e C.Q :=
        ⟨n • a, AddSubmonoid.nsmul_mem _ ha n, rfl, hn⟩
      have hu : IsUnitIn R₁ (laurentMonomial C.e (n • a)) := by rw [Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_nsmul]; exact isUnitIn_pow hua n
      exact subset_spanIn_of_isUnitIn_mem (hEsub R₁ hR₁ hE) hu
    · exact spanIn_subset_self ((hT0Subset.trans hWeightMonomialsSubAway).trans (le_of_mem_spec hR₁))
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ToricPrincipalization.StarIdealWeightedOrder

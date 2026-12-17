import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.LogChartCombinatorialData
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ToricPrincipalization.StarIdealWeightedOrder
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.LogChartCombinatorics Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision
open Desingularization.LogResolution.BirationalAlgebra.LogCharts (laurentMonomial)
open Desingularization.LogResolution.BirationalAlgebra.ToricFans (IsFacetFunctional IsFace saturationClosure StarSubdivisionNormalFan)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts (LocalToricStructure)
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {X : PointSpace k K} {π₀ : IdealSheaf k K} {T : EtaleChartStructure k}
  {V : PointSpace k K} {η : Subalgebra k K} {w : components V (pullback X π₀) η → ℚ} {A : Subalgebra k K}
  {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K}
  {a₀ : Fin r → ℤ} {mt : ℕ} {τ : Fin mt → k}

theorem isLogRegular_and_components_of_mem_normalizedBlowup (hB : ChartAxioms k) (hVar : VarietyProperties k) (hI : IdealSheafProperties k) (hL : LocalToricStructure k τ) (hCG : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.ExistsLogCoordOfLogChart k T) (hMonomialEqUnitMulLogMonomial : MonomialEqUnitMulLogCoordMonomial k)
    (hCC : LogChartComponentsAreFacets k T) (hCF : LogChartFaceIsUnitFace k T) (hN : NormalizedBlowupProperties k) (hLogChartMonomialBlowupChart : LogChartMonomialBlowupChart k T) (hCS : LogChartSaturatedBaseChange k T)
    (hGS : IsGoodLogSetting X π₀ V) (hτ : ∀ R ∈ X, ∀ i, algebraMap k K (τ i) ∈ π₀ R) {J : IdealSheaf k K} (hJ : IsCoherentIdeal V J)
    (hch : IsToricLogChart T (pullback X π₀) A e Q y W a₀) (hAV : spec A ⊆ V) {R : Subalgebra k K} (hRA : R ∈ spec A)
    (hRη : R ≤ η) (h1R : (1 : K) ∉ pullback X π₀ R) (hpt : ∀ a ∈ Q, IsUnitIn R (laurentMonomial e a) → a = 0) (D : LogChartCombinatorialData V (pullback X π₀) η w e Q R)
    {cc : ℕ} (hc : 0 < cc) {ψ₀ : (Fin r → ℤ) →+ ℤ} (hψ : ∀ a, (cc : ℚ) * ψ₀ a = ∑ i, D.wt i * (D.φ i a : ℚ))
    {Γ : Set (Fin r → ℤ)} (hΓfin : Γ.Finite) (hΓQ : Γ ⊆ Q) (hGen : IsGeneratedOn A J (laurentMonomial e '' Γ))
    (hface : ∀ j ∈ Γ, ∀ F' : Set (Fin r → ℤ), IsFace (saturationClosure Q Γ j) F' → (∀ a ∈ Q, a ∈ F' → a = 0) →
      ∃ S' : Set (Fin D.n), ¬ {i | 0 < D.wt i} ⊆ S' ∧ (∃ b ∈ Q, ∀ i, D.φ i b = 0 ↔ i ∈ S') ∧
        (∀ i ∈ S', D.φ i j = 0) ∧ (∃ a ∈ saturationClosure Q Γ j, (∀ i ∈ S', D.φ i a = 0) ∧ 0 < ψ₀ a) ∧
        IsFacetFunctional (saturationClosure Q Γ j) ψ₀ ∧ (∀ a ∈ F', ψ₀ a = 0) ∧
        (∀ i ∈ S', IsFacetFunctional (saturationClosure Q Γ j) (D.φ i) ∧ ∀ a ∈ F', D.φ i a = 0) ∧
        (∀ ψ, IsFacetFunctional (saturationClosure Q Γ j) ψ → (∀ a ∈ F', ψ a = 0) → ψ = ψ₀ ∨ ∃ i ∈ S', ψ = D.φ i) ∧
        ∀ ψ, IsFacetFunctional (saturationClosure Q Γ j) ψ → (∀ a ∈ saturationClosure Q Γ j, (∀ i ∈ S', D.φ i a = 0) → ψ a = 0) →
          ∃ i ∈ S', ψ = D.φ i)
    {R' : Subalgebra k K} (hR'N : R' ∈ normalizedBlowup V J) (hdom : Dominates R' R) :
    IsLogRegular (pullback X π₀) R' ∧ (∀ m' ∈ boundaryMonoid (pullback X π₀) R', ∃ m₁ ∈ boundaryMonoid (pullback X π₀) R, ∃ m₂ ∈ boundaryMonoid (pullback X π₀) R,
        IsUnitIn R' (m' * m₂ / m₁)) ∧
      ∃ ρ ∈ V, R ≤ ρ ∧ R' ≤ ρ ∧ ¬ ρ ≤ η ∧ IsStratum (pullback X π₀) ρ ∧
        ¬ (components V (pullback X π₀) η ⊆ components V (pullback X π₀) ρ) ∧
        ∃ (ξ' : Subalgebra k K) (c : ℕ), 0 < c ∧ ξ' ∉ V ∧
          components (normalizedBlowup V J) (pullback X π₀) R' = insert ξ' (components V (pullback X π₀) ρ) ∧
          ∀ m ∈ boundaryMonoid (pullback X π₀) R, (c : ℚ) * (ord (pullback X π₀) ξ' m : ℚ) = weightedOrderSum V (pullback X π₀) η w m := by
  have hVv := hGS.2.2.1
  have hNv := (hN.var hVv hJ).1
  have hAR : A ≤ R := le_of_mem_spec hRA
  have hAR' : A ≤ R' := hAR.trans hdom.1
  obtain ⟨s, ⟨j, hj, rfl⟩, -, hR'B⟩ := (hN.charts hVv hAV hGen).mp ⟨hR'N, hAR'⟩
  obtain ⟨M, hMs, hQM, hspecN, -, hchB⟩ := exists_isToricLogChart_normalizedBlowupChart hB hI hN hLogChartMonomialBlowupChart hCS hGS hch hAV hGen hΓfin hΓQ hj
  have hMm : ∀ a, a ∈ M ↔ a ∈ saturationClosure Q Γ j := fun a => by rw [← hMs]; rfl
  have hBR' := le_of_mem_spec hR'B
  have hmB : ∀ a ∈ M, laurentMonomial e a ∈ normalizedBlowupChart A (laurentMonomial e '' Γ) (laurentMonomial e j) := fun a ha => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.laurentMonomial_mem_of_isToricLogChart hchB ha
  let F' : Set (Fin r → ℤ) := {a | a ∈ saturationClosure Q Γ j ∧ IsUnitIn R' (laurentMonomial e a)}
  have hF'face : IsFace (saturationClosure Q Γ j) F' := by
    refine ⟨fun a ha => ha.1, ⟨(hMm 0).mp M.zero_mem, by rw [Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_zero]; exact NormalAffineChart.isUnitIn_one R'⟩, ?_, ?_⟩
    · rintro a ⟨ha, hua⟩ b ⟨hb, hub⟩
      refine ⟨(hMm _).mp (M.add_mem ((hMm a).mpr ha) ((hMm b).mpr hb)), ?_⟩
      rw [Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_add]; exact NormalAffineChart.IsUnitIn.mul hua hub
    · rintro a ha b hb ⟨-, hab⟩
      rw [Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_add] at hab
      exact ⟨ha, NormalAffineChart.IsUnitIn.of_mul_left hab (hBR' (hmB a ((hMm a).mpr ha))) (hBR' (hmB b ((hMm b).mpr hb)))⟩
  have hF'Q : ∀ a ∈ Q, a ∈ F' → a = 0 := by
    rintro a ha ⟨-, hu⟩
    apply hpt a ha
    by_contra hn
    exact (hdom.2 ⟨hAR (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.laurentMonomial_mem_of_isToricLogChart hch ha), hn⟩).2 hu
  obtain ⟨S', hS1, -, hS3, -, hS5, hFaceOfUnit, hS7, hS8, hS9⟩ := hface j hj F' hF'face hF'Q
  let G : AddSubmonoid (Fin r → ℤ) :=
    { carrier := {a | a ∈ M ∧ ∀ i ∈ S', D.φ i a = 0}
      add_mem' := fun {a b} ha hb => ⟨M.add_mem ha.1 hb.1, fun i hi => by
        rw [map_add, ha.2 i hi, hb.2 i hi, add_zero]⟩
      zero_mem' := ⟨M.zero_mem, fun i _ => map_zero _⟩ }
  have hFaceLeMonoid : G ≤ M := fun a ha => ha.1
  have hφnn : ∀ i ∈ S', ∀ a ∈ M, 0 ≤ D.φ i a := fun i hi a ha => (hS7 i hi).1.1 a ((hMm a).mp ha)
  have hGface : ∀ a ∈ M, ∀ b ∈ M, a + b ∈ G → a ∈ G := by
    intro a ha b hb hab
    refine ⟨ha, fun i hi => ?_⟩
    have h0 := hab.2 i hi
    rw [map_add] at h0
    have := hφnn i hi a ha
    have := hφnn i hi b hb
    omega
  have hF'G : ∀ a ∈ M, IsUnitIn R' (laurentMonomial e a) → a ∈ G := fun a ha hu =>
    ⟨ha, fun i hi => (hS7 i hi).2 a ⟨(hMm a).mp ha, hu⟩⟩
  obtain ⟨R'', hR''B, hR'R'', hR''G⟩ :=
    hCF K (pullback X π₀) _ r c d e M G y W a₀ hchB hFaceLeMonoid hGface R' hR'B hF'G
  have hjM : j ∈ M := hQM (hΓQ hj)
  have huj'' : IsUnitIn R'' (laurentMonomial e j) := (hR''G j hjM).mpr ⟨hjM, hS3⟩
  have hAR'' : A ≤ R'' := hAR'.trans hR'R''
  obtain ⟨hR''V, -⟩ := mem_spec_of_mem_normalizedBlowup_of_isUnitIn hB hVar hN hVv hJ hAV hGen hj (hspecN hR''B) hAR'' huj''
  have hRR'' : R ≤ R'' := hdom.1.trans hR'R''
  obtain ⟨ρ, hρV, hR''ρ, hρS, -, hρc⟩ := hL.face K X π₀ V hGS hτ R'' hR''V 1 (one_mem_boundaryMonoid (pullback_subset_of_isGoodLogSetting hGS _))
  have hcρ : components V (pullback X π₀) ρ = components V (pullback X π₀) R'' := by
    ext ξ
    constructor
    · intro hξ; exact ⟨hξ.1, hR''ρ.trans hξ.2.1, hξ.2.2⟩
    · intro hξ; exact ⟨hξ.1, (hρc ξ hξ).mpr (ord_one hL hGS hτ hξ.1 hξ.2.2), hξ.2.2⟩
  have hcompN : ∀ ξ ∈ components V (pullback X π₀) R'', ξ ∈ normalizedBlowup V J := fun ξ hξ =>
    (mem_normalizedBlowup_of_isUnitIn hB hVar hN hVv hJ hAV hGen hj hξ.1 (hAR''.trans hξ.2.1) (NormalAffineChart.IsUnitIn.mono hξ.2.1 huj'')).1
  obtain ⟨c1, c2, -, -⟩ := hCC K (pullback X π₀) (normalizedBlowup V J) _ r c d e M y W a₀ hNv hchB hspecN R'' hR''B
  obtain ⟨d1, d2, d3, -⟩ := hCC K (pullback X π₀) (normalizedBlowup V J) _ r c d e M y W a₀ hNv hchB hspecN R' hR'B
  have hfacM : ∀ ψ, IsFacetFunctional (M : Set (Fin r → ℤ)) ψ ↔ IsFacetFunctional (saturationClosure Q Γ j) ψ := fun ψ => by rw [hMs]
  have hidx : ∀ ξ ∈ components V (pullback X π₀) R, ∀ i, (∀ a, ord (pullback X π₀) ξ (laurentMonomial e a) = D.φ i a) → D.f i = ξ := by
    intro ξ hξ i hi
    obtain ⟨i₀, rfl⟩ := D.surj ξ hξ
    have : D.φ i₀ = D.φ i := AddMonoidHom.ext fun a => by rw [← D.ordE, hi]
    rw [D.inj this]
  have hsub1 : ∀ ξ ∈ components V (pullback X π₀) R'', ∃ i ∈ S', D.f i = ξ := by
    intro ξ hξ
    obtain ⟨ψ, hψf, hψu, hψo⟩ := c1 ξ ⟨hcompN ξ hξ, hξ.2.1, hξ.2.2⟩
    obtain ⟨i, hi, rfl⟩ := hS9 ψ ((hfacM ψ).mp hψf) (fun a ha h0 =>
      hψu a ((hMm a).mpr ha) ((hR''G a ((hMm a).mpr ha)).mpr ⟨(hMm a).mpr ha, h0⟩))
    exact ⟨i, hi, hidx ξ ⟨hξ.1, hRR''.trans hξ.2.1, hξ.2.2⟩ i hψo⟩
  have hsub2 : ∀ i ∈ S', D.f i ∈ components V (pullback X π₀) R'' := by
    intro i hi
    obtain ⟨ξ, hξ, hξo⟩ := c2 (D.φ i) ((hfacM _).mpr (hS7 i hi).1)
      (fun a ha hu => ((hR''G a ha).mp hu).2 i hi)
    obtain ⟨hξV, -⟩ := mem_spec_of_mem_normalizedBlowup_of_isUnitIn hB hVar hN hVv hJ hAV hGen hj hξ.1 (hAR''.trans hξ.2.1)
      (NormalAffineChart.IsUnitIn.mono hξ.2.1 huj'')
    rw [hidx ξ ⟨hξV, hRR''.trans hξ.2.1, hξ.2.2⟩ i hξo]
    exact ⟨hξV, hξ.2.1, hξ.2.2⟩
  obtain ⟨ξ', hξ'c, hξ'o⟩ := d2 ψ₀ ((hfacM _).mpr hS5) (fun a ha hu => hFaceOfUnit a ⟨(hMm a).mp ha, hu⟩)
  have hnsub : ¬ (components V (pullback X π₀) η ⊆ components V (pullback X π₀) ρ) := by
    intro hsub
    obtain ⟨i, hipos, hiS⟩ := Set.not_subset.mp hS1
    have hfi := hsub ((D.wpos i).mp hipos)
    rw [hcρ] at hfi
    obtain ⟨i', hi', heq⟩ := hsub1 _ hfi
    have : i' = i := D.inj (AddMonoidHom.ext fun a => by rw [← D.ordE, ← D.ordE, heq])
    exact hiS (this ▸ hi')
  have h1R' : (1 : K) ∉ pullback X π₀ R' := by
    intro h1
    have ha₀M : a₀ ∈ M := hQM hch.2.2.2.2.2.2.1
    have hin' : (1 : K) ∈ radicalIn R' {laurentMonomial e a₀} := by
      rw [← hchB.2.2.2.2.2.2.2.2 R' hR'B]
      exact ⟨R'.one_mem, 1, by rw [pow_one]; exact Submodule.subset_span h1⟩
    have hu' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.isUnitIn_of_one_mem_radicalIn hin' (hBR' (hmB a₀ ha₀M))
    have huR : IsUnitIn R (laurentMonomial e a₀) := by
      by_contra hn
      exact (hdom.2 ⟨hAR (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.laurentMonomial_mem_of_isToricLogChart hch hch.2.2.2.2.2.2.1), hn⟩).2 hu'
    apply h1R
    have hin : (1 : K) ∈ radicalIn R (pullback X π₀ R) := by
      rw [hch.2.2.2.2.2.2.2.2 R hRA]
      exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.one_mem_radicalIn_of_isUnitIn huR
    exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.one_mem_pullback_of_one_mem_radicalIn hin
  refine ⟨?_, ?_, ρ, hρV, hRR''.trans hR''ρ, hR'R''.trans hR''ρ, fun hle => hnsub fun ξ hξ =>
    ⟨hξ.1, hle.trans hξ.2.1, hξ.2.2⟩, hρS, hnsub, ξ', cc, hc, ?_, ?_, ?_⟩
  · obtain ⟨C, -⟩ := hCG K (pullback X π₀) _ r c d e M y W a₀ hchB R' hR'B (by rw [spanIn_pullback]; exact h1R')
    exact ⟨C⟩
  · intro m' hm'
    obtain ⟨a, -, hu⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.exists_isUnitIn_div_laurentMonomial hCG hMonomialEqUnitMulLogMonomial hchB hR'B hm'
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := exists_eq_sub_of_closure_eq_top hch.2.2.2.1 a
    refine ⟨laurentMonomial e a₁, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.laurentMonomial_mem_boundaryMonoid hch hRA (pullback_subset_of_isGoodLogSetting hGS _) ha₁, laurentMonomial e a₂,
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.laurentMonomial_mem_boundaryMonoid hch hRA (pullback_subset_of_isGoodLogSetting hGS _) ha₂, ?_⟩
    have : m' * laurentMonomial e a₂ / laurentMonomial e a₁ = m' / laurentMonomial e (a₁ - a₂) := by
      rw [laurentMonomial_sub]; field_simp [Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_ne_zero e a₁, Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_ne_zero e a₂]
    rw [this]; exact hu
  · intro hξ'V
    obtain ⟨i₀, hi₀⟩ := D.surj ξ' ⟨hξ'V, hdom.1.trans hξ'c.2.1, hξ'c.2.2⟩
    exact weightedFunctional_ne_facetFunctional D.inj D.facet D.wnn D.two D.face hc hψ i₀
      (AddMonoidHom.ext fun a => by rw [← hξ'o a, ← D.ordE i₀ a, hi₀])
  · ext ξ
    constructor
    · intro hξ
      obtain ⟨ψ, hψf, hψu, hψo⟩ := d1 ξ hξ
      rcases hS8 ψ ((hfacM ψ).mp hψf) (fun a ha => hψu a ((hMm a).mpr ha.1) ha.2) with rfl | ⟨i, hi, rfl⟩
      · rw [d3 ξ hξ ξ' hξ'c (fun a => by rw [hψo, hξ'o])]
        exact Set.mem_insert _ _
      · have hfi := hsub2 i hi
        have hfiN : D.f i ∈ components (normalizedBlowup V J) (pullback X π₀) R' :=
          ⟨hcompN _ hfi, hR'R''.trans hfi.2.1, hfi.2.2⟩
        rw [d3 ξ hξ (D.f i) hfiN (fun a => by rw [hψo, D.ordE])]
        exact Set.mem_insert_of_mem _ (hcρ ▸ hfi)
    · rintro (rfl | hξ)
      · exact hξ'c
      · rw [hcρ] at hξ
        exact ⟨hcompN ξ hξ, hR'R''.trans hξ.2.1, hξ.2.2⟩
  · intro m hm
    obtain ⟨a, ha, hu⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality.StarSubdivision.exists_isUnitIn_div_laurentMonomial hCG hMonomialEqUnitMulLogMonomial hch hRA hm
    have hsplit : m = (m / laurentMonomial e a) * laurentMonomial e a := by field_simp [Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_ne_zero e a]
    have hξ'pt : IsChartPoint ξ' := isChartPoint_of_mem hNv hξ'c.1
    have h1 : ord (pullback X π₀) ξ' m = ψ₀ a := by
      conv_lhs => rw [hsplit]
      rw [ord_mul_of_isUnitIn hL hξ'pt hξ'c.2.2 (NormalAffineChart.IsUnitIn.mono (hdom.1.trans hξ'c.2.1) hu), hξ'o]
    have h2 : weightedOrderSum V (pullback X π₀) η w m = weightedOrderSum V (pullback X π₀) η w (laurentMonomial e a) := by
      conv_lhs => rw [hsplit]
      exact weightedOrderSum_mul_of_isUnitIn hL hGS hτ hRη hu _
    rw [h1, h2, D.wsumE a ha, hψ a]
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.ToricPrincipalization.StarIdealWeightedOrder

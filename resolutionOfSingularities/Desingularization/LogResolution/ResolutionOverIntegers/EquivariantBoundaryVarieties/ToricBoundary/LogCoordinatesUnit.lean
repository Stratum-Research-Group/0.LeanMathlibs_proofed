import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LogCoordinatesNonunit
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionRegularity
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood
universe u

theorem nonempty_logCoordinates_of_isUnitIn (k : Type u) [CommRing k] (hB : ChartAxioms k) {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]
    {R : Subalgebra k K} {g : K} {c₀ : ℕ} (hpt : IsChartPoint R) (hgR : g ∈ R) (C : LogCoordinates R (spanIn R {g}))
    (hgU : IsUnitIn R g) {K' : Type u} [Field K'] [Algebra K K'] [Algebra k K'] [IsScalarTower k K K'] {μ : K'}
    (htr : Transcendental K μ) (hadj : IntermediateField.adjoin K {μ} = ⊤) {R' : Subalgebra k K'}
    (hR' : R' ∈ spec (toricExtensionLocalChart R g c₀ μ)) (hdom : Dominates (comapBase R') R) :
    Nonempty (LogCoordinates R' (spanIn R' {algebraMap K K' g})) := by
  have : FaithfulSMul k K' := CubeExtension.faithfulSMul_extensionField (K := K)
  obtain ⟨hlocR, -, -, hnoeth, -⟩ := hB.pt hpt
  have : IsLocalRing R := hB.loc_iff.1 hlocR
  have : IsNoetherianRing R := hnoeth
  have h1 : (1 : K) ∈ spanIn R {g} :=
    (MinimalExponents.mem_spanIn_singleton_iff (R := R)).2 ⟨g⁻¹, hgU.2.2, (inv_mul_cancel₀ hgU.2.1).symm⟩
  have : IsRegularLocalRing R := ToricExtensionRegularity.isRegularLocalRing_of_logCoordinates hB C h1
  obtain ⟨A, hA, hRA⟩ := hpt
  have hloc := (hB.spec_iff.1 hRA).2
  obtain ⟨a₁, ha₁, b₁, hb₁, hb₁U, hg1⟩ := hloc.2 g hgR
  obtain ⟨hA₀, hspec₀⟩ := hB.away_chart hA hb₁ hb₁U.2.1
  have hgA₀ : g ∈ away A b₁ := (hB.mem_away hb₁ hb₁U.2.1).2 ⟨1, by
    rw [pow_one, hg1, mul_div_cancel₀ _ hb₁U.2.1]; exact ha₁⟩
  have hRA₀ : R ∈ spec (away A b₁) := by rw [hspec₀]; exact ⟨hRA, hb₁U⟩
  have hloc₀ := (hB.spec_iff.1 hRA₀).2
  set A₀ := away A b₁
  obtain ⟨hlocR', hNR', -⟩ := hB.spec_iff.1 hR'
  have hupR : ∀ x ∈ R, algebraMap K K' x ∈ R' := fun x hx => hdom.1 hx
  have hμR' : μ ∈ R' := hNR' (le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inl rfl))))
  have hνR' : algebraMap K K' g ^ c₀ / μ ∈ R' :=
    hNR' (le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inr rfl))))
  have hμ0 : μ ≠ 0 := CubeVariety.ne_zero_of_transcendental htr
  have hg0' : algebraMap K K' g ≠ 0 := by simpa using hgU.2.1
  have hμinv : μ⁻¹ ∈ R' := by
    have : μ⁻¹ = (algebraMap K K' g ^ c₀ / μ) * algebraMap K K' (g⁻¹ ^ c₀) := by
      rw [map_pow, map_inv₀]; field_simp
      rw [one_div, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hg0')]
    rw [this]; exact R'.mul_mem hνR' (hupR _ (R.pow_mem hgU.2.2 c₀))
  have hV₀ : IsNormalAffineChart (adjoinElement A₀ μ) := CubeVariety.isNormalAffineChart_adjoinElement hA₀ htr hadj
  have hμV : μ ∈ adjoinElement A₀ μ := CubeVariety.mem_adjoinElement_self A₀ μ
  obtain ⟨hB₀, hspecB₀⟩ := hB.away_chart hV₀ hμV hμ0
  have hN₀B₀ : normalization (Algebra.adjoin k (((mapToExtensionField (K' := K') A₀ : Subalgebra k K') : Set K') ∪
      {μ, algebraMap K K' g ^ c₀ / μ})) ≤ away (adjoinElement A₀ μ) μ := by
    refine CubeVariety.normalization_le ?_ hB₀.2.2
    refine Algebra.adjoin_le ?_
    rintro x (hx | hx | hx)
    · exact AwayLocalization.le_away _ _ (CubeVariety.mapToExtensionField_le_adjoinElement A₀ μ hx)
    · rw [hx]; exact AwayLocalization.le_away _ _ hμV
    · rw [Set.mem_singleton_iff.1 hx, div_eq_mul_inv, ← map_pow]
      exact Subalgebra.mul_mem _ (AwayLocalization.le_away _ _ (CubeVariety.mapToExtensionField_le_adjoinElement A₀ μ (CubeVariety.algebraMap_mem_mapToExtensionField (pow_mem hgA₀ c₀))))
        (AwayLocalization.inv_mem_away _ _)
  have hR'N₀ : R' ∈ spec (normalization (Algebra.adjoin k (((mapToExtensionField (K' := K') A₀ : Subalgebra k K') : Set K') ∪
      {μ, algebraMap K K' g ^ c₀ / μ}))) := mem_spec_normalization_adjoin_of_isLocalizationOf hB (isLocalizationOf_mapToExtensionField hloc₀) _ hR'
  have hVR' : adjoinElement A₀ μ ≤ R' := by
    refine Algebra.adjoin_le ?_
    rintro y (hy | hy)
    · obtain ⟨z, hz, rfl⟩ := Subalgebra.mem_map.1 hy
      exact hupR z (hloc₀.1 hz)
    · rw [Set.mem_singleton_iff.1 hy]; exact hμR'
  have hB₀R' : away (adjoinElement A₀ μ) μ ≤ R' := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | hx)
    · exact hVR' hx
    · rw [Set.mem_singleton_iff.1 hx]; exact hμinv
  have hR'B₀ := hB.mid hR'N₀ hN₀B₀ hB₀R'
  rw [hspecB₀] at hR'B₀
  have hR'V₀ : R' ∈ spec (adjoinElement A₀ μ) := hR'B₀.1
  have hVR : adjoinElement A₀ μ ≤ adjoinElement R μ :=
    Algebra.adjoin_mono (Set.union_subset_union_left _ (Subalgebra.map_mono hloc₀.1))
  have hVRR' : adjoinElement R μ ≤ R' := by
    refine Algebra.adjoin_le ?_
    rintro y (hy | hy)
    · obtain ⟨z, hz, rfl⟩ := Subalgebra.mem_map.1 hy; exact hupR z hz
    · rw [Set.mem_singleton_iff.1 hy]; exact hμR'
  have hR'VR : R' ∈ spec (adjoinElement R μ) := by
    obtain ⟨hl, -, hfr⟩ := hB.spec_iff.1 hR'V₀
    refine hB.spec_iff.2 ⟨hl, hVRR', fun x hx => ?_⟩
    obtain ⟨a, ha, b, hb, hbU, e⟩ := hfr x hx
    exact ⟨a, hVR ha, b, hVR hb, hbU, e⟩
  have : IsRegularLocalRing R' := ToricExtensionRegularity.isRegularLocalRing_of_adjoinElement_le hB htr hVRR' hR'VR (fun r hr hU => by
    by_contra hn
    exact (hdom.2 ⟨hr, hn⟩).2 ⟨hdom.1 hr, fun h0 => hU.2.1 (by rw [h0, map_zero]), by
      show algebraMap K K' r⁻¹ ∈ R'; rw [map_inv₀]; exact hU.2.2⟩)
  have h1' : (1 : K') ∈ spanIn R' {algebraMap K K' g} :=
    (MinimalExponents.mem_spanIn_singleton_iff (R := R')).2 ⟨(algebraMap K K' g)⁻¹,
      by rw [← map_inv₀]; exact hupR _ hgU.2.2, (inv_mul_cancel₀ hg0').symm⟩
  exact ToricExtensionRegularity.nonempty_logCoordinates_of_isRegularLocalRing hB _ h1'

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid

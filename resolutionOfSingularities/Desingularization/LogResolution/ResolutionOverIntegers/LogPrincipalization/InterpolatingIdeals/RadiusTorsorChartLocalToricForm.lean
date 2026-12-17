import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RadiusTorsorDomination
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SubalgebraEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SpanInUnitMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SharpToricDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.SharpToricDualityOfFaceDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.RegularityOfEtaleQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialFreeLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.KrullDimLocalizationQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.TranscendenceDegree
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.EtaleToricBoundaryHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientMonomialIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricFaceDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NonUnitExponents
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ReducedMonomialExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientIsDomain
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LocalizationKrullDim
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.DenominatorIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentMonomialIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentIntegrallyClosed
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.AdjoinInverseIntegral
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ConvexDualityForFaces
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.StarBlowupChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricFaceIdealPrime
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartLayerLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartLayerLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialBlowupChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartLayerFacets
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.ToroidalChartLocalToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.LocalToricForm
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.RadiusTorsorChartToricForm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm
universe u

section
variable {K : Type u} [Field K]

theorem mem_laurentMonomials_of_forall_mem_laurentMonomials {G₁ G : Set K} (h : ∀ g ∈ G₁, g ∈ laurentMonomials G) {x : K} (hx : x ∈ laurentMonomials G₁) : x ∈ laurentMonomials G := by
  obtain ⟨n, hn, d, hd, hd0, rfl⟩ := hx
  have hcl : ∀ y ∈ Submonoid.closure G₁, y ∈ laurentMonomials G := by
    intro y hy
    induction hy using Submonoid.closure_induction with
    | mem y hy => exact h y hy
    | one => exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions.one_mem_laurentMonomials G
    | mul a b _ _ ha hb => exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions.mul_mem_laurentMonomials ha hb
  exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions.div_mem_laurentMonomials (hcl n hn) (hcl d hd) hd0

theorem map_mem_laurentMonomials_image {K' : Type u} [Field K'] (ι : K →+* K') {S : Set K} {χ : K} (hχ : χ ∈ laurentMonomials S) : ι χ ∈ laurentMonomials (ι '' S) := by
  obtain ⟨n, hn, d, hd, hd0, rfl⟩ := hχ
  have hcl : ∀ x ∈ Submonoid.closure S, ι x ∈ Submonoid.closure (ι '' S) := by
    intro x hx
    induction hx using Submonoid.closure_induction with
    | mem x hx => exact Submonoid.subset_closure ⟨x, hx, rfl⟩
    | one => rw [map_one]; exact Submonoid.one_mem _
    | mul x y _ _ hx hy => rw [map_mul]; exact Submonoid.mul_mem _ hx hy
  exact ⟨ι n, hcl n hn, ι d, hcl d hd, (map_ne_zero ι).2 hd0, map_div₀ ι n d⟩

theorem mem_laurentMonomials_of_mem {G : Set K} {g : K} (hg : g ∈ G) : g ∈ laurentMonomials G :=
  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions.mem_laurentMonomials_of_mem_closure (Submonoid.subset_closure hg)
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isLocalToricForm_mono {B R : Subalgebra k K} {G₁ G : Set K} {π : IdealSheaf k K} (h : ∀ g ∈ G₁, g ∈ laurentMonomials G)
    (hM : IsLocalToricForm B G₁ π R) : IsLocalToricForm B G π R := by
  have hle : adjoinLaurentMonomials B G₁ R ≤ adjoinLaurentMonomials B G R := Algebra.adjoin_mono
    (Set.union_subset_union_right _ (Set.inter_subset_inter_left _ (fun x hx => mem_laurentMonomials_of_forall_mem_laurentMonomials h hx)))
  refine ⟨fun f hf => ?_, fun m hm => ?_⟩
  · obtain ⟨s, hs, t, ht, htU, rfl⟩ := hM.1 f hf
    exact ⟨s, hle hs, t, hle ht, htU, rfl⟩
  · obtain ⟨u, χ, hu, hχ, rfl⟩ := hM.2 m hm
    exact ⟨u, χ, hu, mem_laurentMonomials_of_forall_mem_laurentMonomials h hχ, rfl⟩

theorem unit_mem_laurentMonomials_boundaryMonoid {πR : IdealSheaf k K} {R : Subalgebra k K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
    {α : Fin r → ℤ} (hmem : ∀ q ∈ Q, unitMonomial e q ∈ R) (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (hα : IsInterior Q α) (hπ : πR R = spanIn R {unitMonomial e α}) (i : Fin r) : (e i : K) ∈ laurentMonomials (boundaryMonoid πR R) := by
  obtain ⟨q₁, hq₁, q₂, hq₂, hq⟩ := exists_eq_sub_of_closure_eq_top hgen (Pi.single i 1)
  have h1 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions.unitMonomial_mem_boundaryMonoid hmem hα hπ hq₁
  have h2 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions.unitMonomial_mem_boundaryMonoid hmem hα hπ hq₂
  rw [← Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions.unitMonomial_single, hq, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions.unitMonomial_sub]
  exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions.div_mem_laurentMonomials (mem_laurentMonomials_of_mem h1) (mem_laurentMonomials_of_mem h2) (Units.ne_zero _)
end

theorem isLocalToricForm_radiusTorsorChart_of_isUnitIn (k : Type u) [CommRing k] (hB : ChartAxioms k) {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]
    {A R : Subalgebra k K} (hRA : R ∈ spec A) (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) {g : K} (C : LogCoordinates R (spanIn R {g}))
    (hgU : IsUnitIn R g) {m₁ m₂ : K} (hm₁ : m₁ ∈ R) (hm₁g : spanIn R {g} ⊆ radicalIn R {m₁})
    (hm₂ : m₂ ∈ R) (hm₂g : spanIn R {g} ⊆ radicalIn R {m₂}) {r : ℕ} (hr : 0 < r)
    {K' : Type u} [Field K'] [Algebra K K'] [Algebra k K'] [IsScalarTower k K K'] {T : K'}
    (htr : Transcendental K T) (hadj : IntermediateField.adjoin K {T} = ⊤) {R' : Subalgebra k K'}
    (hR' : R' ∈ spec (radiusTorsorChart A m₁ m₂ r T)) (hdom : Dominates (comapBase R') R)
    (πR : IdealSheaf k K) {π' : IdealSheaf k K'} (hπ' : π' R' = spanIn R' {algebraMap K K' g}) :
    IsChartPoint R' ∧ IsLocalToricForm (R.map (IsScalarTower.toAlgHom k K K')) (algebraMap K K' '' boundaryMonoid πR R ∪ {T}) π' R' := by
  have : FaithfulSMul k K' := CubeExtension.faithfulSMul_extensionField (K := K)
  have hpt : IsChartPoint R := ⟨A, hA, hRA⟩
  obtain ⟨hlocR, -, -, hnoeth, -⟩ := hB.pt hpt
  have : IsLocalRing R := hB.loc_iff.1 hlocR
  have : IsNoetherianRing R := hnoeth
  have h1 : (1 : K) ∈ spanIn R {g} :=
    (MinimalExponents.mem_spanIn_singleton_iff (R := R)).2 ⟨g⁻¹, hgU.2.2, (inv_mul_cancel₀ hgU.2.1).symm⟩
  have : IsRegularLocalRing R := ToricExtensionRegularity.isRegularLocalRing_of_logCoordinates hB C h1
  have hm₁U : IsUnitIn R m₁ := isUnitIn_of_one_mem_radicalIn hm₁ (hm₁g h1)
  have hm₂U : IsUnitIn R m₂ := isUnitIn_of_one_mem_radicalIn hm₂ (hm₂g h1)
  have hloc := (hB.spec_iff.1 hRA).2
  classical
  obtain ⟨d, hdA, hdU, hsub⟩ := exists_isUnitIn_subset_away hB hloc {m₁, m₁⁻¹, m₂, m₂⁻¹} (by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [hm₁, hm₁U.2.2, hm₂, hm₂U.2.2])
  obtain ⟨hA₀, hspec₀⟩ := hB.away_chart hA hdA hdU.2.1
  have hRA₀ : R ∈ spec (away A d) := by rw [hspec₀]; exact ⟨hRA, hdU⟩
  have hloc₀ := (hB.spec_iff.1 hRA₀).2
  set A₀ := away A d
  have hupR : ∀ x ∈ R, algebraMap K K' x ∈ R' := fun x hx => hdom.1 hx
  have hT0 : T ≠ 0 := CubeVariety.ne_zero_of_transcendental htr
  obtain ⟨hlocR', hNR', -⟩ := hB.spec_iff.1 hR'
  have hRint := mem_of_isIntegral_of_mem_spec_normalization hR'
  have huR' : algebraMap K K' (m₂ / m₁) * T ^ r ∈ R' :=
    hNR' (le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inl rfl))))
  have hu'R' : (algebraMap K K' (m₂ / m₁) * T ^ r)⁻¹ ∈ R' :=
    hNR' (le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inr rfl))))
  have hm0 : algebraMap K K' (m₂ / m₁) ≠ 0 := by
    simpa using div_ne_zero hm₂U.2.1 hm₁U.2.1
  have hTr : T ^ r ∈ R' := by
    have : T ^ r = algebraMap K K' (m₁ / m₂) * (algebraMap K K' (m₂ / m₁) * T ^ r) := by
      rw [← mul_assoc, ← map_mul, div_mul_div_cancel₀ hm₂U.2.1, div_self hm₁U.2.1, map_one, one_mul]
    rw [this]; exact R'.mul_mem (hupR _ (by rw [div_eq_mul_inv]; exact R.mul_mem hm₁ hm₂U.2.2)) huR'
  have hTr' : (T⁻¹) ^ r ∈ R' := by
    have : (T⁻¹) ^ r = algebraMap K K' (m₂ / m₁) * (algebraMap K K' (m₂ / m₁) * T ^ r)⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hm0, one_mul, inv_pow]
    rw [this]; exact R'.mul_mem (hupR _ (by rw [div_eq_mul_inv]; exact R.mul_mem hm₂ hm₁U.2.2)) hu'R'
  have hTR' : T ∈ R' := hRint T (IsIntegral.of_pow hr
    (isIntegral_algebraMap (R := R') (x := (⟨T ^ r, hTr⟩ : R'))))
  have hT'R' : T⁻¹ ∈ R' := hRint T⁻¹ (IsIntegral.of_pow hr
    (isIntegral_algebraMap (R := R') (x := (⟨T⁻¹ ^ r, hTr'⟩ : R'))))
  have hV₀ : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (adjoinElement A₀ T) := CubeVariety.isNormalAffineChart_adjoinElement hA₀ htr hadj
  have hTV : T ∈ adjoinElement A₀ T := CubeVariety.mem_adjoinElement_self A₀ T
  obtain ⟨hB₀, hspecB₀⟩ := hB.away_chart hV₀ hTV hT0
  have hupV : ∀ x ∈ A₀, algebraMap K K' x ∈ away (adjoinElement A₀ T) T := fun x hx =>
    AwayLocalization.le_away _ _ (CubeVariety.mapToExtensionField_le_adjoinElement A₀ T (CubeVariety.algebraMap_mem_mapToExtensionField hx))
  have hNB₀ : radiusTorsorChart A m₁ m₂ r T ≤ away (adjoinElement A₀ T) T := by
    refine CubeVariety.normalization_le (Algebra.adjoin_le ?_) hB₀.2.2
    rintro x (hx | hx | hx)
    · obtain ⟨z, hz, rfl⟩ := Subalgebra.mem_map.1 hx
      exact hupV z (AwayLocalization.le_away A d hz)
    · rw [hx, div_eq_mul_inv]
      exact Subalgebra.mul_mem _ (hupV _ (A₀.mul_mem (hsub (by simp)) (hsub (by simp))))
        (Subalgebra.pow_mem _ (AwayLocalization.le_away _ _ hTV) r)
    · rw [Set.mem_singleton_iff.1 hx, mul_inv, ← map_inv₀, inv_div, div_eq_mul_inv, ← inv_pow]
      exact Subalgebra.mul_mem _ (hupV _ (A₀.mul_mem (hsub (by simp)) (hsub (by simp))))
        (Subalgebra.pow_mem _ (AwayLocalization.inv_mem_away _ _) r)
  have hVR' : adjoinElement A₀ T ≤ R' := by
    refine Algebra.adjoin_le ?_
    rintro y (hy | hy)
    · obtain ⟨z, hz, rfl⟩ := Subalgebra.mem_map.1 hy
      exact hupR z (hloc₀.1 hz)
    · rw [Set.mem_singleton_iff.1 hy]; exact hTR'
  have hB₀R' : away (adjoinElement A₀ T) T ≤ R' := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | hx)
    · exact hVR' hx
    · rw [Set.mem_singleton_iff.1 hx]; exact hT'R'
  have hR'B₀ := hB.mid hR' hNB₀ hB₀R'
  rw [hspecB₀] at hR'B₀
  have hR'V₀ : R' ∈ spec (adjoinElement A₀ T) := hR'B₀.1
  have hVR : adjoinElement A₀ T ≤ adjoinElement R T :=
    Algebra.adjoin_mono (Set.union_subset_union_left _ (Subalgebra.map_mono hloc₀.1))
  have hVRR' : adjoinElement R T ≤ R' := by
    refine Algebra.adjoin_le ?_
    rintro y (hy | hy)
    · obtain ⟨z, hz, rfl⟩ := Subalgebra.mem_map.1 hy; exact hupR z hz
    · rw [Set.mem_singleton_iff.1 hy]; exact hTR'
  have hR'VR : R' ∈ spec (adjoinElement R T) := by
    obtain ⟨hl, -, hfr⟩ := hB.spec_iff.1 hR'V₀
    refine hB.spec_iff.2 ⟨hl, hVRR', fun x hx => ?_⟩
    obtain ⟨a, ha, b, hb, hbU, e⟩ := hfr x hx
    exact ⟨a, hVR ha, b, hVR hb, hbU, e⟩
  refine ⟨⟨adjoinElement A₀ T, hV₀, hR'V₀⟩, fun f hf => ?_, fun m hm => ?_⟩
  · obtain ⟨-, -, hfr⟩ := hB.spec_iff.1 hR'VR
    obtain ⟨a, ha, b, hb, hbU, e⟩ := hfr f hf
    have hle : adjoinElement R T ≤ adjoinLaurentMonomials (R.map (IsScalarTower.toAlgHom k K K')) (algebraMap K K' '' boundaryMonoid πR R ∪ {T}) R' := by
      refine Algebra.adjoin_le ?_
      rintro y (hy | hy)
      · exact Algebra.subset_adjoin (Or.inl hy)
      · rw [Set.mem_singleton_iff.1 hy]
        exact Algebra.subset_adjoin (Or.inr ⟨mem_laurentMonomials_of_mem (Or.inr rfl), hTR'⟩)
    exact ⟨a, hle ha, b, hle hb, hbU, e⟩
  · have hg0' : algebraMap K K' g ≠ 0 := by simpa using hgU.2.1
    have h1' : (1 : K') ∈ π' R' := by
      rw [hπ']
      exact (MinimalExponents.mem_spanIn_singleton_iff (R := R')).2 ⟨(algebraMap K K' g)⁻¹,
        by rw [← map_inv₀]; exact hupR _ hgU.2.2, (inv_mul_cancel₀ hg0').symm⟩
    exact ⟨m, 1, isUnitIn_of_one_mem_radicalIn hm.1 (hm.2.2 h1'), Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions.one_mem_laurentMonomials _, by simp⟩

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.RadiusTorsorChartToricForm

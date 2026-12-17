import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularBlowupSmoothPullback.RegularityUnderSmoothMaps
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionDescent.IdealSheafFlatComapInjective
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularBlowupSmoothPullback.ResolvingIdeals
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularBlowupSmoothPullback.zeroLocus_unit_mul {X : Scheme.{u}} (v T : Γ(X, ⊤)) (hv : IsUnit v) :
    X.zeroLocus (U := ⊤) {v * T} = X.zeroLocus (U := ⊤) {T} := by
  ext x
  simp [Scheme.mem_zeroLocus_iff, Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _ hv]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularBlowupSmoothPullback.isLocallyNoetherian_embeddedSetup {p : ℕ} [Fact p.Prime] (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) : IsLocallyNoetherian E.EE := by
  have := E.lft
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  have : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := IsLocalization.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) _ inferInstance
  exact LocallyOfFiniteType.isLocallyNoetherian E.s

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularBlowupSmoothPullback.resolvingIdealComapIff (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.ResolvingIdealComapIff.{u} p := by
  intro E E' f J _ _ hf hsurj
  obtain ⟨hsm, ⟨v, hv, hT⟩, hI⟩ := hf
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularBlowupSmoothPullback.isLocallyNoetherian_embeddedSetup E
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsResolvingIdeal
  rw [hI]
  have h1 : E.I ≤ J ↔ E.I.comap f ≤ J.comap f :=
    ⟨fun h => (Scheme.IdealSheafData.map_gc f).monotone_l h,
      _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.FlatDescentIdealSheaf.le_of_comap_le f E.I J⟩
  have hZ : E'.EE.zeroLocus (U := ⊤) {E'.T} = f ⁻¹' E.EE.zeroLocus (U := ⊤) {E.T} := by
    rw [Scheme.preimage_zeroLocus, Set.image_singleton]
    change _ = E'.EE.zeroLocus (U := ⊤) {f.appTop E.T}
    rw [hT, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularBlowupSmoothPullback.zeroLocus_unit_mul _ _ hv]
  have h2 : ((J.support : Set E.EE) ⊆ E.EE.zeroLocus (U := ⊤) {E.T}) ↔
      (((J.comap f).support : Set E'.EE) ⊆ E'.EE.zeroLocus (U := ⊤) {E'.T}) := by
    rw [hZ, Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage]
    exact (Set.preimage_subset_preimage_iff (by
      rw [f.surjective.range_eq]; exact Set.subset_univ _)).symm
  let g : (E.I.comap f).subscheme ⟶ E.I.subscheme :=
    (E.I.comapIso f).hom ≫ pullback.snd f E.I.subschemeι
  have hg : (E.I.comap f).subschemeι ≫ f = g ≫ E.I.subschemeι := by
    simp only [g, Category.assoc, ← pullback.condition, Scheme.IdealSheafData.comapIso_hom_fst_assoc]
  have hK : (J.comap f).comap (E.I.comap f).subschemeι = (J.comap E.I.subschemeι).comap g := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hg]
  have : IsLocallyNoetherian E.I.subscheme := LocallyOfFiniteType.isLocallyNoetherian E.I.subschemeι
  have h3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularBlowupSmoothPullback.exists_regular_blowup_iff_of_smooth_surjective g (J.comap E.I.subschemeι)
  rw [hK, ← h3]
  exact and_congr h1 (and_congr h2 Iff.rfl)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularBlowupSmoothPullback.ResolvingIdeals

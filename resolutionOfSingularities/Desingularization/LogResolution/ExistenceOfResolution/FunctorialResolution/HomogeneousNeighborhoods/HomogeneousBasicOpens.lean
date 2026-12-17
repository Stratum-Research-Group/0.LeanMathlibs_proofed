import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.GradedDecomposition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.LocalSections
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.HomogeneousBasicOpens
open AlgebraicGeometry CategoryTheory Opposite

universe u

section

section
variable {X : Scheme.{u}} {U V : X.Opens}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_specMap_restrict (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hVU : V ≤ U) (Q : Spec Γ(X, V)) :
    hU.fromSpec (Spec.map (X.presheaf.map (homOfLE hVU).op) Q) = hV.fromSpec Q := by
  rw [← Scheme.Hom.comp_apply, IsAffineOpen.map_fromSpec]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_mem_basicOpen_iff (hU : IsAffineOpen U) (s : Γ(X, U)) (P : Spec Γ(X, U)) :
    hU.fromSpec P ∈ X.basicOpen s ↔ s ∉ P.asIdeal := by
  have key : P ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen s ↔ s ∉ P.asIdeal := by
    rw [hU.fromSpec_preimage_basicOpen]
    exact PrimeSpectrum.mem_basicOpen s P
  exact key

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_mem_iff_memSpecImage (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hVU : V ≤ U) (P : Spec Γ(X, U)) :
    hU.fromSpec P ∈ V ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.MemSpecImage (X.presheaf.map (homOfLE hVU).op).hom P.asIdeal := by
  constructor
  · intro h
    obtain ⟨Q, hQ⟩ : hU.fromSpec P ∈ Set.range hV.fromSpec := by
      rw [hV.range_fromSpec]; exact h
    refine ⟨Q.asIdeal, Q.2, ?_⟩
    have h2 : Spec.map (X.presheaf.map (homOfLE hVU).op) Q = P := by
      apply hU.fromSpec.isOpenEmbedding.injective
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_specMap_restrict hU hV hVU, hQ]
    rw [← h2]
    rfl
  · rintro ⟨Q, hQ, hQP⟩
    let Q' : Spec Γ(X, V) := (⟨Q, hQ⟩ : PrimeSpectrum Γ(X, V))
    have h2 : Spec.map (X.presheaf.map (homOfLE hVU).op) Q' = P := PrimeSpectrum.ext hQP
    rw [← h2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_specMap_restrict hU hV hVU]
    have hmem : hV.fromSpec Q' ∈ Set.range hV.fromSpec := ⟨_, rfl⟩
    rwa [hV.range_fromSpec] at hmem

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.hasLocalSections_restrict (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hVU : V ≤ U) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.HasLocalSections (X.presheaf.map (homOfLE hVU).op).hom := by
  intro P0 hP0 hI
  have hy := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_mem_iff_memSpecImage hU hV hVU ⟨P0, hP0⟩).mpr hI
  obtain ⟨a, haV, hya⟩ := hU.exists_basicOpen_le ⟨_, hy⟩ (hVU hy)
  refine ⟨a, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_mem_basicOpen_iff hU a ⟨P0, hP0⟩).mp hya, ?_⟩
  have := hU.isLocalization_basicOpen a
  let e := IsLocalization.algEquiv (Submonoid.powers a) Γ(X, X.basicOpen a) (Localization.Away a)
  refine ⟨e.toRingHom.comp (X.presheaf.map (homOfLE haV).op).hom, ?_⟩
  ext x
  show e (X.presheaf.map (homOfLE haV).op (X.presheaf.map (homOfLE hVU).op x)) = _
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  exact e.commutes x

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.exists_homogeneous_basicOpen_le {X : Scheme.{u}} (g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) (hg : g.IsGradedCover) {U V : X.affineOpens} (hU : U ∈ g.St) (hV : V ∈ g.St)
    (hVU : V.1 ≤ U.1) (x : X) (hx : x ∈ V.1) :
    ∃ (l : ℤ) (s : Γ(X, U.1)), s ∈ g.wt U l ∧ x ∈ X.basicOpen s ∧ X.basicOpen s ≤ V.1 := by
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (g.wt U) (hg.2.2.1 U hU).1 (hg.2.2.1 U hU).2
  let _ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentWeightIdeals.gradedRingOfIsInternal (g.wt V) (hg.2.2.1 V hV).1 (hg.2.2.1 V hV).2
  have hρ : ∀ m a, a ∈ g.wt U m → (X.presheaf.map (homOfLE hVU).op).hom a ∈ g.wt V m :=
    fun m a ha => hg.2.2.2.1 U hU V hV hVU m a ha
  have hxU : x ∈ U.1 := hVU hx
  let P := U.2.primeIdealOf ⟨x, hxU⟩
  have hPx : U.2.fromSpec P = x := U.2.fromSpec_primeIdealOf _
  have hImg := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_mem_iff_memSpecImage U.2 V.2 hVU P).mp (hPx ▸ hx)
  obtain ⟨l, s, hs, hsP, hD⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.exists_homogeneous_basicOpen_in_image (g.wt U) (g.wt V) _ hρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.hasLocalSections_restrict U.2 V.2 hVU) P.asIdeal hImg
  refine ⟨l, s, hs, ?_, ?_⟩
  · rw [← hPx]; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_mem_basicOpen_iff U.2 s P).mpr hsP
  · intro y hy
    have hyU : y ∈ U.1 := X.basicOpen_le s hy
    have hPy : U.2.fromSpec (U.2.primeIdealOf ⟨y, hyU⟩) = y := U.2.fromSpec_primeIdealOf ⟨y, hyU⟩
    rw [← hPy] at hy ⊢
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_mem_iff_memSpecImage U.2 V.2 hVU _).mpr (hD _ (PrimeSpectrum.isPrime _) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.fromSpec_mem_basicOpen_iff U.2 s _).mp hy))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.exists_chart_le_preimage {X Y : Scheme.{u}} (gX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading X) (gY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading Y) (hgX : gX.IsGradedCover) (hgY : gY.IsGradedCover) (f : Y ⟶ X)
    (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant gX gY f) (y : Y) (U : X.affineOpens) (hU : U ∈ gX.St) (hyU : f y ∈ U.1) (V' : Y.affineOpens)
    (hV' : V' ∈ gY.St) (hyV : y ∈ V'.1) : ∃ W' ∈ gY.St, y ∈ W'.1 ∧ W'.1 ≤ V'.1 ∧ W'.1 ≤ f ⁻¹ᵁ U.1 := by
  obtain ⟨W1, hW1, U1, hU1, hyW1, hW1U1⟩ := hf.1 y
  have hfy1 : f y ∈ U1.1 := hW1U1 hyW1
  obtain ⟨U2, hU2, hfy2, hU2U, hU2U1⟩ := hgX.2.1 U hU U1 hU1 (f y) hyU hfy1
  obtain ⟨l, s, hs, hys, hsU2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.exists_homogeneous_basicOpen_le gX hgX hU1 hU2 hU2U1 (f y) hfy2
  have ht := hf.2 U1 hU1 W1 hW1 hW1U1 l s hs
  have hD := hgY.2.2.2.2 W1 hW1 l _ ht
  have hDe : (Y.affineBasicOpen (Y.presheaf.map (homOfLE hW1U1).op (f.app U1.1 s))).1 =
      W1.1 ⊓ f ⁻¹ᵁ X.basicOpen s := by
    show Y.basicOpen _ = _
    rw [Scheme.basicOpen_res, Scheme.preimage_basicOpen]
  have hyD : y ∈ (Y.affineBasicOpen (Y.presheaf.map (homOfLE hW1U1).op (f.app U1.1 s))).1 := by
    rw [hDe]; exact ⟨hyW1, hys⟩
  obtain ⟨W', hW', hyW', hW'V, hW'D⟩ := hgY.2.1 V' hV' _ hD y hyV hyD
  refine ⟨W', hW', hyW', hW'V, fun z hz => ?_⟩
  have hz' := hW'D hz
  rw [hDe] at hz'
  exact hU2U (hsU2 hz'.2)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.HomogeneousBasicOpens

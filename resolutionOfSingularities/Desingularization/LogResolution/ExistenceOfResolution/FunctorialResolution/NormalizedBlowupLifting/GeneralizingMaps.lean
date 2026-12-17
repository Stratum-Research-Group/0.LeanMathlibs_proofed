import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.CentersOverNonRegularLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.NowhereDenseCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.DensePreimages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.NormalizedBlowupIso
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.GeneralizingMaps
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.generalizingMap_subschemeMap {p : ℕ} [Fact p.Prime] (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (q : Er.EE ⟶ E.EE)
    (hI : Er.I = E.I.comap q) (hq : Flat q) : GeneralizingMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.subschemeMap E Er q hI).base := by
  intro y z hz
  have h1 : E.I.subschemeι z ⤳ q (Er.I.subschemeι y) := by
    have := hz.map E.I.subschemeι.continuous
    rwa [← Scheme.Hom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.subschemeMap_comp_subschemeι, Scheme.Hom.comp_apply] at this
  obtain ⟨y1, hy1, hqy1⟩ := Flat.generalizingMap q h1
  have hmem : y1 ∈ Set.range Er.I.subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι, hI, Scheme.IdealSheafData.support_comap]
    show q y1 ∈ (E.I.support : Set E.EE)
    rw [hqy1, ← Scheme.IdealSheafData.range_subschemeι]
    exact ⟨z, rfl⟩
  obtain ⟨y2, rfl⟩ := hmem
  refine ⟨y2, (Er.I.subschemeι.isEmbedding.isInducing.specializes_iff).1 hy1, ?_⟩
  apply E.I.subschemeι.isEmbedding.injective
  rw [← Scheme.Hom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.subschemeMap_comp_subschemeι, Scheme.Hom.comp_apply, hqy1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.dense_preimage_subschemeMap_basicOpen {p : ℕ} [Fact p.Prime] (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (q : Er.EE ⟶ E.EE)
    (hI : Er.I = E.I.comap q) (hq : Flat q) :
    Dense ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.subschemeMap E Er q hI ⁻¹ᵁ E.I.subscheme.basicOpen (E.I.subschemeι.appTop E.T) : Er.I.subscheme.Opens) :
      Set Er.I.subscheme) := by
  have : IsLocallyNoetherian E.I.subscheme := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isLocallyNoetherian_idealSubscheme E
  have hZc : IsClosed {z : E.I.subscheme | E.I.subschemeι z ∈ E.EE.zeroLocus (U := ⊤) {E.T}} :=
    (E.EE.zeroLocus_isClosed _).preimage E.I.subschemeι.continuous
  have hZ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.zeroLocus_nowhereDense_in_center.{u} (p := p) E
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CharZeroLocalSequences.isNowhereDense_preimage_of_generalizingMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.subschemeMap E Er q hI) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.generalizingMap_subschemeMap E Er q hI hq) hZc hZ
  have hc2 := hZc.preimage (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.subschemeMap E Er q hI).continuous
  rw [IsNowhereDense, hc2.closure_eq, interior_eq_empty_iff_dense_compl] at h2
  refine h2.mono ?_
  intro x hx
  have hx' : E.I.subschemeι (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.subschemeMap E Er q hI x) ∉ E.EE.zeroLocus (U := ⊤) {E.T} := hx
  rw [Scheme.zeroLocus_singleton] at hx'
  simp only [Set.mem_compl_iff, not_not, SetLike.mem_coe] at hx'
  have h3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.subschemeMap E Er q hI x ∈ E.I.subschemeι ⁻¹ᵁ E.EE.basicOpen E.T := hx'
  rw [Scheme.preimage_basicOpen_top] at h3
  exact h3

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupLifting.GeneralizingMaps

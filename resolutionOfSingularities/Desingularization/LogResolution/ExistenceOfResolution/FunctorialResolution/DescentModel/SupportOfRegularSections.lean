import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorWeights.ParameterWeight
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorWeights.Supports
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.RegularLocalRingNormal
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.SupportOfRegularSections
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.notMem_support_of_isUnit_germ {p : ℕ} [Fact p.Prime] {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s}
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.IsDescentModel Tr κ E D) (z : D.U.Ifff.subscheme)
    (hz : IsUnit (D.U.Ifff.subscheme.presheaf.germ ⊤ z trivial
      (D.φ.appTop ((D.ν ≫ D.Er.I.subschemeι).appTop D.Er.T')))) : z ∉ (D.weightIdealProduct.support : Set _) := by
  obtain ⟨-, -, -, -, -, -, -, hgN, hgY, hH1, hH2, hwt⟩ := hD
  set tN := (D.ν ≫ D.Er.I.subschemeι).appTop D.Er.T' with htN
  obtain ⟨V1, hV1, U0, hU0, hzV1, hV1U0⟩ := hH1.1 (D.φ z)
  obtain ⟨U1, hU1, V2, hV2, hzU1, hU1V2⟩ := hH2.1 z
  have hzV2 : D.φ z ∈ V2.1 := hU1V2 hzU1
  obtain ⟨V3, hV3, hzV3, hV31, hV32⟩ := hgN.2.1 V1 hV1 V2 hV2 (D.φ z) hzV1 hzV2
  let ρ : Γ(D.Nu, V2.1) →+* Γ(D.Nu, V3.1) := (D.Nu.presheaf.map (homOfLE hV32).op).hom
  have hρ : ∀ l, ∀ a ∈ D.gN.wt V2 l, ρ a ∈ D.gN.wt V3 l := fun l a ha =>
    hgN.2.2.2.1 V2 hV2 V3 hV3 hV32 l a ha
  have hres : ρ (D.Nu.presheaf.map (homOfLE le_top : V2.1 ⟶ ⊤).op tN) =
      D.Nu.presheaf.map (homOfLE le_top : V3.1 ⟶ ⊤).op tN := by
    simp only [ρ]
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  have h1 : D.Nu.presheaf.map (homOfLE le_top : V3.1 ⟶ ⊤).op tN ∈ D.gN.wt V3 1 :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorWeights.parameter_mem_weight_one D hH1 V3 hV3 U0 hU0 (hV31.trans hV1U0)
  obtain ⟨a', ha', hρa'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorWeights.exists_homogeneous_preimage _ _ (hgN.2.2.1 V2 hV2).1 (hgN.2.2.1 V3 hV3).1 ρ hρ _ 1 (hres ▸ h1)
  set t : Γ(D.U.Ifff.subscheme, U1.1) :=
    D.U.Ifff.subscheme.presheaf.map (homOfLE hU1V2).op (D.φ.app V2.1 a') with ht_def
  have ht : t ∈ D.gY.wt U1 1 := hH2.2 V2 hV2 U1 hU1 hU1V2 1 a' ha'
  have hgerm : IsUnit (D.U.Ifff.subscheme.presheaf.germ U1.1 z hzU1 t) := by
    have e1 : D.U.Ifff.subscheme.presheaf.germ U1.1 z hzU1 t =
        D.φ.stalkMap z (D.Nu.presheaf.germ V2.1 (D.φ z) hzV2 a') := by
      rw [Scheme.Hom.germ_stalkMap_apply, ht_def, TopCat.Presheaf.germ_res_apply]
    have e2 : D.Nu.presheaf.germ V2.1 (D.φ z) hzV2 a' = D.Nu.presheaf.germ ⊤ (D.φ z) trivial tN := by
      rw [← TopCat.Presheaf.germ_res_apply D.Nu.presheaf (homOfLE hV32) (D.φ z) hzV3 a']
      change D.Nu.presheaf.germ V3.1 (D.φ z) hzV3 (ρ a') = _
      rw [hρa', hres, TopCat.Presheaf.germ_res_apply]
    have e3 : D.φ.stalkMap z (D.Nu.presheaf.germ ⊤ (D.φ z) trivial tN) =
        D.U.Ifff.subscheme.presheaf.germ ⊤ z trivial (D.φ.appTop tN) :=
      Scheme.Hom.germ_stalkMap_apply _ _ _ _ _
    rw [e1, e2, e3]
    exact hz
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum.weightIdealProduct]
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorWeights.not_mem_support_prod
  intro l
  haveI := (hgY.2.2.1 U1 hU1).2
  have htl : t ^ (l : ℕ) ∈ D.gY.wt U1 ((l : ℕ) : ℤ) := by
    have := SetLike.pow_mem_graded (l : ℕ) ht
    simpa using this
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorWeights.not_mem_support_of_isUnit_germ (D.Il l) U1 z hzU1 (t ^ (l : ℕ)) ?_ ?_
  · rw [hwt l U1 hU1]
    exact Ideal.subset_span htl
  · rw [map_pow]
    exact hgerm.pow _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.germ_ne_zero_of_regular_section {X : Scheme.{u}} (I : X.IdealSheafData) (f : Γ(X, ⊤))
    (htf : ∀ (V : X.affineOpens) (g : Γ(X, V.1)), X.presheaf.map (homOfLE le_top).op f * g ∈ I.ideal V →
      g ∈ I.ideal V) (y : I.subscheme) :
    I.subscheme.presheaf.germ ⊤ y trivial (I.subschemeι.appTop f) ≠ 0 := by
  intro h0
  obtain ⟨W, hyW, iU, iV, hW⟩ := I.subscheme.presheaf.germ_eq (U := ⊤) (V := ⊤) y trivial trivial
    (I.subschemeι.appTop f) 0 (by rw [h0, map_zero])
  rw [map_zero] at hW
  obtain ⟨W', hW'o, hW'⟩ := (I.subschemeι.isClosedEmbedding).isInducing.isOpen_iff.mp W.2
  have hyW' : I.subschemeι.base y ∈ W' := by
    have : y ∈ I.subschemeι.base ⁻¹' W' := by rw [hW']; exact hyW
    exact this
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVW⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hyW' hW'o
  have hle : I.subschemeι ⁻¹ᵁ V ≤ W := by
    intro z hz
    have : z ∈ I.subschemeι.base ⁻¹' W' := hVW hz
    rw [hW'] at this
    exact this
  have hnat := congrArg (fun φ => φ.hom f) (I.subschemeι.naturality (homOfLE (le_top : V ≤ ⊤)).op)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at hnat
  have hzero : I.subschemeι.app V (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op f) = 0 := by
    rw [hnat]
    have key : ∀ (j : I.subschemeι ⁻¹ᵁ V ⟶ ⊤),
        I.subscheme.presheaf.map j.op (I.subschemeι.appTop f) = 0 := by
      intro j
      rw [show j = homOfLE hle ≫ iU from Subsingleton.elim _ _, op_comp, Functor.map_comp, CommRingCat.comp_apply,
        hW, map_zero]
    exact key _
  have hmem : X.presheaf.map (homOfLE le_top).op f * 1 ∈ I.ideal ⟨V, hV⟩ := by
    rw [mul_one, ← Scheme.IdealSheafData.ker_subschemeι_app, RingHom.mem_ker]
    exact hzero
  have h1 := htf ⟨V, hV⟩ 1 hmem
  rw [← Scheme.IdealSheafData.ker_subschemeι_app, RingHom.mem_ker, map_one] at h1
  have := congrArg (I.subscheme.presheaf.germ (I.subschemeι ⁻¹ᵁ V) y hyV) h1
  rw [map_one, map_zero] at this
  exact one_ne_zero this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.SupportOfRegularSections

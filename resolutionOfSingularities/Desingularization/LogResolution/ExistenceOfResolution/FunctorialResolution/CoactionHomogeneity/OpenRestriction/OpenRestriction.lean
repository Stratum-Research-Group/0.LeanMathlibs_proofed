import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.CoactionConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.HomogeneousIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.SubschemeRestriction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.WeightSpaces
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.OpenRestriction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

section

section

variable {X Y : Scheme.{u}} (ι : Y ⟶ X) [IsOpenImmersion ι]

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.imageAffineOpen (U : Y.affineOpens) : X.affineOpens := ⟨ι ''ᵁ U.1, U.2.image_of_isOpenImmersion ι⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv (U : Y.Opens) : Γ(X, ι ''ᵁ U) ≃+* Γ(Y, U) := (ι.appIso U).commRingCatIsoToRingEquiv

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.restrict (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction Y where
  charts := {U | _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.imageAffineOpen ι U ∈ c.charts}
  coaction U := (AddMonoidAlgebra.mapRingHom ℤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv ι U.1 : Γ(X, ι ''ᵁ U.1) →+* Γ(Y, U.1))).comp
    ((c.coaction (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.imageAffineOpen ι U)).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv ι U.1).symm.toRingHom)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.restrict_coaction_coeff (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (U : Y.affineOpens) (f : Γ(Y, U.1)) (l : ℤ) :
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.restrict ι c).coaction U f).coeff l = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv ι U.1 ((c.coaction (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.imageAffineOpen ι U) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv ι U.1).symm f)).coeff l) := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.restrict]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.restrict_coaction_apply (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (U : Y.affineOpens) (f : Γ(Y, U.1)) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.restrict ι c).coaction U f = AddMonoidAlgebra.mapRingHom ℤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv ι U.1 : Γ(X, ι ''ᵁ U.1) →+* Γ(Y, U.1))
      (c.coaction (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.imageAffineOpen ι U) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv ι U.1).symm f)) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv_symm_map {U V : Y.Opens} (h : V ≤ U) (f : Γ(Y, U)) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv ι V).symm (Y.presheaf.map (homOfLE h).op f) =
      X.presheaf.map (homOfLE (ι.image_mono h)).op ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv ι U).symm f) := by
  have := congrArg (fun φ => φ.hom f) (ι.appIso_inv_naturality (homOfLE h).op)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
  exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv_symm_app {U' : Y.Opens} {V : X.Opens} (h : ι ''ᵁ U' ≤ V) (h' : U' ≤ ι ⁻¹ᵁ V) (z : Γ(X, V)) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv ι U').symm (Y.presheaf.map (homOfLE h').op (ι.app V z)) = X.presheaf.map (homOfLE h).op z := by
  apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv ι U').injective
  rw [RingEquiv.apply_symm_apply]
  have e1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv ι U' (X.presheaf.map (homOfLE h).op z) =
      ι.appLE (ι ''ᵁ U') U' (ι.preimage_image_eq U').ge (X.presheaf.map (homOfLE h).op z) := by
    rw [← ι.appIso_hom']; rfl
  rw [e1]
  have := congrArg (fun φ => φ.hom z) (ι.map_appLE (ι.preimage_image_eq U').ge (homOfLE h).op)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
  rw [this]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv_map {U V : Y.Opens} (h : V ≤ U) (z : Γ(X, ι ''ᵁ U)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv ι V (X.presheaf.map (homOfLE (ι.image_mono h)).op z) = Y.presheaf.map (homOfLE h).op (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv ι U z) := by
  apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv ι V).symm.injective
  rw [RingEquiv.symm_apply_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv_symm_map, RingEquiv.symm_apply_apply]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.preimageAffineOpen (W : X.affineOpens) (hW : (W.1 : Set X) ⊆ Set.range ι.base) : Y.affineOpens :=
  ⟨ι ⁻¹ᵁ W.1, W.2.preimage_of_isOpenImmersion ι (by rw [Scheme.Hom.opensRange]; exact hW)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.imageAffineOpen_preimageAffineOpen (W : X.affineOpens) (hW : (W.1 : Set X) ⊆ Set.range ι.base) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.imageAffineOpen ι (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.preimageAffineOpen ι W hW) = W := by
  apply Subtype.ext
  show ι ''ᵁ ι ⁻¹ᵁ W.1 = W.1
  rw [ι.image_preimage_eq_opensRange_inf, inf_eq_right]
  intro x hx; exact hW hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.mem_image_of_mem {U : Y.Opens} {y : Y} (hy : y ∈ U) : ι.base y ∈ ι ''ᵁ U := ⟨y, hy, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.image_subset_range (U : Y.Opens) : ((ι ''ᵁ U : X.Opens) : Set X) ⊆ Set.range ι.base := by
  rintro _ ⟨y, -, rfl⟩; exact ⟨y, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.preimage_le_of_le_image {U : Y.Opens} {W : X.Opens} (h : W ≤ ι ''ᵁ U) : ι ⁻¹ᵁ W ≤ U := by
  intro x hx
  obtain ⟨x', hx', e⟩ := h hx
  rwa [ι.isOpenEmbedding.injective e] at hx'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.imageAffineOpen_basicOpen (U : Y.affineOpens) (f : Γ(Y, U.1)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.imageAffineOpen ι (Y.affineBasicOpen f) = X.affineBasicOpen (U := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.imageAffineOpen ι U) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv ι U.1).symm f) := by
  apply Subtype.ext
  show ι ''ᵁ Y.basicOpen f = X.basicOpen ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv ι U.1).symm f)
  have e1 : ι ⁻¹ᵁ X.basicOpen ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv ι U.1).symm f) = Y.basicOpen f := by
    rw [Scheme.preimage_basicOpen]
    have := congrArg (fun φ => φ.hom f) (ι.appIso_inv_app U.1)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
    change Y.basicOpen (ι.app (ι ''ᵁ U.1) ((ι.appIso U.1).inv.hom f)) = _
    rw [this, Scheme.basicOpen_res_eq]
  rw [← e1, ι.image_preimage_eq_opensRange_inf, inf_eq_right]
  intro x hx
  obtain ⟨y, -, rfl⟩ := (X.basicOpen_le _) hx
  exact ⟨y, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.restrict_valid (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (hc : c.IsAdmissible)
    (hS : ∀ y : Y, ∃ U ∈ c.charts, ι.base y ∈ U.1 ∧ (U.1 : Set X) ⊆ Set.range ι.base) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.restrict ι c).IsAdmissible := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ := hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨W, hW, hy, hWr⟩ := hS y
    refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.preimageAffineOpen ι W hWr, ?_, hy⟩
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.imageAffineOpen ι (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.preimageAffineOpen ι W hWr) ∈ c.charts
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.imageAffineOpen_preimageAffineOpen]; exact hW
  · intro U₁ hU₁ U₂ hU₂ y hy1 hy2
    obtain ⟨W, hW, hyW, hW1, hW2⟩ := hc2 _ hU₁ _ hU₂ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.mem_image_of_mem ι hy1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.mem_image_of_mem ι hy2)
    have hWr : (W.1 : Set X) ⊆ Set.range ι.base := fun x hx => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.image_subset_range ι U₁.1 (hW1 hx)
    refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.preimageAffineOpen ι W hWr, ?_, hyW, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.preimage_le_of_le_image ι hW1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.preimage_le_of_le_image ι hW2⟩
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.imageAffineOpen ι (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.preimageAffineOpen ι W hWr) ∈ c.charts
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.imageAffineOpen_preimageAffineOpen]; exact hW
  · intro U hU f
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.restrict_coaction_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coeff_mapRingHom_eq_mapRange, Finsupp.sum_mapRange_index (fun _ => rfl), ← map_finsuppSum,
      hc3 _ hU]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv ι U.1).apply_symm_apply f
  · intro U hU f l
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.restrict_coaction_coeff, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.restrict_coaction_apply, RingEquiv.symm_apply_apply, hc4 _ hU]
    refine LaurentPolynomial.ext fun m => ?_
    rw [AddMonoidAlgebra.coeff_mapRingHom, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coeff_single_eq_ite, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coeff_single_eq_ite]
    split_ifs <;> simp
  · intro U hU V hV h f l
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.restrict_coaction_coeff, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.restrict_coaction_coeff, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv_symm_map ι h f, hc5 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.imageAffineOpen ι U) hU (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.imageAffineOpen ι V) hV (ι.image_mono h), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv_map]
  · intro U hU l f hf
    have hg : c.coaction (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.imageAffineOpen ι U) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv ι U.1).symm f) = AddMonoidAlgebra.single l ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv ι U.1).symm f) := by
      refine LaurentPolynomial.ext fun m => ?_
      have hm := congrArg (fun x => x.coeff m) hf
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.restrict_coaction_coeff, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coeff_single_eq_ite] at hm
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coeff_single_eq_ite]
      apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv ι U.1).injective
      rw [hm]; split_ifs <;> simp
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.imageAffineOpen ι (Y.affineBasicOpen f) ∈ c.charts
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.imageAffineOpen_basicOpen]
    exact hc6 _ hU l _ hg

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.mem_weight_restrict (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (U' : Y.affineOpens) (l : ℤ) (s : Γ(Y, U'.1))
    (hs : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv ι U'.1).symm s ∈ c.weight (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.imageAffineOpen ι U') l) : s ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.restrict ι c).weight U' l := by
  show (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.restrict ι c).coaction U' s = AddMonoidAlgebra.single l s
  have hs' : c.coaction (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.imageAffineOpen ι U') ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv ι U'.1).symm s) = AddMonoidAlgebra.single l ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv ι U'.1).symm s) := hs
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.restrict_coaction_apply, hs']
  refine LaurentPolynomial.ext fun m => ?_
  rw [AddMonoidAlgebra.coeff_mapRingHom, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coeff_single_eq_ite, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coeff_single_eq_ite]
  split_ifs <;> simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv_symm_comp_app {Z : Scheme.{u}} (g : X ⟶ Z) {U' : Y.Opens} {V : Z.Opens} (h : ι ''ᵁ U' ≤ g ⁻¹ᵁ V)
    (h' : U' ≤ (ι ≫ g) ⁻¹ᵁ V) (z : Γ(Z, V)) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv ι U').symm (Y.presheaf.map (homOfLE h').op ((ι ≫ g).app V z)) =
      X.presheaf.map (homOfLE h).op (g.app V z) := by
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv_symm_app ι h h' (g.app V z)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv_symm_comp_global {Z : Scheme.{u}} (g : X ⟶ Z) (U' : Y.Opens) (z : Γ(Z, ⊤)) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv ι U').symm (Y.presheaf.map (homOfLE (le_top : U' ≤ ⊤)).op ((ι ≫ g).appTop z)) =
      X.presheaf.map (homOfLE (le_top : ι ''ᵁ U' ≤ ⊤)).op (g.appTop z) := by
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv_symm_app ι le_top le_top (g.appTop z)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.restrict_compatible_comp (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (hc : c.IsAdmissible)
    (hS : ∀ y : Y, ∃ U ∈ c.charts, ι.base y ∈ U.1 ∧ (U.1 : Set X) ⊆ Set.range ι.base)
    {p : ℕ} [Fact p.Prime] (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) {Y0 : Scheme.{u}} (q : Er.EE ⟶ Y0) (g : X ⟶ Er.EE)
    (h : c.IsWeightedOver Er q g) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.restrict ι c).IsWeightedOver Er q (ι ≫ g) := by
  refine ⟨fun y => ?_, fun U U' hU' hh => ?_⟩
  · obtain ⟨W, hW, U, hA, hyW, hle⟩ := h.1 (ι.base y)
    obtain ⟨W0, hW0, hy0, hW0r⟩ := hS y
    obtain ⟨W', hW', hy', h1, h2⟩ := hc.2.1 W hW W0 hW0 _ hyW hy0
    have hW'r : (W'.1 : Set X) ⊆ Set.range ι.base := fun x hx => hW0r (h2 hx)
    refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.preimageAffineOpen ι W' hW'r, ?_, U, hA, hy', ?_⟩
    · show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.imageAffineOpen ι (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.preimageAffineOpen ι W' hW'r) ∈ c.charts
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.imageAffineOpen_preimageAffineOpen]; exact hW'
    · intro x hx
      exact hle (h1 hx)
  · have h' : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.imageAffineOpen ι U').1 ≤ g ⁻¹ᵁ (q ⁻¹ᵁ U.1) := by
      rintro _ ⟨y, hy, rfl⟩; exact hh hy
    obtain ⟨hg, hT, hw⟩ := h.2 U (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.imageAffineOpen ι U') hU' h'
    refine ⟨fun g0 => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.mem_weight_restrict ι c U' 0 _ ?_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.mem_weight_restrict ι c U' 1 _ ?_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.mem_weight_restrict ι c U' _ _ ?_⟩
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv_symm_comp_app ι g h' hh]; exact hg g0
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv_symm_comp_global]; exact hT
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv_symm_comp_global]; exact hw

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.restrict_isHomogeneous_comap (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (I : X.IdealSheafData) (hI : c.IsHomogeneousIdeal I) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.restrict ι c).IsHomogeneousIdeal (I.comap ι) := by
  intro U' hU' s hs l
  have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.comap_ideal_on_affine X Y ι I (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.imageAffineOpen ι U') U' (ι.preimage_image_eq U'.1).ge
  have e2 : (ι.appLE (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.imageAffineOpen ι U').1 U'.1 (ι.preimage_image_eq U'.1).ge).hom =
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.sectionsImageEquiv ι U'.1 : Γ(X, ι ''ᵁ U'.1) →+* Γ(Y, U'.1)) := by
    rw [← ι.appIso_hom']; rfl
  rw [e, e2, Ideal.map_comap_of_equiv] at hs ⊢
  rw [Ideal.mem_comap] at hs ⊢
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.restrict_coaction_coeff, RingEquiv.symm_apply_apply]
  exact hI _ hU' _ hs l

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.coaction_restricts_to_open_subscheme : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.CoactionRestrictsToOpen.{u} := by
  intro X Y ι hι c hc hS
  exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.restrict ι c, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.restrict_valid ι c hc hS, fun p _ Er Y0 q g h => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.restrict_compatible_comp ι c hc hS Er q g h,
    fun I hI => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.restrict_isHomogeneous_comap ι c I hI⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.OpenRestriction.OpenRestriction

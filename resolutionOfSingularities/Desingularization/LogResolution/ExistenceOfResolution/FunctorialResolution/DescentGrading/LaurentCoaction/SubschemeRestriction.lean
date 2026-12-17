import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.WeightSpaces
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.SubschemeRestriction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.section_eq_of_locally_eq {Y : Scheme.{u}} (O : Y.Opens) (s t : Γ(Y, O))
    (h : ∀ y ∈ O, ∃ (O' : Y.Opens) (hO : O' ≤ O), y ∈ O' ∧
      Y.presheaf.map (homOfLE hO).op s = Y.presheaf.map (homOfLE hO).op t) : s = t := by
  refine TopCat.Presheaf.section_ext Y.sheaf O s t fun y hy => ?_
  obtain ⟨O', hO, hy', he⟩ := h y hy
  have h1 := Y.presheaf.germ_res_apply (homOfLE hO) y hy' s
  have h2 := Y.presheaf.germ_res_apply (homOfLE hO) y hy' t
  change Y.presheaf.germ O y hy s = Y.presheaf.germ O y hy t
  rw [← h1, ← h2, he]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.map_appLE_of_le {X Y : Scheme.{u}} (f : Y ⟶ X) {A B : X.Opens} (hAB : A ≤ B) {O W' : Y.Opens}
    (hOW : O ≤ W') (hW : W' ≤ f ⁻¹ᵁ B) (hO : O ≤ f ⁻¹ᵁ A) (x : Γ(X, B)) :
    Y.presheaf.map (homOfLE hOW).op (f.appLE B W' hW x) =
      f.appLE A O hO (X.presheaf.map (homOfLE hAB).op x) := by
  have h1 := congrArg (fun φ => φ.hom x) (f.appLE_map hW (homOfLE hOW).op)
  have h2 := congrArg (fun φ => φ.hom x) (f.map_appLE hO (homOfLE hAB).op)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1 h2
  rw [h1, h2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.map_map_of_eq {Y : Scheme.{u}} {A B : Y.Opens} (h : A = B) (x : Γ(Y, A)) :
    Y.presheaf.map (homOfLE h.le).op (Y.presheaf.map (homOfLE h.ge).op x) = x := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rw [show (homOfLE h.ge).op ≫ (homOfLE h.le).op = 𝟙 (Opposite.op A) from
    Quiver.Hom.unop_inj (Subsingleton.elim _ _), CategoryTheory.Functor.map_id]
  rfl

variable {W : Scheme.{u}}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction (I : W.IdealSheafData) (V : W.affineOpens) (W' : I.subscheme.Opens)
    (h : W' = I.subschemeι ⁻¹ᵁ V.1) : Γ(W, V.1) →+* Γ(I.subscheme, W') :=
  (I.subschemeι.appLE V.1 W' h.le).hom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction_apply (I : W.IdealSheafData) (V : W.affineOpens) (W' : I.subscheme.Opens)
    (h : W' = I.subschemeι ⁻¹ᵁ V.1) (g : Γ(W, V.1)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction I V W' h g = I.subscheme.presheaf.map (homOfLE h.le).op (I.subschemeι.app V.1 g) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction_surjective (I : W.IdealSheafData) (V : W.affineOpens) (W' : I.subscheme.Opens)
    (h : W' = I.subschemeι ⁻¹ᵁ V.1) : Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction I V W' h) := by
  intro y
  obtain ⟨x, hx⟩ := I.subschemeι_app_surjective V (I.subscheme.presheaf.map (homOfLE h.ge).op y)
  refine ⟨x, ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction_apply, hx, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.map_map_of_eq h]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction_ker (I : W.IdealSheafData) (V : W.affineOpens) (W' : I.subscheme.Opens)
    (h : W' = I.subschemeι ⁻¹ᵁ V.1) : RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction I V W' h) = I.ideal V := by
  ext x
  rw [RingHom.mem_ker, ← I.ker_subschemeι_app V, RingHom.mem_ker, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction_apply]
  constructor
  · intro hx
    have := congrArg (I.subscheme.presheaf.map (homOfLE h.ge).op) hx
    rwa [map_zero, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.map_map_of_eq h.symm] at this
  · intro hx
    change I.subscheme.presheaf.map _ ((I.subschemeι.app V.1).hom x) = 0
    rw [hx, map_zero]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coactionOnSubscheme (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction W) (I : W.IdealSheafData) (V : W.affineOpens) (W' : I.subscheme.Opens)
    (h : W' = I.subschemeι ⁻¹ᵁ V.1) (hk : ∀ g ∈ I.ideal V, ∀ l : ℤ, (c.coaction V g).coeff l ∈ I.ideal V) :
    Γ(I.subscheme, W') →+* LaurentPolynomial Γ(I.subscheme, W') :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction I V W' h).liftOfRightInverse (Function.surjInv (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction_surjective I V W' h))
    (Function.rightInverse_surjInv _)
    ⟨(AddMonoidAlgebra.mapRingHom ℤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction I V W' h)).comp (c.coaction V), by
      intro x hx
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction_ker] at hx
      rw [RingHom.mem_ker]
      refine LaurentPolynomial.ext fun l => ?_
      rw [RingHom.comp_apply, AddMonoidAlgebra.coeff_mapRingHom]
      have : (c.coaction V x).coeff l ∈ RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction I V W' h) := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction_ker]; exact hk x hx l
      rw [RingHom.mem_ker] at this
      rw [this]; rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coactionOnSubscheme_subschemeRestriction (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction W) (I : W.IdealSheafData) (V : W.affineOpens) (W' : I.subscheme.Opens)
    (h : W' = I.subschemeι ⁻¹ᵁ V.1) (hk : ∀ g ∈ I.ideal V, ∀ l : ℤ, (c.coaction V g).coeff l ∈ I.ideal V)
    (g : Γ(W, V.1)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coactionOnSubscheme c I V W' h hk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction I V W' h g) = AddMonoidAlgebra.mapRingHom ℤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction I V W' h) (c.coaction V g) :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction I V W' h).liftOfRightInverse_comp_apply _ _ _ g

open scoped Classical in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.restrictToSubscheme (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction W) (I : W.IdealSheafData) (hI : c.IsHomogeneousIdeal I) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction I.subscheme where
  charts := {W' | ∃ V ∈ c.charts, W'.1 = I.subschemeι ⁻¹ᵁ V.1}
  coaction W' := if h : ∃ V ∈ c.charts, W'.1 = I.subschemeι ⁻¹ᵁ V.1 then
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coactionOnSubscheme c I h.choose W'.1 h.choose_spec.2 (hI _ h.choose_spec.1) else LaurentPolynomial.C

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.restrictToSubscheme_coaction (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction W) (I : W.IdealSheafData) (hI : c.IsHomogeneousIdeal I) (W' : I.subscheme.affineOpens)
    (hW' : ∃ V ∈ c.charts, W'.1 = I.subschemeι ⁻¹ᵁ V.1) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.restrictToSubscheme c I hI).coaction W' = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coactionOnSubscheme c I hW'.choose W'.1 hW'.choose_spec.2 (hI _ hW'.choose_spec.1) :=
  dif_pos hW'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.restrictToSubscheme_coeff_appLE (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction W) (hc : c.IsAdmissible) (I : W.IdealSheafData) (hI : c.IsHomogeneousIdeal I)
    (V₁ : W.affineOpens) (hV₁ : V₁ ∈ c.charts) (W' : I.subscheme.affineOpens) (hWm : W' ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.restrictToSubscheme c I hI).charts)
    (hle : W'.1 ≤ I.subschemeι ⁻¹ᵁ V₁.1) (g : Γ(W, V₁.1)) (l : ℤ) :
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.restrictToSubscheme c I hI).coaction W' (I.subschemeι.appLE V₁.1 W'.1 hle g)).coeff l =
      I.subschemeι.appLE V₁.1 W'.1 hle ((c.coaction V₁ g).coeff l) := by
  have hW' : ∃ V ∈ c.charts, W'.1 = I.subschemeι ⁻¹ᵁ V.1 := hWm
  obtain ⟨-, hc2, -, -, hc5, -⟩ := hc
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.restrictToSubscheme_coaction c I hI W' hW']
  have hV₀ := hW'.choose_spec.1
  have e₀ := hW'.choose_spec.2
  obtain ⟨g₀, hg₀⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction_surjective I hW'.choose W'.1 e₀ (I.subschemeι.appLE V₁.1 W'.1 hle g)
  rw [← hg₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coactionOnSubscheme_subschemeRestriction, AddMonoidAlgebra.coeff_mapRingHom]
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.section_eq_of_locally_eq
  intro y hy
  have hy0 : I.subschemeι y ∈ hW'.choose.1 := by
    have : y ∈ I.subschemeι ⁻¹ᵁ hW'.choose.1 := e₀ ▸ hy
    exact this
  have hy1 : I.subschemeι y ∈ V₁.1 := hle hy
  obtain ⟨V₃, hV₃, hy3, h30, h31⟩ := hc2 _ hV₀ V₁ hV₁ _ hy0 hy1
  have hO : I.subschemeι ⁻¹ᵁ V₃.1 ≤ W'.1 := e₀ ▸ (fun x hx => h30 hx)
  refine ⟨I.subschemeι ⁻¹ᵁ V₃.1, hO, hy3, ?_⟩
  have r0 := fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.map_appLE_of_le I.subschemeι h30 hO e₀.le le_rfl x
  have r1 := fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.map_appLE_of_le I.subschemeι h31 hO hle le_rfl x
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction, r0, r1, ← hc5 _ hV₀ V₃ hV₃ h30, ← hc5 V₁ hV₁ V₃ hV₃ h31]
  rw [Scheme.Hom.appLE_eq_app]
  have hd : W.presheaf.map (homOfLE h30).op g₀ - W.presheaf.map (homOfLE h31).op g ∈ I.ideal V₃ := by
    rw [← I.ker_subschemeι_app V₃, RingHom.mem_ker, map_sub, sub_eq_zero]
    have a0 := r0 g₀
    have a1 := r1 g
    rw [Scheme.Hom.appLE_eq_app] at a0 a1
    rw [← a0, ← a1]
    exact congrArg _ hg₀
  have hd' := hI V₃ hV₃ _ hd l
  rw [← I.ker_subschemeι_app V₃, RingHom.mem_ker] at hd'
  have : c.weightProjection V₃ l (W.presheaf.map (homOfLE h30).op g₀) - c.weightProjection V₃ l (W.presheaf.map (homOfLE h31).op g) =
      c.weightProjection V₃ l (W.presheaf.map (homOfLE h30).op g₀ - W.presheaf.map (homOfLE h31).op g) := (map_sub _ _ _).symm
  rw [← sub_eq_zero, ← map_sub]
  exact (congrArg _ this).trans hd'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.map_appLE {X Y : Scheme.{u}} (f : Y ⟶ X) {B : X.Opens} {O W' : Y.Opens}
    (hOW : O ≤ W') (hW : W' ≤ f ⁻¹ᵁ B) (x : Γ(X, B)) :
    Y.presheaf.map (homOfLE hOW).op (f.appLE B W' hW x) = f.appLE B O (hOW.trans hW) x := by
  have h1 := congrArg (fun φ => φ.hom x) (f.appLE_map hW (homOfLE hOW).op)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h1
  exact h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coeff_mapRingHom_eq_mapRange {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (x : LaurentPolynomial R) :
    (AddMonoidAlgebra.mapRingHom ℤ φ x).coeff = x.coeff.mapRange φ (map_zero φ) := by
  ext l; simp [AddMonoidAlgebra.coeff_mapRingHom]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.restrictToSubscheme_isAdmissible (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction W) (hc : c.IsAdmissible) (I : W.IdealSheafData) (hI : c.IsHomogeneousIdeal I) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.restrictToSubscheme c I hI).IsAdmissible := by
  have hc' := hc
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ := hc'
  have hpi : ∀ (W' : I.subscheme.affineOpens) (hW' : ∃ V ∈ c.charts, W'.1 = I.subschemeι ⁻¹ᵁ V.1)
      (g : Γ(W, hW'.choose.1)),
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.restrictToSubscheme c I hI).coaction W' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction I hW'.choose W'.1 hW'.choose_spec.2 g) =
        AddMonoidAlgebra.mapRingHom ℤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction I hW'.choose W'.1 hW'.choose_spec.2) (c.coaction _ g) := by
    intro W' hW' g
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.restrictToSubscheme_coaction c I hI W' hW', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coactionOnSubscheme_subschemeRestriction]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨V, hV, hy⟩ := hc1 (I.subschemeι y)
    exact ⟨⟨I.subschemeι ⁻¹ᵁ V.1, V.2.preimage _⟩, ⟨V, hV, rfl⟩, hy⟩
  · rintro W₁ ⟨V₁, hV₁, e₁⟩ W₂ ⟨V₂, hV₂, e₂⟩ y hy1 hy2
    have h1 : I.subschemeι y ∈ V₁.1 := by have : y ∈ I.subschemeι ⁻¹ᵁ V₁.1 := e₁ ▸ hy1; exact this
    have h2 : I.subschemeι y ∈ V₂.1 := by have : y ∈ I.subschemeι ⁻¹ᵁ V₂.1 := e₂ ▸ hy2; exact this
    obtain ⟨V₃, hV₃, hy3, h31, h32⟩ := hc2 V₁ hV₁ V₂ hV₂ _ h1 h2
    refine ⟨⟨I.subschemeι ⁻¹ᵁ V₃.1, V₃.2.preimage _⟩, ⟨V₃, hV₃, rfl⟩, hy3, ?_, ?_⟩
    · rw [e₁]; exact fun x hx => h31 hx
    · rw [e₂]; exact fun x hx => h32 hx
  · intro W' hWm f
    have hW' : ∃ V ∈ c.charts, W'.1 = I.subschemeι ⁻¹ᵁ V.1 := hWm
    obtain ⟨g, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction_surjective I hW'.choose W'.1 hW'.choose_spec.2 f
    rw [hpi W' hW' g, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coeff_mapRingHom_eq_mapRange, Finsupp.sum_mapRange_index (fun _ => rfl), ← map_finsuppSum,
      hc3 _ hW'.choose_spec.1 g]
  · intro W' hWm f l
    have hW' : ∃ V ∈ c.charts, W'.1 = I.subschemeι ⁻¹ᵁ V.1 := hWm
    obtain ⟨g, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction_surjective I hW'.choose W'.1 hW'.choose_spec.2 f
    rw [hpi W' hW' g, AddMonoidAlgebra.coeff_mapRingHom, hpi W' hW', hc4 _ hW'.choose_spec.1 g l]
    refine LaurentPolynomial.ext fun m => ?_
    rw [AddMonoidAlgebra.coeff_mapRingHom, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coeff_single_eq_ite, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coeff_single_eq_ite]
    split_ifs <;> simp
  · intro W₁ hW₁ W₂ hW₂ h f l
    have hW₁' : ∃ V ∈ c.charts, W₁.1 = I.subschemeι ⁻¹ᵁ V.1 := hW₁
    obtain ⟨g, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction_surjective I hW₁'.choose W₁.1 hW₁'.choose_spec.2 f
    have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.map_appLE I.subschemeι h hW₁'.choose_spec.2.le
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction, e, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.restrictToSubscheme_coeff_appLE c hc I hI _ hW₁'.choose_spec.1 W₂ hW₂,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.restrictToSubscheme_coeff_appLE c hc I hI _ hW₁'.choose_spec.1 W₁ hW₁, e]
  · intro W' hWm l f hf
    have hW' : ∃ V ∈ c.charts, W'.1 = I.subschemeι ⁻¹ᵁ V.1 := hWm
    obtain ⟨g, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction_surjective I hW'.choose W'.1 hW'.choose_spec.2 f
    have hV₀ := hW'.choose_spec.1
    have e₀ := hW'.choose_spec.2
    have hg' : c.coaction hW'.choose ((c.coaction hW'.choose g).coeff l) =
        AddMonoidAlgebra.single l ((c.coaction hW'.choose g).coeff l) := hc4 _ hV₀ g l
    have hpg : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction I hW'.choose W'.1 e₀ ((c.coaction hW'.choose g).coeff l) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction I hW'.choose W'.1 e₀ g := by
      have h7 : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.restrictToSubscheme c I hI).coaction W' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction I hW'.choose W'.1 e₀ g)).coeff l =
          (AddMonoidAlgebra.single l (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.subschemeRestriction I hW'.choose W'.1 e₀ g)).coeff l := by rw [hf]
      rw [hpi W' hW' g, AddMonoidAlgebra.coeff_mapRingHom, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coeff_single_eq_ite, if_pos rfl] at h7
      exact h7
    refine ⟨W.affineBasicOpen ((c.coaction hW'.choose g).coeff l), hc6 _ hV₀ l _ hg', ?_⟩
    rw [← hpg]
    change I.subscheme.basicOpen (I.subscheme.presheaf.map (homOfLE e₀.le).op
      (I.subschemeι.app hW'.choose.1 ((c.coaction hW'.choose g).coeff l))) =
      I.subschemeι ⁻¹ᵁ W.basicOpen ((c.coaction hW'.choose g).coeff l)
    rw [Scheme.basicOpen_res, ← Scheme.preimage_basicOpen, inf_eq_right.mpr]
    exact le_of_le_of_eq (fun x hx => W.basicOpen_le _ hx) e₀.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.restrictToSubscheme_isEquivariant (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction W) (hc : c.IsAdmissible) (I : W.IdealSheafData) (hI : c.IsHomogeneousIdeal I) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.IsEquivariant c (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.restrictToSubscheme c I hI) I.subschemeι := by
  refine ⟨?_, ?_⟩
  · intro y
    obtain ⟨V, hV, hy⟩ := hc.1 (I.subschemeι y)
    exact ⟨⟨I.subschemeι ⁻¹ᵁ V.1, V.2.preimage _⟩, ⟨V, hV, rfl⟩, V, hV, hy, le_rfl⟩
  · intro U hU U' hU' h s l
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.restrictToSubscheme_coeff_appLE c hc I hI U hU U' hU' h s l

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.restricted_coaction_exists_of_homogeneous {p : ℕ} [Fact p.Prime] (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.IdealHomogeneousUnderCoaction.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.RestrictedCoactionExists.{u} p := by
  intro Tr κ E Er q t U hH cW hcW hcWu
  have hI := h Tr κ E Er q t U hH cW hcW hcWu
  exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.restrictToSubscheme cW U.Ifff hI, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.restrictToSubscheme_isAdmissible cW hcW U.Ifff hI, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.restrictToSubscheme_isEquivariant cW hcW U.Ifff hI⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.SubschemeRestriction

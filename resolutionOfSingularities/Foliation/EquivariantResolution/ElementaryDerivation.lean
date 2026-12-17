import Mathlib
import Foliation.Statement.EquivariantResolutionHypothesis
namespace Foliation.Statement.SchemeDerivation end Foliation.Statement.SchemeDerivation

universe u

open AlgebraicGeometry CategoryTheory Opposite

namespace Foliation.EquivariantResolution

open Statement

def IsElementaryDerivation {k : Type u} [CommRing k] {A : Type u} [CommRing A] (φ : k →+* A) (d : A → A) : Prop :=
  (∀ a b, d (a + b) = d a + d b) ∧ (∀ a b, d (a * b) = a * d b + b * d a) ∧ (∀ c, d (φ c) = 0)

theorem derivation_exists_iff_isElementaryDerivation {k : Type u} [CommRing k] {A : Type u} [CommRing A] (φ : k →+* A) (d : A → A) :
    (letI := φ.toAlgebra; ∃ D : Derivation k A A, ⇑D = d) ↔ IsElementaryDerivation φ d := by
  let _ := φ.toAlgebra
  constructor
  · rintro ⟨D, rfl⟩
    refine ⟨fun a b => map_add D a b, fun a b => ?_, fun c => ?_⟩
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    · have : φ c = algebraMap k A c := rfl
      rw [this, Derivation.map_algebraMap]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨{ toFun := d, map_add' := h1, map_smul' := ?_, map_one_eq_zero' := ?_, leibniz' := ?_ }, rfl⟩
    · intro c a
      simp only [RingHom.id_apply]
      rw [Algebra.smul_def, Algebra.smul_def, h2, show d (algebraMap k A c) = 0 from h3 c, mul_zero, add_zero]
    · show d 1 = 0
      rw [← map_one φ, h3]
    · intro a b
      show d (a * b) = a • d b + b • d a
      rw [smul_eq_mul, smul_eq_mul, h2]

theorem _root_.Foliation.Statement.SchemeDerivation.isElementaryDerivation_der {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
    (θ : SchemeDerivation k X p) (U : X.affineOpens) :
    IsElementaryDerivation (Hironaka.sectionsAlgebraMap k p U.1) (θ.der U) :=
  (derivation_exists_iff_isElementaryDerivation _ _).mp (θ.isDerivation U)

theorem _root_.Foliation.Statement.SchemeDerivation.ext_of_der_eq {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
    {θ θ' : SchemeDerivation k X p} (h : ∀ U a, θ.der U a = θ'.der U a) : θ = θ' := by
  cases θ; cases θ'
  congr
  funext U a
  exact h U a

theorem presheafMap_presheafMap_homOfLE {X : Scheme.{u}} {U V W : X.Opens} (h₁ : V ≤ U) (h₂ : W ≤ V) (a : Γ(X, U)) :
    (X.presheaf.map (homOfLE h₂).op).hom ((X.presheaf.map (homOfLE h₁).op).hom a) =
      (X.presheaf.map (homOfLE (h₂.trans h₁)).op).hom a := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

theorem presheafMap_homOfLE_self {X : Scheme.{u}} {U : X.Opens} (h : U ≤ U) (a : Γ(X, U)) :
    (X.presheaf.map (homOfLE h).op).hom a = a := by
  rw [show (homOfLE h) = 𝟙 U from rfl, op_id, X.presheaf.map_id]
  rfl

theorem sections_ext_of_locally_eq {X : Scheme.{u}} {V : X.Opens} (s t : Γ(X, V))
    (h : ∀ x ∈ V, ∃ (W : X.Opens) (hW : W ≤ V), x ∈ W ∧
      (X.presheaf.map (homOfLE hW).op).hom s = (X.presheaf.map (homOfLE hW).op).hom t) : s = t := by
  choose W hW hxW hst using h
  let U : {x // x ∈ V} → X.Opens := fun x => W x.1 x.2
  exact TopCat.Sheaf.eq_of_locally_eq' X.sheaf U V (fun x => homOfLE (hW x.1 x.2))
    (fun x hx => TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxW x hx⟩) s t (fun x => hst x.1 x.2)

theorem exists_affineOpen_mem_le {X : Scheme.{u}} {O : X.Opens} {x : X} (hx : x ∈ O) :
    ∃ W : X.affineOpens, x ∈ W.1 ∧ W.1 ≤ O := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWO⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx O.isOpen
  exact ⟨⟨W, hW⟩, hxW, hWO⟩

theorem exists_section_glue_of_cover {X : Scheme.{u}} {V : X.Opens} {ι : Type u} (U : ι → X.Opens) (hUV : ∀ i, U i ≤ V)
    (hcov : ∀ x ∈ V, ∃ i, x ∈ U i) (t : ∀ i, Γ(X, U i))
    (hc : ∀ i j, ∀ x ∈ U i ⊓ U j, ∃ (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j), x ∈ W ∧
      (X.presheaf.map (homOfLE hi).op).hom (t i) = (X.presheaf.map (homOfLE hj).op).hom (t j)) :
    ∃ s : Γ(X, V), ∀ i, (X.presheaf.map (homOfLE (hUV i)).op).hom s = t i := by
  have e1 : ∀ {A B C : X.Opens} (f : B ⟶ A) (g : C ⟶ B) (a : Γ(X, A)),
      (X.presheaf.map g.op).hom ((X.presheaf.map f.op).hom a) =
        (X.presheaf.map (homOfLE ((g ≫ f).le)).op).hom a := by
    intros
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  have hcompat : TopCat.Presheaf.IsCompatible X.sheaf.1 U t := by
    intro i j
    apply sections_ext_of_locally_eq
    intro x hx
    obtain ⟨W, hi, hj, hxW, h⟩ := hc i j x hx
    refine ⟨W, le_inf hi hj, hxW, ?_⟩
    erw [e1, e1]
    exact h
  obtain ⟨s, hs, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf U V (fun i => homOfLE (hUV i))
    (fun x hx => TopologicalSpace.Opens.mem_iSup.mpr (hcov x hx)) t hcompat
  exact ⟨s, hs⟩

theorem appLE_sectionsAlgebraMap (k : Type u) [CommRing k] {X Y : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    (f : Y ⟶ X) {U : X.Opens} {V : Y.Opens} (h : V ≤ f ⁻¹ᵁ U) (c : k) :
    (f.appLE U V h).hom (Hironaka.sectionsAlgebraMap k p U c) =
      Hironaka.sectionsAlgebraMap k (f ≫ p) V c := by
  simp only [Hironaka.sectionsAlgebraMap_eq]
  rw [← CommRingCat.comp_apply, Category.assoc, Scheme.Hom.appLE_comp_appLE]

theorem der_ext_of_localization {S S' N : Type u} [CommRing S] [CommRing S'] [CommRing N] (ι : S →+* S')
    (ρ : S' →+* N) (M : Submonoid S) (hsurj : ∀ z : S', ∃ a : S, ∃ m ∈ M, z * ι m = ι a)
    (hunit : ∀ m ∈ M, IsUnit (ι m)) (d₁ d₂ : S' → N)
    (h₁ : ∀ x y, d₁ (x * y) = ρ x * d₁ y + ρ y * d₁ x) (h₂ : ∀ x y, d₂ (x * y) = ρ x * d₂ y + ρ y * d₂ x)
    (h : ∀ s, d₁ (ι s) = d₂ (ι s)) (z : S') : d₁ z = d₂ z := by
  obtain ⟨a, m, hm, hz⟩ := hsurj z
  have e1 := h₁ z (ι m)
  have e2 := h₂ z (ι m)
  rw [hz] at e1 e2
  have key : ρ (ι m) * d₁ z = ρ (ι m) * d₂ z := by
    have := e1.symm.trans ((h a).trans e2)
    rw [h m] at this
    exact add_left_cancel this
  exact ((hunit m hm).map ρ).mul_left_cancel key

theorem mem_idealSheafData_ideal_of_locally_mem {X : Scheme.{u}} (J : X.IdealSheafData) (U : X.affineOpens) (s : Γ(X, U.1))
    (h : ∀ x ∈ U.1, ∃ (W : X.affineOpens) (hW : W.1 ≤ U.1), x ∈ W.1 ∧
      (X.presheaf.map (homOfLE hW).op).hom s ∈ J.ideal W) : s ∈ J.ideal U := by
  refine U.2.mem_ideal_iff.mpr fun x hx => ?_
  obtain ⟨W, hW, hxW, hs⟩ := h x hx
  have e1 : X.presheaf.germ U.1 x hx s =
      X.presheaf.germ W.1 x hxW ((X.presheaf.map (homOfLE hW).op).hom s) := by
    rw [← CommRingCat.comp_apply, X.presheaf.germ_res]
  have e2 : (J.ideal U).map (X.presheaf.germ U.1 x hx).hom =
      (J.ideal W).map (X.presheaf.germ W.1 x hxW).hom := by
    rw [← J.map_ideal (show W ≤ U from hW), Ideal.map_map, ← CommRingCat.hom_comp]
    erw [X.presheaf.germ_res]
  rw [e1, e2]
  exact Ideal.mem_map_of_mem _ hs

theorem presheafMap_appLE {X Y : Scheme.{u}} (f : Y ⟶ X) {U : X.Opens} {V V' : Y.Opens} (e : V ≤ f ⁻¹ᵁ U)
    (h : V' ≤ V) (x : Γ(X, U)) :
    (Y.presheaf.map (homOfLE h).op).hom ((f.appLE U V e).hom x) = (f.appLE U V' (h.trans e)).hom x := by
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]

theorem commRingCatIso_inv_hom_apply {A B : CommRingCat.{u}} (e : A ≅ B) (x : A) : e.inv.hom (e.hom.hom x) = x := by
  rw [← CommRingCat.comp_apply, e.hom_inv_id]
  rfl

theorem commRingCatIso_hom_inv_apply {A B : CommRingCat.{u}} (e : A ≅ B) (x : B) : e.hom.hom (e.inv.hom x) = x := by
  rw [← CommRingCat.comp_apply, e.inv_hom_id]
  rfl

theorem der_mem_ideal_map_of_lift {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (J : Ideal A) (dA : A → A)
    (dB : B → B) (hadd : ∀ x y, dB (x + y) = dB x + dB y) (hmul : ∀ x y, dB (x * y) = x * dB y + y * dB x)
    (hφ : ∀ a, dB (φ a) = φ (dA a)) (hJ : ∀ a ∈ J, dA a ∈ J) : ∀ c ∈ J.map φ, dB c ∈ J.map φ := by
  intro c hc
  have h0 : dB 0 = 0 := by simpa using hadd 0 0
  have hc' : c ∈ Ideal.span (φ '' J) := hc
  clear hc
  induction hc' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    rw [hφ]
    exact Ideal.mem_map_of_mem _ (hJ a ha)
  | zero => rw [h0]; exact zero_mem _
  | add x y _ _ hx hy => rw [hadd]; exact add_mem hx hy
  | smul r x hxs hx =>
    rw [smul_eq_mul, hmul]
    exact add_mem (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ (show x ∈ J.map φ from hxs))

end Foliation.EquivariantResolution

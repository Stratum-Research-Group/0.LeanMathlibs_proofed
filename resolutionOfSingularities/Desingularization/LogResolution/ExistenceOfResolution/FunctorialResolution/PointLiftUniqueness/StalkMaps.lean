import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.StalkMaps
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.globalSections_specMap_comp_fromSpecStalk {X : Scheme.{u}} (x : X) {K : Type u} [CommRing K]
    (ψ : X.presheaf.stalk x →+* K) (t : Γ(X, ⊤)) :
    (Spec.map (CommRingCat.ofHom ψ) ≫ X.fromSpecStalk x).appTop t =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv (ψ (X.presheaf.germ ⊤ x trivial t)) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.fromSpecStalk_appTop]
  simp only [CommRingCat.comp_apply]
  have e : (Spec (X.presheaf.stalk x)).presheaf.map
      (homOfLE (le_top : (⊤ : (Spec (X.presheaf.stalk x)).Opens) ≤ ⊤)).op = 𝟙 _ := by
    rw [show homOfLE (le_top : (⊤ : (Spec (X.presheaf.stalk x)).Opens) ≤ ⊤) = 𝟙 _ from rfl, op_id,
      CategoryTheory.Functor.map_id]
  rw [e, CommRingCat.id_apply]
  rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.stalkHom_eq_of_comp_openImmersion {X Y : Scheme.{u}} (ρ : X ⟶ Y) (O : X.Opens) [IsOpenImmersion (O.ι ≫ ρ)] (x : X)
    {R : Type u} [CommRing R] [IsDomain R] (ψ φ : X.presheaf.stalk x →+* R)
    (hρ : Spec.map (CommRingCat.ofHom ψ) ≫ X.fromSpecStalk x ≫ ρ =
      Spec.map (CommRingCat.ofHom φ) ≫ X.fromSpecStalk x ≫ ρ)
    (t : Γ(X, ⊤)) (htO : X.basicOpen t ≤ O) (ht : ψ (X.presheaf.germ ⊤ x trivial t) ≠ 0)
    (ht' : φ (X.presheaf.germ ⊤ x trivial t) ≠ 0) : ψ = φ := by
  let K := FractionRing R
  let a : R →+* K := algebraMap R K
  have ha : Function.Injective a := IsFractionRing.injective R K
  let m : (X.presheaf.stalk x →+* R) → (Spec (CommRingCat.of K) ⟶ X) := fun χ =>
    Spec.map (CommRingCat.ofHom (a.comp χ)) ≫ X.fromSpecStalk x
  have hsplit : ∀ χ : X.presheaf.stalk x →+* R, m χ =
      Spec.map (CommRingCat.ofHom a) ≫ Spec.map (CommRingCat.ofHom χ) ≫ X.fromSpecStalk x := by
    intro χ
    simp only [m, ← Category.assoc, ← Spec.map_comp]
    rfl
  have hm : m ψ ≫ ρ = m φ ≫ ρ := by
    rw [hsplit, hsplit, Category.assoc, Category.assoc, Category.assoc, Category.assoc, hρ]
  have hrange : ∀ χ : X.presheaf.stalk x →+* R, χ (X.presheaf.germ ⊤ x trivial t) ≠ 0 →
      Set.range (m χ).base ⊆ Set.range O.ι.base := by
    intro χ hχ
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    apply htO
    have h1 : (m χ) ⁻¹ᵁ X.basicOpen t = ⊤ := by
      rw [Scheme.preimage_basicOpen_top, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.globalSections_specMap_comp_fromSpecStalk]
      apply Scheme.basicOpen_of_isUnit
      apply (isUnit_map_iff (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.symm _).2
      exact (IsUnit.mk0 _ ((map_ne_zero_iff _ ha).2 hχ))
    have : y ∈ (m χ) ⁻¹ᵁ X.basicOpen t := by rw [h1]; trivial
    exact this
  have e1 := IsOpenImmersion.lift_fac O.ι (m ψ) (hrange ψ ht)
  have e2 := IsOpenImmersion.lift_fac O.ι (m φ) (hrange φ ht')
  have hl : IsOpenImmersion.lift O.ι (m ψ) (hrange ψ ht) =
      IsOpenImmersion.lift O.ι (m φ) (hrange φ ht') := by
    rw [← cancel_mono (O.ι ≫ ρ), ← Category.assoc, ← Category.assoc, e1, e2, hm]
  have hmm : m ψ = m φ := by rw [← e1, ← e2, hl]
  have h2 : Spec.map (CommRingCat.ofHom (a.comp ψ)) = Spec.map (CommRingCat.ofHom (a.comp φ)) :=
    (cancel_mono (X.fromSpecStalk x)).1 hmm
  have h3 := Spec.map_injective h2
  ext b
  apply ha
  have := congrArg (fun f => f.hom b) h3
  simpa using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.specMap_comp_fromSpecStalk_eq_of_pointHom {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p]
    [PerfectRing O p]
    {V : Scheme.{u}} (U0 : V.affineOpens) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (hU : ∀ z, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base z ∈ U0.1) (y : V) (hy : y ∈ U0.1)
    (α : V.presheaf.stalk y →+* (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}))
    (hα : ∀ s, α (V.presheaf.germ U0.1 y hy s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U0 χ j hU s) :
    Spec.map (CommRingCat.ofHom α) ≫ V.fromSpecStalk y = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j := by
  rw [← (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.isAffineOpen_coe U0).fromSpecStalk_eq_fromSpecStalk hy, IsAffineOpen.fromSpecStalk,
    ← Category.assoc, ← Spec.map_comp]
  have e : V.presheaf.germ U0.1 y hy ≫ CommRingCat.ofHom α =
      CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom U0 χ j hU) := by
    ext s
    exact hα s
  erw [e]
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.pointRingHom, CommRingCat.ofHom_hom, Spec.map_preimage]
  exact IsOpenImmersion.lift_fac _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.specMap_comp_fromSpecStalk_eq_of_openImmersion {V : Scheme.{u}} {Rc : CommRingCat.{u}} (c : Spec Rc ⟶ V)
    [IsOpenImmersion c]
    (z' : Spec Rc) (z : V) (hz' : c.base z' = z) (hz : z ∈ c ''ᵁ ⊤) {B : Type u} [CommRing B]
    (β : V.presheaf.stalk z →+* B) (γ : Rc →+* B)
    (hβ : ∀ r : Rc, β (V.presheaf.germ (c ''ᵁ ⊤) z hz ((c.appIso ⊤).inv ((Scheme.ΓSpecIso Rc).inv r))) = γ r) :
    Spec.map (CommRingCat.ofHom β) ≫ V.fromSpecStalk z = Spec.map (CommRingCat.ofHom γ) ≫ c := by
  subst hz'
  have hsm := Scheme.SpecMap_stalkMap_fromSpecStalk c (x := z')
  have hfs : V.fromSpecStalk (c.base z') =
      Spec.map (inv (c.stalkMap z')) ≫ (Spec Rc).fromSpecStalk z' ≫ c := by
    rw [← hsm, ← Category.assoc, ← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id, Category.id_comp]
  rw [hfs, Spec.fromSpecStalk_eq, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  have keyH : (c.appIso ⊤).inv ≫ V.presheaf.germ (c ''ᵁ ⊤) (c.base z') hz ≫ c.stalkMap z' =
      (Spec Rc).presheaf.germ ⊤ z' trivial := by
    rw [Scheme.Hom.germ_stalkMap, Scheme.Hom.appIso_inv_app_assoc]
    exact (Spec Rc).presheaf.germ_res _ _ _
  have keyI : (Spec Rc).presheaf.germ ⊤ z' trivial ≫ inv (c.stalkMap z') =
      (c.appIso ⊤).inv ≫ V.presheaf.germ (c ''ᵁ ⊤) (c.base z') hz := by
    rw [IsIso.comp_inv_eq]
    exact keyH.symm
  have e2 : ((Scheme.ΓSpecIso Rc).inv ≫ (Spec Rc).presheaf.germ ⊤ z' trivial) ≫ inv (c.stalkMap z') ≫
      CommRingCat.ofHom β = (Scheme.ΓSpecIso Rc).inv ≫ (c.appIso ⊤).inv ≫
        V.presheaf.germ (c ''ᵁ ⊤) (c.base z') hz ≫ CommRingCat.ofHom β := by
    have h := (Scheme.ΓSpecIso Rc).inv ≫= (keyI =≫ CommRingCat.ofHom β)
    exact h
  congr 2
  refine e2.trans ?_
  ext r
  exact hβ r

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointLiftUniqueness.StalkMaps

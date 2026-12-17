import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.ActionHomogeneity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.ChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorsorConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorusOverIntegers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.TorusActionConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.ChartActions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits LaurentPolynomial

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.eval₂_eq_sum {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S) (x : Sˣ) (P : R[T;T⁻¹]) :
    eval₂ g x P = ∑ l ∈ P.coeff.support, g (P.coeff l) * ((x ^ l : Sˣ) : S) := by
  conv_lhs => rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.eq_sum_C_mul_T P]
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [eval₂_C_mul_T]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.eval₂_congr_coeff {R R' S : Type u} [CommRing R] [CommRing R'] [CommRing S] (g : R →+* S) (g' : R' →+* S)
    (x : Sˣ) (P : R[T;T⁻¹]) (P' : R'[T;T⁻¹]) (hc : ∀ l, g (P.coeff l) = g' (P'.coeff l)) :
    eval₂ g x P = eval₂ g' x P' := by
  classical
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.eval₂_eq_sum, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.eval₂_eq_sum]
  calc _ = ∑ l ∈ P.coeff.support ∪ P'.coeff.support, g (P.coeff l) * ((x ^ l : Sˣ) : S) :=
        Finset.sum_subset Finset.subset_union_left (fun l _ hl => by
          simp only [Finsupp.mem_support_iff, not_not] at hl; simp [hl])
    _ = ∑ l ∈ P.coeff.support ∪ P'.coeff.support, g' (P'.coeff l) * ((x ^ l : Sˣ) : S) :=
        Finset.sum_congr rfl fun l _ => by rw [hc]
    _ = _ := (Finset.sum_subset Finset.subset_union_right (fun l _ hl => by
          simp only [Finsupp.mem_support_iff, not_not] at hl; simp [hl])).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.map_eval₂ {R S S' : Type u} [CommRing R] [CommRing S] [CommRing S'] (h : S →+* S') (g : R →+* S) (x : Sˣ)
    (P : R[T;T⁻¹]) : h (eval₂ g x P) = eval₂ (h.comp g) (Units.map (h : S →* S') x) P := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.laurentPolynomial_ringHom_ext (h.comp (eval₂ g x)) (eval₂ (h.comp g) (Units.map (h : S →* S') x))
    (fun a => by simp [eval₂_C]) (by simp [eval₂_T])
  exact RingHom.congr_fun this P

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.appLE_congr {X Y : Scheme.{u}} {f g : X ⟶ Y} (hfg : f = g) (U : Y.Opens) (V : X.Opens) (e : V ≤ f ⁻¹ᵁ U)
    (e' : V ≤ g ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V e' := by
  subst hfg; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.isoSpec_inv_comp_chartAction {X' W' : Scheme.{u}} (pr' : W' ⟶ X') (τ' : Γ(W', ⊤)ˣ) (c' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X') (U' : X'.affineOpens)
    (hO : IsAffineOpen (pr' ⁻¹ᵁ U'.1)) :
    hO.isoSpec.inv ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.chartAction pr' τ' c' U' =
      Spec.map (CommRingCat.ofHom ((eval₂ (pr'.app U'.1).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.restrictUnit τ' (pr' ⁻¹ᵁ U'.1))).comp (c'.coaction U'))) ≫
        U'.2.fromSpec := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.chartAction, ← Category.assoc, ← hO.isoSpec_hom, Iso.inv_hom_id, Category.id_comp]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.chartAction_comp_eq_of_le {X X' W W' : Scheme.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (c' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X') (ν : X' ⟶ X) (pr act : W ⟶ X)
    (τ : Γ(W, ⊤)ˣ) (pr' : W' ⟶ X') (νW : W' ⟶ W) (hh : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.IsEquivariant c c' ν) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.IsTorusActionOf c pr act τ)
    (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.IsTrivialTorusTorsor pr' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitPullback νW τ)) (hp : IsPullback pr' νW ν pr) (U : X.affineOpens) (hU : U ∈ c.charts)
    (W0 : X'.affineOpens) (hW0 : W0 ∈ c'.charts) (hle : W0.1 ≤ ν ⁻¹ᵁ U.1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.chartAction pr' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitPullback νW τ) c' W0 ≫ ν = (pr' ⁻¹ᵁ W0.1).ι ≫ νW ≫ act := by
  obtain ⟨hO0, -⟩ := hG W0
  obtain ⟨hAU, -, -, hform⟩ := hA U hU
  have hw : pr' ≫ ν = νW ≫ pr := hp.w
  have i1 : pr' ⁻¹ᵁ W0.1 ≤ νW ⁻¹ᵁ (pr ⁻¹ᵁ U.1) := by
    intro x hx
    have : (pr' ≫ ν).base x ∈ U.1 := hle hx
    rw [hw] at this
    exact this
  have i' : pr' ⁻¹ᵁ W0.1 ≤ (νW ≫ act) ⁻¹ᵁ U.1 := by
    intro x hx
    have := i1 hx
    change νW.base x ∈ act ⁻¹ᵁ U.1
    rw [hAU]
    exact this
  rw [← cancel_epi hO0.isoSpec.inv]
  rw [← Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.isoSpec_inv_comp_chartAction _ _ _ _ hO0, Category.assoc,
    ← IsAffineOpen.SpecMap_appLE_fromSpec ν U.2 W0.2 hle, ← Category.assoc, ← Spec.map_comp,
    ← Category.assoc, IsAffineOpen.isoSpec_inv_ι, ← IsAffineOpen.SpecMap_appLE_fromSpec (νW ≫ act) U.2 hO0 i']
  congr 2
  apply CommRingCat.hom_ext
  refine RingHom.ext fun s => ?_
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_ofHom]
  have eR1 : (νW ≫ act).appLE U.1 (pr' ⁻¹ᵁ W0.1) i' =
      act.app U.1 ≫ W.presheaf.map (homOfLE hAU.ge).op ≫ νW.appLE (pr ⁻¹ᵁ U.1) (pr' ⁻¹ᵁ W0.1) i1 := by
    rw [Scheme.Hom.comp_appLE, Scheme.Hom.map_appLE]
  have e1 : W.presheaf.map (homOfLE (le_top : pr ⁻¹ᵁ U.1 ≤ ⊤)).op ≫ νW.appLE (pr ⁻¹ᵁ U.1) (pr' ⁻¹ᵁ W0.1) i1 =
      νW.appLE ⊤ (pr' ⁻¹ᵁ W0.1) le_top := Scheme.Hom.map_appLE _ _ _
  have e2 : νW.appTop ≫ W'.presheaf.map (homOfLE (le_top : pr' ⁻¹ᵁ W0.1 ≤ ⊤)).op =
      νW.appLE ⊤ (pr' ⁻¹ᵁ W0.1) le_top := by
    rfl
  have hx : Units.map ((νW.appLE (pr ⁻¹ᵁ U.1) (pr' ⁻¹ᵁ W0.1) i1).hom : Γ(W, pr ⁻¹ᵁ U.1) →* Γ(W', pr' ⁻¹ᵁ W0.1))
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.restrictUnit τ (pr ⁻¹ᵁ U.1)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.restrictUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitPullback νW τ) (pr' ⁻¹ᵁ W0.1) := by
    apply Units.ext
    have h1 := congrArg (fun f => f.hom (τ : Γ(W, ⊤))) e1
    have h2 := congrArg (fun f => f.hom (τ : Γ(W, ⊤))) e2
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h1 h2
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.restrictUnit, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitPullback, Units.coe_map, MonoidHom.coe_coe]
    rw [h1, ← h2]
  have eC : pr.app U.1 ≫ νW.appLE (pr ⁻¹ᵁ U.1) (pr' ⁻¹ᵁ W0.1) i1 =
      ν.app U.1 ≫ X'.presheaf.map (homOfLE hle).op ≫ pr'.app W0.1 := by
    calc pr.app U.1 ≫ νW.appLE (pr ⁻¹ᵁ U.1) (pr' ⁻¹ᵁ W0.1) i1 = (νW ≫ pr).appLE U.1 (pr' ⁻¹ᵁ W0.1) i1 :=
          (Scheme.Hom.comp_appLE νW pr U.1 _ i1).symm
      _ = (pr' ≫ ν).appLE U.1 (pr' ⁻¹ᵁ W0.1) (fun x hx => hle hx) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.appLE_congr hw.symm _ _ _ _
      _ = ν.app U.1 ≫ pr'.appLE (ν ⁻¹ᵁ U.1) (pr' ⁻¹ᵁ W0.1) (fun x hx => hle hx) :=
          Scheme.Hom.comp_appLE pr' ν U.1 _ _
      _ = _ := by rw [Scheme.Hom.app_eq_appLE pr', Scheme.Hom.map_appLE]
  have hR : ((νW ≫ act).appLE U.1 (pr' ⁻¹ᵁ W0.1) i').hom s =
      eval₂ ((νW.appLE (pr ⁻¹ᵁ U.1) (pr' ⁻¹ᵁ W0.1) i1).hom.comp (pr.app U.1).hom)
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.restrictUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.unitPullback νW τ) (pr' ⁻¹ᵁ W0.1)) (c.coaction U s) := by
    rw [eR1]
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
    rw [hform s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.map_eval₂, hx]
  rw [hR]
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.eval₂_congr_coeff
  intro l
  have hc := hh.2 U hU W0 hW0 hle s l
  have hap : (ν.appLE U.1 W0.1 hle).hom s = X'.presheaf.map (homOfLE hle).op (ν.app U.1 s) := rfl
  rw [hap, hc]
  have := congrArg (fun f => f.hom ((c.coaction U s).coeff l)) eC
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at this
  rw [RingHom.comp_apply, this]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.hom_ext_of_openImmersion_cover {Z Y : Scheme.{u}} (f g : Z ⟶ Y)
    (H : ∀ z : Z, ∃ (V : Scheme.{u}) (j : V ⟶ Z), IsOpenImmersion j ∧ z ∈ Set.range j.base ∧ j ≫ f = j ≫ g) :
    f = g := by
  refine Scheme.hom_ext_of_forall f g fun z => ?_
  obtain ⟨V, j, hj, ⟨v, hv⟩, he⟩ := H z
  refine ⟨j.opensRange, ⟨v, hv⟩, ?_⟩
  rw [← Scheme.Hom.isoOpensRange_inv_comp, Category.assoc, Category.assoc, he]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.homOfLE_comp_chartAction {X' W' : Scheme.{u}} (pr' : W' ⟶ X') (τ' : Γ(W', ⊤)ˣ) (c' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X') (hc' : c'.IsAdmissible)
    (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.IsTrivialTorusTorsor pr' τ') (U' W0 : X'.affineOpens) (hU' : U' ∈ c'.charts) (hW0 : W0 ∈ c'.charts) (hle : W0.1 ≤ U'.1) :
    W'.homOfLE (fun x hx => hle hx : pr' ⁻¹ᵁ W0.1 ≤ pr' ⁻¹ᵁ U'.1) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.chartAction pr' τ' c' U' = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.chartAction pr' τ' c' W0 := by
  obtain ⟨hO, -⟩ := hG U'
  obtain ⟨hO0, -⟩ := hG W0
  have hle' : pr' ⁻¹ᵁ W0.1 ≤ pr' ⁻¹ᵁ U'.1 := fun x hx => hle hx
  rw [← cancel_epi hO0.isoSpec.inv, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.isoSpec_inv_comp_chartAction _ _ _ _ hO0]
  have e1 : hO0.isoSpec.inv ≫ W'.homOfLE hle' = Spec.map (W'.presheaf.map (homOfLE hle').op) ≫ hO.isoSpec.inv := by
    rw [← cancel_mono (pr' ⁻¹ᵁ U'.1).ι, Category.assoc, Scheme.homOfLE_ι, IsAffineOpen.isoSpec_inv_ι, Category.assoc,
      IsAffineOpen.isoSpec_inv_ι, IsAffineOpen.map_fromSpec]
  rw [← Category.assoc, e1, Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.isoSpec_inv_comp_chartAction _ _ _ _ hO, ← Category.assoc, ← Spec.map_comp,
    ← IsAffineOpen.map_fromSpec U'.2 W0.2 (homOfLE hle).op, ← Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  refine RingHom.ext fun f => ?_
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_ofHom]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.map_eval₂]
  have hx : Units.map ((W'.presheaf.map (homOfLE hle').op).hom : Γ(W', pr' ⁻¹ᵁ U'.1) →* Γ(W', pr' ⁻¹ᵁ W0.1))
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.restrictUnit τ' (pr' ⁻¹ᵁ U'.1)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.restrictUnit τ' (pr' ⁻¹ᵁ W0.1) := by
    apply Units.ext
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.restrictUnit, Units.coe_map, MonoidHom.coe_coe]
    rw [← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  rw [hx]
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.eval₂_congr_coeff
  intro l
  rw [hc'.2.2.2.2.1 U' hU' W0 hW0 hle f l, RingHom.comp_apply]
  have := congrArg (fun g => g.hom ((c'.coaction U' f).coeff l)) (pr'.naturality (homOfLE hle).op)
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at this
  rw [this]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.chartAction_over : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.ChartActionOver.{u} := by
  intro X X' W W' c c' ν pr act τ pr' νW hc hc' hh hA hG hp U' hU'
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.hom_ext_of_openImmersion_cover _ _ fun z => ?_
  have hz : ((pr' ⁻¹ᵁ U'.1).ι.base z) ∈ pr' ⁻¹ᵁ U'.1 := z.2
  obtain ⟨U'', hU'', U, hU, hy1, hle1⟩ := hh.1 (pr'.base ((pr' ⁻¹ᵁ U'.1).ι.base z))
  obtain ⟨W0, hW0, hy0, hW0U', hW0U''⟩ := hc'.2.1 U' hU' U'' hU'' _ hz hy1
  have hle0 : pr' ⁻¹ᵁ W0.1 ≤ pr' ⁻¹ᵁ U'.1 := fun x hx => hW0U' hx
  refine ⟨_, W'.homOfLE hle0, inferInstance, ⟨⟨z.1, hy0⟩, ?_⟩, ?_⟩
  · exact Scheme.homOfLE_apply' hle0 z.1 hy0
  · rw [← Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.homOfLE_comp_chartAction pr' _ c' hc' hG U' W0 hU' hW0 hW0U', ← Category.assoc, Scheme.homOfLE_ι]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.chartAction_comp_eq_of_le c c' ν pr act τ pr' νW hh hA hG hp U hU W0 hW0 (hW0U''.trans hle1)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.ChartActions

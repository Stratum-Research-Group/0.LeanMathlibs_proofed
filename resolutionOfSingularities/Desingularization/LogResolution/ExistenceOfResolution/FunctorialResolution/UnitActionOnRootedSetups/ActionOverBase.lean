import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.WeightSpaces
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.ActionHomogeneity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.CoactionConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.SmoothCoaction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.Definitions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.ActionOverBase
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

open LaurentPolynomial

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.spec_map_eq_of_appLE {V X0 : Scheme.{u}} (h : V ⟶ X0) {W' : V.Opens} (hW' : IsAffineOpen W') {U0 : X0.Opens}
    (hU0 : IsAffineOpen U0) (e : W' ≤ h ⁻¹ᵁ U0) {B : CommRingCat.{u}} (β1 β2 : Γ(V, W') ⟶ B)
    (hβ : ∀ z, β1 (h.appLE U0 W' e z) = β2 (h.appLE U0 W' e z)) :
    Spec.map β1 ≫ hW'.fromSpec ≫ h = Spec.map β2 ≫ hW'.fromSpec ≫ h := by
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec h hU0 hW' e, ← Category.assoc, ← Category.assoc, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 2
  ext z
  exact hβ z

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.spec_map_fromSpec_restrict {V : Scheme.{u}} {W W' : V.Opens} (hW : IsAffineOpen W) (hW' : IsAffineOpen W')
    (hle : W' ≤ W) {B : CommRingCat.{u}} (β : Γ(V, W) ⟶ B) (β' : Γ(V, W') ⟶ B)
    (hβ : β = V.presheaf.map (homOfLE hle).op ≫ β') :
    Spec.map β ≫ hW.fromSpec = Spec.map β' ≫ hW'.fromSpec := by
  rw [hβ, Spec.map_comp, Category.assoc, IsAffineOpen.map_fromSpec]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.sum_coeff_support_eq {A L : Type u} [CommRing A] [CommRing L] (F : ℤ → A → L) (hF : ∀ l, F l 0 = 0)
    (z : LaurentPolynomial A) (S : Finset ℤ) (hS : z.coeff.support ⊆ S) :
    ∑ l ∈ z.coeff.support, F l (z.coeff l) = ∑ l ∈ S, F l (z.coeff l) := by
  refine Finset.sum_subset hS fun l _ hl => ?_
  rw [Finsupp.notMem_support_iff.mp hl, hF]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.local_eq {p : ℕ} [Fact p.Prime] (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) {X0 V : Scheme.{u}} (q : Er.EE ⟶ X0) (ρ : V ⟶ Er.EE)
    (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction V) (hc : c.IsAdmissible) (hUp : c.IsWeightedOver Er q ρ) (W : V.affineOpens) (hW : W ∈ c.charts) (W' : V.affineOpens)
    (hW' : W' ∈ c.charts) (hW'W : W'.1 ≤ W.1) (U0 : X0.affineOpens) (hU0 : W'.1 ≤ ρ ⁻¹ᵁ (q ⁻¹ᵁ U0.1))
    (g : Γ(V, W.1)) (hg : V.basicOpen g ≤ W'.1) :
    Spec.map (CommRingCat.ofHom (algebraMap (LaurentPolynomial Γ(V, W.1))
      (Localization.Away (C g : LaurentPolynomial Γ(V, W.1))))) ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.actionMorphism c W ≫ ρ) ≫ q =
    Spec.map (CommRingCat.ofHom (algebraMap (LaurentPolynomial Γ(V, W.1))
      (Localization.Away (C g : LaurentPolynomial Γ(V, W.1))))) ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism W ≫ ρ) ≫ q := by
  set A := LaurentPolynomial Γ(V, W.1)
  set L := Localization.Away (C g : A)
  set alg : A →+* L := algebraMap A L
  have hu : IsUnit ((alg.comp C) g) := IsLocalization.Away.algebraMap_isUnit (C g : A)
  have := W.2.isLocalization_basicOpen g
  set lift : Γ(V, V.basicOpen g) →+* L := IsLocalization.Away.lift g hu
  set ψ : Γ(V, W'.1) →+* L := lift.comp (V.presheaf.map (homOfLE hg).op).hom
  have hψ : ∀ a : Γ(V, W.1), ψ (V.presheaf.map (homOfLE hW'W).op a) = alg (C a) := by
    intro a
    simp only [ψ, RingHom.comp_apply]
    rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
    exact IsLocalization.Away.lift_eq g hu a
  set u : Lˣ := Units.map alg.toMonoidHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.laurentVariableUnit Γ(V, W.1))
  set φ : LaurentPolynomial Γ(V, W'.1) →+* L := LaurentPolynomial.eval₂ ψ u
  have hφC : ∀ a : Γ(V, W.1), φ (C (V.presheaf.map (homOfLE hW'W).op a)) = alg (C a) := by
    intro a
    simp only [φ, eval₂_C, hψ]
  have hφT : ∀ l : ℤ, φ (T l) = alg (T l) := by
    intro l
    simp only [φ, eval₂_T, u, ← map_zpow]
    rw [Units.coe_map, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.laurentVariableUnit_zpow]
    rfl
  have hφCT : ∀ (a : Γ(V, W.1)) (l : ℤ), φ (C (V.presheaf.map (homOfLE hW'W).op a) * T l) = alg (C a * T l) := by
    intro a l
    rw [map_mul, map_mul, hφC, hφT]
  have P1 : ∀ a : Γ(V, W.1), φ (c.coaction W' (V.presheaf.map (homOfLE hW'W).op a)) = alg (c.coaction W a) := by
    intro a
    have hres := fun l => hc.2.2.2.2.1 W hW W' hW' hW'W a l
    set z := c.coaction W a
    set z' := c.coaction W' (V.presheaf.map (homOfLE hW'W).op a)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.eq_sum_C_mul_T z', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.eq_sum_C_mul_T z, map_sum, map_sum]
    simp only [hres, hφCT]
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.sum_coeff_support_eq (fun l b => alg (C b * T l)) (fun l => by simp) z (z.coeff.support ∪ z'.coeff.support)
      Finset.subset_union_left
    rw [h1]
    refine Finset.sum_subset Finset.subset_union_right fun l _ hl => ?_
    have : z'.coeff l = 0 := Finsupp.notMem_support_iff.mp hl
    rw [hres] at this
    rw [map_mul, ← hψ, this, map_zero, zero_mul]
  have e1 : Spec.map (CommRingCat.ofHom alg) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.actionMorphism c W =
      Spec.map (CommRingCat.ofHom (φ.comp (c.coaction W'))) ≫ W'.2.fromSpec := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.actionMorphism, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.spec_map_fromSpec_restrict W.2 W'.2 hW'W _ _ (CommRingCat.hom_ext (RingHom.ext fun a => ?_))
    simp only [CommRingCat.hom_ofHom, CommRingCat.hom_comp, RingHom.comp_apply]
    exact (P1 a).symm
  have e2 : Spec.map (CommRingCat.ofHom alg) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism W =
      Spec.map (CommRingCat.ofHom (φ.comp C)) ≫ W'.2.fromSpec := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.spec_map_fromSpec_restrict W.2 W'.2 hW'W _ _ (CommRingCat.hom_ext (RingHom.ext fun a => ?_))
    simp only [CommRingCat.hom_ofHom, CommRingCat.hom_comp, RingHom.comp_apply]
    exact (hφC a).symm
  have key := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.spec_map_eq_of_appLE (ρ ≫ q) W'.2 U0.2 hU0 (CommRingCat.ofHom (φ.comp (c.coaction W')))
    (CommRingCat.ofHom (φ.comp C)) (fun z => by
      have hy : (ρ ≫ q).appLE U0.1 W'.1 hU0 z = V.presheaf.map (homOfLE hU0).op (ρ.app _ (q.app U0.1 z)) := by
        rfl
      have hw := (hUp.2 U0 W' hW' hU0).1 z
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.mem_weight_iff] at hw
      simp only [CommRingCat.hom_ofHom, RingHom.comp_apply, hy, hw]
      rw [single_eq_C_mul_T, T_zero, mul_one])
  calc Spec.map (CommRingCat.ofHom alg) ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.actionMorphism c W ≫ ρ) ≫ q
      = (Spec.map (CommRingCat.ofHom alg) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.actionMorphism c W) ≫ ρ ≫ q := by simp only [Category.assoc]
    _ = Spec.map (CommRingCat.ofHom (φ.comp (c.coaction W'))) ≫ W'.2.fromSpec ≫ ρ ≫ q := by
        rw [e1, Category.assoc]
    _ = Spec.map (CommRingCat.ofHom (φ.comp C)) ≫ W'.2.fromSpec ≫ ρ ≫ q := key
    _ = (Spec.map (CommRingCat.ofHom alg) ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism W) ≫ ρ ≫ q := by rw [e2, Category.assoc]
    _ = Spec.map (CommRingCat.ofHom alg) ≫ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism W ≫ ρ) ≫ q := by simp only [Category.assoc]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.action_compatible_with_base : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.ActionCompatibleWithBase.{u} := by
  intro p _ Er X0 V q ρ c hc hUp W hW
  have hdata : ∀ x : W.1, ∃ (g : Γ(V, W.1)) (W' : V.affineOpens) (U0 : X0.affineOpens),
      W' ∈ c.charts ∧ W'.1 ≤ W.1 ∧ V.basicOpen g ≤ W'.1 ∧ (x : V) ∈ V.basicOpen g ∧
        W'.1 ≤ ρ ⁻¹ᵁ (q ⁻¹ᵁ U0.1) := by
    intro x
    obtain ⟨U', hU', U0, -, hxU', hU'le⟩ := hUp.1 x
    obtain ⟨W', hW', hxW', hW'W, hW'U'⟩ := hc.2.1 W hW U' hU' x x.2 hxU'
    obtain ⟨g, hgW', hxg⟩ := W.2.exists_basicOpen_le ⟨x, hxW'⟩ x.2
    exact ⟨g, W', U0, hW', hW'W, hgW', hxg, hW'U'.trans hU'le⟩
  choose g W' U0 hW' hW'W hgW' hxg hU0 using hdata
  have hspan0 : Ideal.span (Set.range g) = ⊤ := by
    rw [← W.2.iSup_basicOpen_eq_self_iff]
    refine le_antisymm (iSup_le fun f => V.basicOpen_le _) fun x hx => ?_
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨g ⟨x, hx⟩, ⟨x, hx⟩, rfl⟩, hxg ⟨x, hx⟩⟩
  have hspan : Ideal.span (Set.range (fun x => (C (g x) : LaurentPolynomial Γ(V, W.1)))) = ⊤ := by
    have e : Set.range (fun x => (C (g x) : LaurentPolynomial Γ(V, W.1))) = C '' Set.range g :=
      Set.range_comp C g
    rw [e, ← Ideal.map_span, hspan0, Ideal.map_top]
  refine Scheme.Cover.hom_ext
    (Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of (LaurentPolynomial Γ(V, W.1))) _ hspan).openCover
    _ _ fun x => ?_
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.local_eq Er q ρ c hc hUp W hW (W' x) (hW' x) (hW'W x) (U0 x) (hU0 x) (g x) (hgW' x)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.ActionOverBase

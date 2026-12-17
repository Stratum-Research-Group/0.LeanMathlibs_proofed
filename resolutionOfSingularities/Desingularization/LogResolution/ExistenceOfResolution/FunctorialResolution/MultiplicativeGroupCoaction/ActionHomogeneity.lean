import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.CoactionConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.HomogeneousIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.WeightSpaces
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.CoactionConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.ActionHomogeneity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

open LaurentPolynomial in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.coeff_mem_of_mem_map_C {A : Type u} [CommRing A] (K : Ideal A) (z : LaurentPolynomial A)
    (hz : z ∈ Ideal.map (C : A →+* LaurentPolynomial A) K) (l : ℤ) : z.coeff l ∈ K := by
  refine Submodule.span_induction (p := fun z _ => ∀ m : ℤ, z.coeff m ∈ K) ?_ ?_ ?_ ?_ hz l
  · rintro _ ⟨a, ha, rfl⟩ m
    rw [C_apply]
    split_ifs
    · exact ha
    · exact zero_mem _
  · intro m
    simp
  · intro x y _ _ hx hy m
    rw [AddMonoidAlgebra.coeff_add]
    exact add_mem (hx m) (hy m)
  · intro a x _ hx m
    classical
    rw [smul_eq_mul, AddMonoidAlgebra.coeff_mul]
    unfold Finsupp.sum
    refine Ideal.sum_mem _ fun i _ => Ideal.sum_mem _ fun j _ => ?_
    dsimp only
    split_ifs
    · exact Ideal.mul_mem_left _ _ (hx j)
    · exact zero_mem _

open LaurentPolynomial in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.eq_sum_C_mul_T {A : Type u} [CommRing A] (z : LaurentPolynomial A) :
    z = ∑ l ∈ z.coeff.support, C (z.coeff l) * T l := by
  classical
  ext m
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [← single_eq_C_mul_T, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.coeff_single_eq_ite]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact Finsupp.notMem_support_iff.mp h

open LaurentPolynomial in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.mem_map_C_of_coeff {A : Type u} [CommRing A] (K : Ideal A) (z : LaurentPolynomial A)
    (hz : ∀ l, z.coeff l ∈ K) : z ∈ Ideal.map (C : A →+* LaurentPolynomial A) K := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.eq_sum_C_mul_T z]
  exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hz l))

open LaurentPolynomial in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.map_C_le_map_coaction {X : Scheme.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (hc : c.IsAdmissible) (U : X.affineOpens) (hU : U ∈ c.charts)
    (K : Ideal Γ(X, U.1)) (hK : ∀ g ∈ K, ∀ l : ℤ, (c.coaction U g).coeff l ∈ K) :
    Ideal.map (C : Γ(X, U.1) →+* LaurentPolynomial Γ(X, U.1)) K ≤ Ideal.map (c.coaction U) K := by
  obtain ⟨-, -, hcu, hca, -, -⟩ := hc
  rw [Ideal.map_le_iff_le_comap]
  intro g hg
  rw [Ideal.mem_comap]
  have hg' : C g = ∑ l ∈ (c.coaction U g).coeff.support, C ((c.coaction U g).coeff l) := by
    conv_lhs => rw [← hcu U hU g]
    unfold Finsupp.sum
    rw [map_sum]
  rw [hg']
  refine Ideal.sum_mem _ fun l _ => ?_
  have h1 : C ((c.coaction U g).coeff l) = c.coaction U ((c.coaction U g).coeff l) * T (-l) := by
    rw [hca U hU g l, single_eq_C_mul_T, mul_assoc, ← T_add, add_neg_cancel, T_zero, mul_one]
  rw [h1]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hK g hg l))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.map_coaction_le_map_C {X : Scheme.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (U : X.affineOpens)
    (K : Ideal Γ(X, U.1)) (hK : ∀ g ∈ K, ∀ l : ℤ, (c.coaction U g).coeff l ∈ K) :
    Ideal.map (c.coaction U) K ≤ Ideal.map (LaurentPolynomial.C : Γ(X, U.1) →+* LaurentPolynomial Γ(X, U.1)) K := by
  rw [Ideal.map_le_iff_le_comap]
  intro g hg
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.mem_map_C_of_coeff K _ (hK g hg)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.appLE_specMap_fromSpec {X : Scheme.{u}} {V : X.Opens} (hU : IsAffineOpen V) {L : CommRingCat.{u}}
    (f : Γ(X, V) ⟶ L) (e) :
    (Spec.map f ≫ hU.fromSpec).appLE V ⊤ e = f ≫ (Scheme.ΓSpecIso L).inv := by
  rw [Scheme.Hom.comp_appLE, hU.fromSpec_app_self]
  simp [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  exact Scheme.Hom.map_appLE _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.top_le_preimage {X : Scheme.{u}} (U : X.affineOpens) {A : Type u} [CommRing A]
    (f : Γ(X, U.1) ⟶ CommRingCat.of A) :
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen A).1 : (Spec (CommRingCat.of A)).Opens) ≤ (Spec.map f ≫ U.2.fromSpec) ⁻¹ᵁ U.1 := by
  intro x _
  have h := IsAffineOpen.fromSpec_preimage_self (X := X) (U := U.1) U.2
  have hx : (Spec.map f).base x ∈ (⊤ : (Spec Γ(X, U.1)).Opens) := trivial
  rw [← h] at hx
  exact hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.ideal_top_comap {X : Scheme.{u}} (K : X.IdealSheafData) (U : X.affineOpens) {A : Type u} [CommRing A]
    (f : Γ(X, U.1) ⟶ CommRingCat.of A) :
    (K.comap (Spec.map f ≫ U.2.fromSpec)).ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen A) =
      Ideal.map ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom.comp f.hom) (K.ideal U) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.comap_ideal_on_affine _ _ _ K U (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen A) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.top_le_preimage U f)]
  congr 1
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.appLE_specMap_fromSpec U.2 f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.top_le_preimage U f)
  exact congrArg (fun g => g.hom) this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.idealSheaf_ext_top {A : Type u} [CommRing A] (J J' : (Spec (CommRingCat.of A)).IdealSheafData)
    (h : J.ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen A) = J'.ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen A)) : J = J' := by
  rw [← Scheme.IdealSheafData.comap_id J, ← Scheme.IdealSheafData.comap_id J']
  ext V : 2
  have e : (V.1 : (Spec (CommRingCat.of A)).Opens) ≤ (𝟙 (Spec (CommRingCat.of A))) ⁻¹ᵁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen A).1 :=
    le_top
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.comap_ideal_on_affine _ _ _ J (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen A) V e, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.comap_ideal_on_affine _ _ _ J' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen A) V e, h]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.ideal_top_comap_action {X : Scheme.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (U : X.affineOpens) (K : X.IdealSheafData) :
    (K.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.actionMorphism c U)).ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen _) =
      Ideal.map (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial Γ(X, U.1)))).inv.hom
        (Ideal.map (c.coaction U) (K.ideal U)) := by
  rw [Ideal.map_map]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.ideal_top_comap K U _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.ideal_top_comap_proj {X : Scheme.{u}} (U : X.affineOpens) (K : X.IdealSheafData) :
    (K.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism U)).ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen _) =
      Ideal.map (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial Γ(X, U.1)))).inv.hom
        (Ideal.map (LaurentPolynomial.C : Γ(X, U.1) →+* LaurentPolynomial Γ(X, U.1)) (K.ideal U)) := by
  rw [Ideal.map_map]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.ideal_top_comap K U _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.ideal_map_iso_injective {R S : CommRingCat.{u}} (e : R ≅ S) (I J : Ideal R)
    (h : Ideal.map e.hom.hom I = Ideal.map e.hom.hom J) : I = J := by
  have h' := congrArg (Ideal.map e.inv.hom) h
  rw [Ideal.map_map, Ideal.map_map] at h'
  have : e.inv.hom.comp e.hom.hom = RingHom.id R := by
    rw [← CommRingCat.hom_comp, e.hom_inv_id]
    rfl
  rwa [this, Ideal.map_id, Ideal.map_id] at h'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.comap_action_eq_comap_proj_iff {X : Scheme.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (hc : c.IsAdmissible) (U : X.affineOpens) (hU : U ∈ c.charts)
    (K : X.IdealSheafData) :
    K.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.actionMorphism c U) = K.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism U) ↔ ∀ g ∈ K.ideal U, ∀ l : ℤ, (c.coaction U g).coeff l ∈ K.ideal U := by
  constructor
  · intro h g hg l
    have h1 := congrArg (fun J => J.ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen _)) h
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.ideal_top_comap_action, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.ideal_top_comap_proj] at h1
    have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.ideal_map_iso_injective (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial Γ(X, U.1)))).symm _ _ h1
    have h3 : c.coaction U g ∈
        Ideal.map (LaurentPolynomial.C : Γ(X, U.1) →+* LaurentPolynomial Γ(X, U.1)) (K.ideal U) := by
      rw [← h2]
      exact Ideal.mem_map_of_mem _ hg
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.coeff_mem_of_mem_map_C _ _ h3 l
  · intro hK
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.idealSheaf_ext_top
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.ideal_top_comap_action, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.ideal_top_comap_proj,
      le_antisymm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.map_coaction_le_map_C c U _ hK) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.map_C_le_map_coaction c hc U hU _ hK)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.isHomogeneous_of_comap_action_eq {X : Scheme.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (hc : c.IsAdmissible) (K : X.IdealSheafData)
    (h : ∀ U ∈ c.charts, K.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.actionMorphism c U) = K.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism U)) : c.IsHomogeneousIdeal K :=
  fun U hU g hg l => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.comap_action_eq_comap_proj_iff c hc U hU K).1 (h U hU) g hg l

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.comap_action_eq_comap_proj_of_isHomogeneous {X : Scheme.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (hc : c.IsAdmissible) (K : X.IdealSheafData) (hK : c.IsHomogeneousIdeal K) :
    ∀ U ∈ c.charts, K.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.actionMorphism c U) = K.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism U) :=
  fun U hU => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.comap_action_eq_comap_proj_iff c hc U hU K).2 (hK U hU)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.homogeneity_of_action {p : ℕ} [Fact p.Prime] (hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.BoundaryIdealHomogeneous.{u} p) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.CentreIdealNormsAgreeUnderAction.{u} p) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.ActionPullbackEqOfNormsAgree.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionHomogeneity.RunIdealsHomogeneous.{u} p := by
  intro Tr κ E Er q t U hR cV hc hUp
  have hRun := hR.2.2.2.2.2.2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hK, -⟩ := hRun
  obtain ⟨hia, hib, hsa, hsb, -⟩ := hK
  have hπU := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.comap_action_eq_comap_proj_of_isHomogeneous cV hc _ (hπ Tr κ E Er q t U hR cV hc hUp)
  constructor
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.isHomogeneous_of_comap_action_eq cV hc _ fun W hW =>
      hE U.firstOpen cV hc W hW (hπU W hW) U.Ka hia hsa (hN Tr κ E Er q t U hR cV hc hUp W hW).1
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.isHomogeneous_of_comap_action_eq cV hc _ fun W hW =>
      hE U.firstOpen cV hc W hW (hπU W hW) U.Kb hib hsb (hN Tr κ E Er q t U hR cV hc hUp W hW).2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.ActionHomogeneity

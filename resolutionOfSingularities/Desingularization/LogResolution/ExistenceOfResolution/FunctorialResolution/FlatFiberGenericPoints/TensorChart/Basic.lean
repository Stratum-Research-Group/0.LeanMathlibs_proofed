import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.LocalVanishing
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Stalk
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.Basic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TensorProduct

universe u

section

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.stalkMap_injective_of_flat {X Y : Scheme.{u}} (φ : X ⟶ Y) [Flat φ] (x : X) :
    Function.Injective (φ.stalkMap x).hom := by
  have hf := Flat.stalkMap φ x
  algebraize [(φ.stalkMap x).hom]
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (φ x)) (X.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (φ.stalkMap x).hom)
  have : Module.FaithfullyFlat (Y.presheaf.stalk (φ x)) (X.presheaf.stalk x) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact FaithfulSMul.algebraMap_injective (Y.presheaf.stalk (φ x)) (X.presheaf.stalk x)

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.flat_fromSpecStalk (X : Scheme.{u}) (x : X) : Flat (X.fromSpecStalk x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  replace hU : IsAffineOpen U := hU
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hxU]
  show Flat (Spec.map (X.presheaf.germ U x hxU) ≫ hU.fromSpec)
  have : Flat (Spec.map (X.presheaf.germ U x hxU)) := by
    rw [Flat.SpecMap_iff]
    let _ := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
    have := hU.isLocalization_stalk ⟨x, hxU⟩
    have : Module.Flat Γ(X, U) (X.presheaf.stalk x) :=
      IsLocalization.flat (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
    exact RingHom.flat_algebraMap_iff.mpr this
  infer_instance

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.germ_eq_zero_of_mem_ker_of_flat {Y P : Scheme.{u}} (φ : Y ⟶ P) [Flat φ] (O : P.affineOpens) (t : Γ(P, O))
    (ht : t ∈ φ.ker.ideal O) (y : Y) (hy : φ y ∈ (O : P.Opens)) :
    P.presheaf.germ O (φ y) hy t = 0 := by
  have h0 : (φ.app O).hom t = 0 := RingHom.mem_ker.mp (φ.ideal_ker_le O ht)
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.stalkMap_injective_of_flat φ y
  rw [map_zero, Scheme.Hom.germ_stalkMap_apply, h0, map_zero]

section

variable {X X' Z P : Scheme.{u}} {f : X' ⟶ X} {g : Z ⟶ X} {a : P ⟶ Z} {q : P ⟶ X'}
  (sq : IsPullback a q g f) (E M D : Type u) [CommRing E] [CommRing M] [CommRing D] [Algebra E M]
  [Algebra E D] (jU : Spec (.of E) ⟶ X) (jW : Spec (.of M) ⟶ Z) (jV : Spec (.of D) ⟶ X')
  [IsOpenImmersion jU] [IsOpenImmersion jW] [IsOpenImmersion jV]
  (e1 : Spec.map (CommRingCat.ofHom (algebraMap E M)) ≫ jU = jW ≫ g)
  (e2 : Spec.map (CommRingCat.ofHom (algebraMap E D)) ≫ jU = jV ≫ f)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.tensorChart : Spec (.of (M ⊗[E] D)) ⟶ P :=
  (pullbackSpecIso E M D).inv ≫ pullback.map _ _ g f jW jV jU e1 e2 ≫ sq.isoPullback.inv

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.isOpenImmersion_tensorChart : IsOpenImmersion (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.tensorChart sq E M D jU jW jV e1 e2) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.tensorChart; infer_instance

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.tensorChart_comp_snd : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.tensorChart sq E M D jU jW jV e1 e2 ≫ q =
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : D →ₐ[E] M ⊗[E] D).toRingHom) ≫ jV := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.tensorChart, Category.assoc, Category.assoc, IsPullback.isoPullback_inv_snd, pullback.lift_snd,
    pullbackSpecIso_inv_snd_assoc]
  rfl

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.mem_range_tensorChart (p : P) (ha : a p ∈ Set.range jW) (hq : q p ∈ Set.range jV) :
    p ∈ Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.tensorChart sq E M D jU jW jV e1 e2) := by
  have h := Scheme.Pullback.range_map (f := Spec.map (CommRingCat.ofHom (algebraMap E M)))
    (g := Spec.map (CommRingCat.ofHom (algebraMap E D))) g f jW jV jU e1 e2
  have hmem : sq.isoPullback.hom p ∈ Set.range (pullback.map _ _ g f jW jV jU e1 e2) := by
    rw [h]
    refine ⟨?_, ?_⟩
    · rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, IsPullback.isoPullback_hom_fst]; exact ha
    · rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, IsPullback.isoPullback_hom_snd]; exact hq
  obtain ⟨m, hm⟩ := hmem
  refine ⟨(pullbackSpecIso E M D).hom m, ?_⟩
  have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.tensorChart sq E M D jU jW jV e1 e2 = (pullbackSpecIso E M D).inv ≫ pullback.map _ _ g f jW jV jU e1 e2 ≫
    sq.isoPullback.inv := rfl
  rw [e, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply (pullbackSpecIso E M D).hom,
    Iso.hom_inv_id]
  change sq.isoPullback.inv (pullback.map _ _ g f jW jV jU e1 e2 m) = p
  rw [hm, ← Scheme.Hom.comp_apply, Iso.hom_inv_id]
  rfl

end

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.spec_map_asIdeal {R S : CommRingCat.{u}} (φ : R ⟶ S) (r : Spec S) :
    ((Spec.map φ) r).asIdeal = r.asIdeal.comap φ.hom := rfl

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.germ_top_spec_eq_toStalk (R : CommRingCat.{u}) (r : Spec R) (y : R) :
    (Spec R).presheaf.germ ⊤ r trivial ((Scheme.ΓSpecIso R).inv y) = StructureSheaf.toStalk R r y := rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.Basic

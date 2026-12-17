import Desingularization.FunctorialResolution.FlatPullbackGenericPoints.Annihilators
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TensorProduct

universe u

namespace Desingularization.FunctorialResolution.FlatPullbackGenericPoints

lemma stalkMap_injective_of_flat {X Y : Scheme.{u}} (φ : X ⟶ Y) [Flat φ] (x : X) :
    Function.Injective (φ.stalkMap x).hom := by
  have hflat := Flat.stalkMap φ x
  algebraize [(φ.stalkMap x).hom]
  have : Module.FaithfullyFlat (Y.presheaf.stalk (φ x)) (X.presheaf.stalk x) :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _ hflat (φ.toLRSHom.prop x)
  exact ‹RingHom.FaithfullyFlat _›.injective

instance flat_fromSpecStalk (X : Scheme.{u}) (x : X) : Flat (X.fromSpecStalk x) := by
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

lemma germ_eq_zero_of_mem_ker {Y P : Scheme.{u}} (φ : Y ⟶ P) [Flat φ] (O : P.affineOpens) (t : Γ(P, O))
    (ht : t ∈ φ.ker.ideal O) (y : Y) (hy : φ y ∈ (O : P.Opens)) :
    P.presheaf.germ O (φ y) hy t = 0 := by
  have h0 : (φ.app O).hom t = 0 := RingHom.mem_ker.mp (φ.ideal_ker_le O ht)
  apply stalkMap_injective_of_flat φ y
  rw [map_zero]
  have key := φ.germ_stalkMap_apply (O : P.Opens) y hy t
  rw [h0, map_zero] at key
  exact key

section

variable {X X' Z P : Scheme.{u}} {f : X' ⟶ X} {g : Z ⟶ X} {a : P ⟶ Z} {q : P ⟶ X'}
  (sq : IsPullback a q g f) (E M D : Type u) [CommRing E] [CommRing M] [CommRing D] [Algebra E M]
  [Algebra E D] (jU : Spec (.of E) ⟶ X) (jW : Spec (.of M) ⟶ Z) (jV : Spec (.of D) ⟶ X')
  [IsOpenImmersion jU] [IsOpenImmersion jW] [IsOpenImmersion jV]
  (e1 : Spec.map (CommRingCat.ofHom (algebraMap E M)) ≫ jU = jW ≫ g)
  (e2 : Spec.map (CommRingCat.ofHom (algebraMap E D)) ≫ jU = jV ≫ f)

noncomputable def tensorChart : Spec (.of (M ⊗[E] D)) ⟶ P :=
  (pullbackSpecIso E M D).inv ≫ pullback.map _ _ g f jW jV jU e1 e2 ≫ sq.isoPullback.inv

instance instIsOpenImmersionTensorChart : IsOpenImmersion (tensorChart sq E M D jU jW jV e1 e2) := by
  unfold tensorChart; infer_instance

lemma tensorChart_comp_snd : tensorChart sq E M D jU jW jV e1 e2 ≫ q =
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : D →ₐ[E] M ⊗[E] D).toRingHom) ≫ jV := by
  simp only [tensorChart, Category.assoc, sq.isoPullback_inv_snd]
  rw [pullback.map, pullback.lift_snd, pullbackSpecIso_inv_snd_assoc]
  rfl

lemma mem_range_tensorChart (p : P) (ha : a p ∈ Set.range jW) (hq : q p ∈ Set.range jV) :
    p ∈ Set.range (tensorChart sq E M D jU jW jV e1 e2) := by
  obtain ⟨m, hm⟩ := ha
  obtain ⟨d, hd⟩ := hq
  have hz : sq.isoPullback.hom p ∈
      Set.range (pullback.map _ _ g f jW jV jU e1 e2) := by
    rw [Scheme.Pullback.range_map]
    refine ⟨⟨m, ?_⟩, ⟨d, ?_⟩⟩
    · rw [hm, ← Scheme.Hom.comp_apply, sq.isoPullback_hom_fst]
    · rw [hd, ← Scheme.Hom.comp_apply, sq.isoPullback_hom_snd]
  obtain ⟨w, hw⟩ := hz
  refine ⟨(pullbackSpecIso E M D).hom w, ?_⟩
  simp only [tensorChart, Scheme.Hom.comp_apply, Scheme.hom_inv_apply, hw]

end

lemma spec_map_asIdeal {R S : CommRingCat.{u}} (φ : R ⟶ S) (r : Spec S) :
    ((Spec.map φ) r).asIdeal = r.asIdeal.comap φ.hom := rfl

lemma germ_top_spec_eq_toStalk (R : CommRingCat.{u}) (r : Spec R) (y : R) :
    (Spec R).presheaf.germ ⊤ r trivial ((Scheme.ΓSpecIso R).inv y) = StructureSheaf.toStalk R r y := rfl

end Desingularization.FunctorialResolution.FlatPullbackGenericPoints

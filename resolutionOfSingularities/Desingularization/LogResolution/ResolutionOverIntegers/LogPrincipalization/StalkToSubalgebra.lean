import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.BirationalModel
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u
namespace DominatingMorphisms

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem mem_point_iff {x : S} {z : K} : z ∈ M.point x ↔ ∃ a, StalkImages.stalkToField M x a = z := by
  rw [StalkImages.point_eq_stalkImage]; exact RingHom.mem_range

theorem stalkToField_mem_point (x : S) (a : S.presheaf.stalk x) : StalkImages.stalkToField M x a ∈ M.point x :=
  (mem_point_iff M).mpr ⟨a, rfl⟩

noncomputable def stalkToSubalgebra (x : S) (L : Subalgebra k K) (h : M.point x ≤ L) : S.presheaf.stalk x →+* L :=
  (StalkImages.stalkToField M x).codRestrict L (fun a => h (stalkToField_mem_point M x a))

theorem stalkToSubalgebra_val (x : S) (L : Subalgebra k K) (h : M.point x ≤ L) (a : S.presheaf.stalk x) :
    (stalkToSubalgebra M x L h a : K) = StalkImages.stalkToField M x a := rfl

theorem stalkToField_mem_nonUnitsIn {x : S} {a : S.presheaf.stalk x} (ha : ¬ IsUnit a) : StalkImages.stalkToField M x a ∈ nonUnitsIn (M.point x) := by
  refine ⟨stalkToField_mem_point M x a, fun hu => ha ?_⟩
  obtain ⟨b, hb⟩ := (mem_point_iff M).mp hu.2.2
  have : StalkImages.stalkToField M x (a * b) = StalkImages.stalkToField M x 1 := by
    rw [map_mul, hb, map_one, mul_inv_cancel₀ hu.2.1]
  have e := StalkImages.stalkToField_injective M x this
  exact ⟨⟨a, b, e, by rw [mul_comm]; exact e⟩, rfl⟩

theorem isUnitIn_stalkToField {x : S} {a : S.presheaf.stalk x} (ha : IsUnit a) : IsUnitIn (M.point x) (StalkImages.stalkToField M x a) := by
  obtain ⟨v, rfl⟩ := ha
  have hne : StalkImages.stalkToField M x (v : S.presheaf.stalk x) ≠ 0 := by
    intro h0
    have : StalkImages.stalkToField M x ((v : S.presheaf.stalk x) * ↑v⁻¹) = 0 := by rw [map_mul, h0, zero_mul]
    rw [Units.mul_inv, map_one] at this
    exact one_ne_zero this
  refine ⟨stalkToField_mem_point M x _, hne, ?_⟩
  have : (StalkImages.stalkToField M x v)⁻¹ = StalkImages.stalkToField M x ↑v⁻¹ := by
    rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hne]
    rw [← map_mul, Units.inv_mul, map_one]
  rw [this]; exact stalkToField_mem_point M x _

theorem isLocalHom_stalkToSubalgebra {x : S} {L : Subalgebra k K} (hd : Dominates L (M.point x)) : IsLocalHom (stalkToSubalgebra M x L hd.1) := by
  refine ⟨fun a ha => ?_⟩
  by_contra hn
  have h1 := hd.2 (stalkToField_mem_nonUnitsIn M hn)
  apply h1.2
  exact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isUnitIn_coe_iff (stalkToSubalgebra M x L hd.1 a)).mpr ha

theorem dominates_point_of_isLocalHom {x : S} {L : Subalgebra k K} (β : S.presheaf.stalk x →+* L) [IsLocalHom β]
    (hβ : ∀ a, (β a : K) = StalkImages.stalkToField M x a) : Dominates L (M.point x) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨a, rfl⟩ := (mem_point_iff M).mp hz
    rw [← hβ]; exact (β a).2
  · obtain ⟨a, rfl⟩ := (mem_point_iff M).mp hz.1
    refine ⟨hβ a ▸ (β a).2, fun hu => hz.2 (isUnitIn_stalkToField M ?_)⟩
    rw [← hβ] at hu
    exact (isUnit_map_iff β a).mp ((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isUnitIn_coe_iff (β a)).mp hu)
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)
  (x : S) (L : Subalgebra k K) [IsLocalRing L] (hd : Dominates L (M.point x))

instance instIsLocalRingCommRingCatOf : IsLocalRing (CommRingCat.of L) := inferInstanceAs (IsLocalRing L)

noncomputable def fromSpecDominating : Spec (CommRingCat.of L) ⟶ S :=
  Spec.map (CommRingCat.ofHom (stalkToSubalgebra M x L hd.1)) ≫ S.fromSpecStalk x

omit [IsIntegral S] in
set_option backward.isDefEq.respectTransparency false in
theorem specMap_comp_fromSpecStalk_closedPoint {S : Scheme.{u}} {x : S} {R : CommRingCat} [IsLocalRing R] (φ : S.presheaf.stalk x ⟶ R)
    [IsLocalHom φ.hom] : (Spec.map φ ≫ S.fromSpecStalk x).base (IsLocalRing.closedPoint R) = x := by
  rw [Scheme.Hom.comp_apply, Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]

theorem fromSpecDominating_closedPoint : (fromSpecDominating M x L hd).base (IsLocalRing.closedPoint (CommRingCat.of L)) = x := by
  have := isLocalHom_stalkToSubalgebra M hd
  exact specMap_comp_fromSpecStalk_closedPoint (CommRingCat.ofHom (stalkToSubalgebra M x L hd.1))

theorem top_le_preimage_fromSpecDominating (V : S.Opens) (hV : x ∈ V) : (⊤ : (Spec (CommRingCat.of L)).Opens) ≤ fromSpecDominating M x L hd ⁻¹ᵁ V := by
  rw [Scheme.preimage_eq_top_of_closedPoint_mem (fromSpecDominating M x L hd) (by rw [fromSpecDominating_closedPoint]; exact hV)]

set_option backward.isDefEq.respectTransparency false in
theorem fromSpecDominating_appLE (V : S.Opens) (hV : x ∈ V) :
    (fromSpecDominating M x L hd).appLE V ⊤ (top_le_preimage_fromSpecDominating M x L hd V hV) ≫ (Scheme.ΓSpecIso (CommRingCat.of L)).hom =
      S.presheaf.germ V x hV ≫ CommRingCat.ofHom (stalkToSubalgebra M x L hd.1) := by
  have := isLocalHom_stalkToSubalgebra M hd
  have hc : (Spec.map (CommRingCat.ofHom (stalkToSubalgebra M x L hd.1)) ≫ S.fromSpecStalk x).base
      (IsLocalRing.closedPoint (CommRingCat.of L)) ∈ V := by rw [specMap_comp_fromSpecStalk_closedPoint]; exact hV
  have k1 := Scheme.germ_stalkClosedPointTo (Spec.map (CommRingCat.ofHom (stalkToSubalgebra M x L hd.1)) ≫ S.fromSpecStalk x) V hc
  have k2 := Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk (CommRingCat.ofHom (stalkToSubalgebra M x L hd.1)) V hc
  have k3 := k1.symm.trans k2
  rw [← k3, Scheme.Hom.appLE, Category.assoc]
  congr 1
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)
  (x : S) (L : Subalgebra k K) [IsLocalRing L] (hd : Dominates L (M.point x))

theorem comap_fromSpecDominating_ideal_top (I : S.IdealSheafData) (V : S.affineOpens) (hV : x ∈ (V : S.Opens)) (j : L)
    (hspan : Ideal.map ((stalkToSubalgebra M x L hd.1).comp (S.presheaf.germ (V : S.Opens) x hV).hom) (I.ideal V) = Ideal.span {j}) :
    (I.comap (fromSpecDominating M x L hd)).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom j} := by
  rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE I (fromSpecDominating M x L hd) V ⟨⊤, isAffineOpen_top _⟩
    (top_le_preimage_fromSpecDominating M x L hd V hV)]
  have e : ((fromSpecDominating M x L hd).appLE V ⊤ (top_le_preimage_fromSpecDominating M x L hd V hV)).hom =
      (Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom.comp
        ((stalkToSubalgebra M x L hd.1).comp (S.presheaf.germ (V : S.Opens) x hV).hom) := by
    have k := fromSpecDominating_appLE M x L hd V hV
    have k' : (fromSpecDominating M x L hd).appLE V ⊤ (top_le_preimage_fromSpecDominating M x L hd V hV) =
        (S.presheaf.germ (V : S.Opens) x hV ≫ CommRingCat.ofHom (stalkToSubalgebra M x L hd.1)) ≫
          (Scheme.ΓSpecIso (CommRingCat.of L)).inv := by
      rw [← k, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [k']; rfl
  rw [e, ← Ideal.map_map, hspan, Ideal.map_span, Set.image_singleton]

theorem isLocallyGeneratedByNonZeroDivisor_comap (I : S.IdealSheafData) (V : S.affineOpens) (hV : x ∈ (V : S.Opens)) (j : L) (hj : (j : K) ≠ 0)
    (hspan : Ideal.map ((stalkToSubalgebra M x L hd.1).comp (S.presheaf.germ (V : S.Opens) x hV).hom) (I.ideal V) = Ideal.span {j}) :
    Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (I.comap (fromSpecDominating M x L hd)) := by
  intro p
  refine ⟨⟨⊤, isAffineOpen_top _⟩, (Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom j, trivial, ?_,
    comap_fromSpecDominating_ideal_top M x L hd I V hV j hspan⟩
  have hj' : j ≠ 0 := fun h => hj (by rw [h]; rfl)
  exact Desingularization.Blowup.map_mem_nonZeroDivisors_of_iso (Scheme.ΓSpecIso (CommRingCat.of L)).symm
    (mem_nonZeroDivisors_of_ne_zero hj')
end
end DominatingMorphisms
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels

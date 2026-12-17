import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.SeparatedModel
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.BirationalModel
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.BlowupModels
open Desingularization.SemistableReduction.SchemeModels Desingularization.RegularLocalRings Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
namespace DominatingModel

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : SeparatedModel S vk K)

theorem mem_stalkSubalgebra_iff {x : S} {z : K} : z ∈ M.stalkSubalgebra x ↔ ∃ a, StalkFunctionField.stalkToField M x a = z := by
  rw [StalkFunctionField.stalkSubalgebra_eq_stalkImage]; exact RingHom.mem_range

theorem stalkToField_mem_stalkSubalgebra (x : S) (a : S.presheaf.stalk x) : StalkFunctionField.stalkToField M x a ∈ M.stalkSubalgebra x :=
  (mem_stalkSubalgebra_iff M).mpr ⟨a, rfl⟩

noncomputable def stalkToSubalgebra (x : S) (L : Subalgebra vk.integer K) (h : M.stalkSubalgebra x ≤ L) : S.presheaf.stalk x →+* L :=
  (StalkFunctionField.stalkToField M x).codRestrict L (fun a => h (stalkToField_mem_stalkSubalgebra M x a))

theorem coe_stalkToSubalgebra_apply (x : S) (L : Subalgebra vk.integer K) (h : M.stalkSubalgebra x ≤ L) (a : S.presheaf.stalk x) :
    (stalkToSubalgebra M x L h a : K) = StalkFunctionField.stalkToField M x a := rfl

theorem stalkToField_mem_nonunitsIn_of_not_isUnit {x : S} {a : S.presheaf.stalk x} (ha : ¬ IsUnit a) : StalkFunctionField.stalkToField M x a ∈ nonunitsIn (M.stalkSubalgebra x) := by
  refine ⟨stalkToField_mem_stalkSubalgebra M x a, fun hu => ha ?_⟩
  obtain ⟨b, hb⟩ := (mem_stalkSubalgebra_iff M).mp hu.2.2
  have : StalkFunctionField.stalkToField M x (a * b) = StalkFunctionField.stalkToField M x 1 := by
    rw [map_mul, hb, map_one, mul_inv_cancel₀ hu.2.1]
  have e := StalkFunctionField.stalkToField_injective M x this
  exact ⟨⟨a, b, e, by rw [mul_comm]; exact e⟩, rfl⟩

theorem isUnitIn_stalkToField_of_isUnit {x : S} {a : S.presheaf.stalk x} (ha : IsUnit a) : IsUnitIn (M.stalkSubalgebra x) (StalkFunctionField.stalkToField M x a) := by
  obtain ⟨v, rfl⟩ := ha
  have hne : StalkFunctionField.stalkToField M x (v : S.presheaf.stalk x) ≠ 0 := by
    intro h0
    have : StalkFunctionField.stalkToField M x ((v : S.presheaf.stalk x) * ↑v⁻¹) = 0 := by rw [map_mul, h0, zero_mul]
    rw [Units.mul_inv, map_one] at this
    exact one_ne_zero this
  refine ⟨stalkToField_mem_stalkSubalgebra M x _, hne, ?_⟩
  have : (StalkFunctionField.stalkToField M x v)⁻¹ = StalkFunctionField.stalkToField M x ↑v⁻¹ := by
    rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hne]
    rw [← map_mul, Units.inv_mul, map_one]
  rw [this]; exact stalkToField_mem_stalkSubalgebra M x _

theorem isLocalHom_stalkToSubalgebra {x : S} {L : Subalgebra vk.integer K} (hd : Dominates L (M.stalkSubalgebra x)) : IsLocalHom (stalkToSubalgebra M x L hd.1) := by
  refine ⟨fun a ha => ?_⟩
  by_contra hn
  have h1 := hd.2 (stalkToField_mem_nonunitsIn_of_not_isUnit M hn)
  apply h1.2
  exact (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isUnitIn_coe_iff (stalkToSubalgebra M x L hd.1 a)).mpr ha

theorem dominates_of_isLocalHom {x : S} {L : Subalgebra vk.integer K} (β : S.presheaf.stalk x →+* L) [IsLocalHom β]
    (hβ : ∀ a, (β a : K) = StalkFunctionField.stalkToField M x a) : Dominates L (M.stalkSubalgebra x) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨a, rfl⟩ := (mem_stalkSubalgebra_iff M).mp hz
    rw [← hβ]; exact (β a).2
  · obtain ⟨a, rfl⟩ := (mem_stalkSubalgebra_iff M).mp hz.1
    refine ⟨hβ a ▸ (β a).2, fun hu => hz.2 (isUnitIn_stalkToField_of_isUnit M ?_)⟩
    rw [← hβ] at hu
    exact (isUnit_map_iff β a).mp ((Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isUnitIn_coe_iff (β a)).mp hu)
end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : SeparatedModel S vk K)
  (x : S) (L : Subalgebra vk.integer K) [IsLocalRing L] (hd : Dominates L (M.stalkSubalgebra x))

instance instIsLocalRingCommRingCatOf : IsLocalRing (CommRingCat.of L) := inferInstanceAs (IsLocalRing L)

noncomputable def fromSpecSubalgebra : Spec (CommRingCat.of L) ⟶ S :=
  Spec.map (CommRingCat.ofHom (stalkToSubalgebra M x L hd.1)) ≫ S.fromSpecStalk x

omit [IsIntegral S] in
set_option backward.isDefEq.respectTransparency false in
theorem specMap_comp_fromSpecStalk_base_closedPoint {S : Scheme.{u}} {x : S} {R : CommRingCat} [IsLocalRing R] (φ : S.presheaf.stalk x ⟶ R)
    [IsLocalHom φ.hom] : (Spec.map φ ≫ S.fromSpecStalk x).base (IsLocalRing.closedPoint R) = x := by
  rw [Scheme.Hom.comp_apply, Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]

theorem fromSpecSubalgebra_base_closedPoint : (fromSpecSubalgebra M x L hd).base (IsLocalRing.closedPoint (CommRingCat.of L)) = x := by
  have := isLocalHom_stalkToSubalgebra M hd
  exact specMap_comp_fromSpecStalk_base_closedPoint (CommRingCat.ofHom (stalkToSubalgebra M x L hd.1))

theorem top_le_preimage_fromSpecSubalgebra (V : S.Opens) (hV : x ∈ V) : (⊤ : (Spec (CommRingCat.of L)).Opens) ≤ fromSpecSubalgebra M x L hd ⁻¹ᵁ V := by
  rw [Scheme.preimage_eq_top_of_closedPoint_mem (fromSpecSubalgebra M x L hd) (by rw [fromSpecSubalgebra_base_closedPoint]; exact hV)]

set_option backward.isDefEq.respectTransparency false in
theorem fromSpecSubalgebra_appLE_comp_ΓSpecIso (V : S.Opens) (hV : x ∈ V) :
    (fromSpecSubalgebra M x L hd).appLE V ⊤ (top_le_preimage_fromSpecSubalgebra M x L hd V hV) ≫ (Scheme.ΓSpecIso (CommRingCat.of L)).hom =
      S.presheaf.germ V x hV ≫ CommRingCat.ofHom (stalkToSubalgebra M x L hd.1) := by
  have := isLocalHom_stalkToSubalgebra M hd
  have hc : (Spec.map (CommRingCat.ofHom (stalkToSubalgebra M x L hd.1)) ≫ S.fromSpecStalk x).base
      (IsLocalRing.closedPoint (CommRingCat.of L)) ∈ V := by rw [specMap_comp_fromSpecStalk_base_closedPoint]; exact hV
  have k1 := Scheme.germ_stalkClosedPointTo (Spec.map (CommRingCat.ofHom (stalkToSubalgebra M x L hd.1)) ≫ S.fromSpecStalk x) V hc
  have k2 := Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk (CommRingCat.ofHom (stalkToSubalgebra M x L hd.1)) V hc
  have k3 := k1.symm.trans k2
  rw [← k3, Scheme.Hom.appLE, Category.assoc]
  congr 1
end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : SeparatedModel S vk K)
  (x : S) (L : Subalgebra vk.integer K) [IsLocalRing L] (hd : Dominates L (M.stalkSubalgebra x))

theorem ideal_comap_fromSpecSubalgebra_top (I : S.IdealSheafData) (V : S.affineOpens) (hV : x ∈ (V : S.Opens)) (j : L)
    (hspan : Ideal.map ((stalkToSubalgebra M x L hd.1).comp (S.presheaf.germ (V : S.Opens) x hV).hom) (I.ideal V) = Ideal.span {j}) :
    (I.comap (fromSpecSubalgebra M x L hd)).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom j} := by
  rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE I (fromSpecSubalgebra M x L hd) V ⟨⊤, isAffineOpen_top _⟩
    (top_le_preimage_fromSpecSubalgebra M x L hd V hV)]
  have e : ((fromSpecSubalgebra M x L hd).appLE V ⊤ (top_le_preimage_fromSpecSubalgebra M x L hd V hV)).hom =
      (Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom.comp
        ((stalkToSubalgebra M x L hd.1).comp (S.presheaf.germ (V : S.Opens) x hV).hom) := by
    have k := fromSpecSubalgebra_appLE_comp_ΓSpecIso M x L hd V hV
    have k' : (fromSpecSubalgebra M x L hd).appLE V ⊤ (top_le_preimage_fromSpecSubalgebra M x L hd V hV) =
        (S.presheaf.germ (V : S.Opens) x hV ≫ CommRingCat.ofHom (stalkToSubalgebra M x L hd.1)) ≫
          (Scheme.ΓSpecIso (CommRingCat.of L)).inv := by
      rw [← k, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [k']; rfl
  rw [e, ← Ideal.map_map, hspan, Ideal.map_span, Set.image_singleton]

theorem isLocallyGeneratedByNonZeroDivisor_comap_fromSpec (I : S.IdealSheafData) (V : S.affineOpens) (hV : x ∈ (V : S.Opens)) (j : L) (hj : (j : K) ≠ 0)
    (hspan : Ideal.map ((stalkToSubalgebra M x L hd.1).comp (S.presheaf.germ (V : S.Opens) x hV).hom) (I.ideal V) = Ideal.span {j}) :
    Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (I.comap (fromSpecSubalgebra M x L hd)) := by
  intro p
  refine ⟨⟨⊤, isAffineOpen_top _⟩, (Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom j, trivial, ?_,
    ideal_comap_fromSpecSubalgebra_top M x L hd I V hV j hspan⟩
  have hj' : j ≠ 0 := fun h => hj (by rw [h]; rfl)
  exact Desingularization.Blowup.map_mem_nonZeroDivisors_of_iso (Scheme.ΓSpecIso (CommRingCat.of L)).symm
    (mem_nonZeroDivisors_of_ne_zero hj')
end
end DominatingModel
end Desingularization.SemistableReduction.BlowupModels

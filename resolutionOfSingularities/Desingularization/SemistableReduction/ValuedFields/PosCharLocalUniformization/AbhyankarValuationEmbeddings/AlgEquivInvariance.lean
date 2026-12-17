import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarValuationEmbeddings.MonomialChartComap
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarValuationEmbeddings.AbhyankarTransfer
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarEqualityTransfer
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

theorem trdeg_eq_rationalRank_add_of_algEquiv : AbhyankarInequalityTransfer.{u} := by
  intro k _ Ω _ _ w Ω' _ w' ι hι hA
  let g := ι.comp (algebraMap k Ω)
  let E : ValuationEmbedding k (↥g.fieldRange) Ω Ω' w w' :=
    { e := g.rangeRestrictFieldEquiv
      ι := ι
      he := fun a => by
        show g a = ((g.rangeRestrictFieldEquiv a : g.fieldRange) : Ω')
        rw [RingHom.rangeRestrictFieldEquiv_apply_coe]
      hw := hι }
  intro K hV hc
  let K' : IntermediateField (↥g.fieldRange) Ω' :=
    Subfield.toIntermediateField (K.toSubfield.map ι) fun c =>
      Subfield.mem_map.2 ⟨_, K.algebraMap_mem (E.e.symm c), E.ι_algEquiv_symm c⟩
  have hK : ∀ y, y ∈ K' ↔ ∃ x ∈ K, E.ι x = y := fun y => Subfield.mem_map
  let f : K →+* K' :=
    { toFun := fun x => ⟨E.ι x, (hK _).2 ⟨x, x.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one E.ι)
      map_mul' := fun a b => Subtype.ext (map_mul E.ι (a : Ω) b)
      map_zero' := Subtype.ext (map_zero E.ι)
      map_add' := fun a b => Subtype.ext (map_add E.ι (a : Ω) b) }
  have hf : ∀ x : K, (f x : Ω') = E.ι x := fun _ => rfl
  let φ : K ≃+* K' := RingEquiv.ofBijective f
    ⟨fun a b h => Subtype.ext (E.ι.injective (by rw [← hf, ← hf, h])), fun y => by
      obtain ⟨x, hx, hxy⟩ := (hK _).1 y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  have hφ : ∀ x : K, ((φ x : K') : Ω') = E.ι x := fun _ => rfl
  have he : ∀ a, φ (algebraMap k K a) = algebraMap (↥g.fieldRange) K' (E.e a) := fun a =>
    Subtype.ext (by rw [hφ]; exact E.he a)
  have hv : ∀ x, restrict w' K' (φ x) = restrict w K x := fun x => by
    show w' ((φ x : K') : Ω') = w (x : Ω)
    rw [hφ]
    exact E.hw x
  have hr := rationalRank_eq E.e φ he hv
  have hs := residueField_trdeg_eq E.e φ he hv
  have ht := trdeg_eq E.e φ he
  have hV' : Desingularization.SemistableReduction.RegularModels.IsValuedFunctionFieldOverGround (↥g.fieldRange) (restrict w' K') := by
    obtain ⟨h1, h2, x, h0, h3⟩ := hV
    exact ⟨essFiniteType E.e φ he h1, isAlgClosedNontrivialCountableValued_of E.e φ.toRingHom he hv h2, φ x, by rw [hv]; exact h0,
      by rw [hv]; exact h3⟩
  have hc' : ¬ HasPositiveCorank w' K' := fun h => hc (by
    unfold HasPositiveCorank at h ⊢
    rw [hr, hs, ht]
    exact h)
  exact E.lift_comap hK hr hs ht (hA K' hV' hc')

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarEqualityTransfer

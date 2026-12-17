import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GaussNormBounds.StrictSliceBounds
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarValuationEmbeddings.AlgEquivInvariance
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.UniversalReductionProperties
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ShapeInvariance
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarEqualityTransfer

theorem lt_of_isAlgClosedNontrivialCountableValued (p : ℕ) [Fact p.Prime] {k : Type u} [Field k] [CharZero k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (hcomp : PositiveCharacteristic.IsCompleteValuation w)
    (hG : type_of% (_ : Desingularization.SemistableReduction.RegularModels.IsValuedFunctionFieldOverGround k w).2.1) (hp : w (p : Ω) < 1) : ReductionImplications.HasInitialReduction k Ω w := by
  intro K 𝒞 hV hc
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  let ι : Ω →+* Ω := RingHom.id Ω
  have hι : ∀ a : Ω, w (ι a) = w a := fun _ => rfl
  let g := ι.comp (algebraMap k Ω)
  have hS : MixedCharacteristic.HenselianCase.LocalReduction.SemistableReductionSetting p w g.fieldRange :=
    ⟨⟨inferInstance, hp⟩, inferInstance, hcomp, isAlgClosedNontrivialCountableValued_range w w ι hι hG⟩
  let E : ValuationEmbedding k (↥g.fieldRange) Ω Ω w w :=
    { e := g.rangeRestrictFieldEquiv
      ι := ι
      he := fun a => by
        show g a = ((g.rangeRestrictFieldEquiv a : g.fieldRange) : Ω)
        rw [RingHom.rangeRestrictFieldEquiv_apply_coe]
      hw := hι }
  let K' : IntermediateField (↥g.fieldRange) Ω :=
    Subfield.toIntermediateField (K.toSubfield.map ι) fun c =>
      Subfield.mem_map.2 ⟨_, K.algebraMap_mem (E.e.symm c), E.ι_algEquiv_symm c⟩
  have hK : ∀ y, y ∈ K' ↔ ∃ x ∈ K, E.ι x = y := fun y => Subfield.mem_map
  let f : K →+* K' :=
    { toFun := fun x => ⟨E.ι x, (hK _).2 ⟨x, x.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one E.ι)
      map_mul' := fun a b => Subtype.ext (map_mul E.ι (a : Ω) b)
      map_zero' := Subtype.ext (map_zero E.ι)
      map_add' := fun a b => Subtype.ext (map_add E.ι (a : Ω) b) }
  have hf : ∀ x : K, (f x : Ω) = E.ι x := fun _ => rfl
  let φ : K ≃+* K' := RingEquiv.ofBijective f
    ⟨fun a b h => Subtype.ext (E.ι.injective (by rw [← hf, ← hf, h])), fun y => by
      obtain ⟨x, hx, hxy⟩ := (hK _).1 y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  have hφ : ∀ x : K, ((φ x : K') : Ω) = E.ι x := fun _ => rfl
  have he : ∀ a, φ (algebraMap k K a) = algebraMap (↥g.fieldRange) K' (E.e a) := fun a =>
    Subtype.ext (by rw [hφ]; exact E.he a)
  have hv : ∀ x, restrict w K' (φ x) = restrict w K x := fun x => by
    show w ((φ x : K') : Ω) = w (x : Ω)
    rw [hφ]
    exact E.hw x
  have hr := rationalRank_eq E.e φ he hv
  have hs := residueField_trdeg_eq E.e φ he hv
  have ht := trdeg_eq E.e φ he
  have hV' : Desingularization.SemistableReduction.RegularModels.IsValuedFunctionFieldOverGround (↥g.fieldRange) (restrict w K') := by
    obtain ⟨h1, h2, x, h0, h3⟩ := hV
    exact ⟨essFiniteType E.e φ he h1, isAlgClosedNontrivialCountableValued_of E.e φ.toRingHom he hv h2, φ x, by rw [hv]; exact h0,
      by rw [hv]; exact h3⟩
  let E' : ValuationEmbedding (↥g.fieldRange) k Ω Ω w w :=
    { e := E.e.symm
      ι := ι
      he := fun a => (E.ι_algEquiv_symm a).symm
      hw := hι }
  have hK' : ∀ y, y ∈ K ↔ ∃ x ∈ K', E'.ι x = y := fun y =>
    ⟨fun hy => ⟨y, (hK y).2 ⟨y, hy, rfl⟩, rfl⟩, fun ⟨x, hx, hxy⟩ => by
      obtain ⟨z, hz, hzx⟩ := (hK x).1 hx
      have e1 : z = y := hzx.trans hxy
      exact e1 ▸ hz⟩
  exact E.lift_comap hK hr hs ht
    (sub_lt_of_isAlgClosedNontrivialCountableValued Fact.out hS (E'.comapMonomialChart hK' 𝒞 hr.symm hs.symm ht.symm) hV' hc)

theorem forall_lt_of_isAlgClosedNontrivialCountableValued : ReductionImplications.UniversalInitialReduction.{u} := fun p _ _ _ _ _ _ _ _ _ hc hG hp => lt_of_isAlgClosedNontrivialCountableValued p hc hG hp

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ShapeInvariance

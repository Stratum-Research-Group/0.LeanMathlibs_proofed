import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.TiltSubring.AlgClosedTiltField
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.Tilt.TiltFractionField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TiltOfAlgebraicClosure

open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationClosure

variable {p : ℕ} {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} [Fact p.Prime] [MixedCharValuedField p w]

variable (p w) in
noncomputable def sharp : tiltMaximalIdeal p w →* Ω := (untiltField p w).toMonoidHom

theorem sharpMap_apply (x : tiltMaximalIdeal p w) : sharp p w x = untiltField p w x := rfl

theorem pthRoot_algebraMap (N : ℕ) (z : tiltIntegers p w) :
    TiltOfAlgebraicClosure.root p N (algebraMap (tiltIntegers p w) (tiltMaximalIdeal p w) z) = algebraMap (tiltIntegers p w) (tiltMaximalIdeal p w) (tiltPthRoot N z) := by
  rw [RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_def, ← map_pow, rootComponent_pow]

theorem lift_intCast (a : ℕ → Ω) (ha : ∀ N, a (N + 1) ^ p = a N) (h0 : w (a 0) ≤ 1) :
    ∃ z : tiltMaximalIdeal p w, ∀ N, sharp p w (TiltOfAlgebraicClosure.root p N z) = a N := by
  have h1 : ∀ N, w (a N) ≤ 1 := by
    intro N
    induction N with
    | zero => exact h0
    | succ n ih =>
      rw [← ha, map_pow] at ih
      exact (pow_le_one_iff (Fact.out : p.Prime).ne_zero).1 ih
  let b : ℕ → integers w := fun N => ⟨a N, h1 N⟩
  have hb : ∀ N, b (N + 1) ^ p = b N := fun N => Subtype.ext (ha N)
  refine ⟨algebraMap _ _ (ofPthRootSeq b hb), fun N => ?_⟩
  rw [pthRoot_algebraMap, sharpMap_apply, untiltField_algebraMap, untilt_apply]
  exact congrArg Subtype.val (root_ofSeq b hb N)

variable (p w) in
theorem isTilt : IsTilt p w (tiltFieldValuation p w) (sharp p w) where
  isom := norm_fracSharp
  add_le x y hx hy := by
    obtain ⟨a, rfl⟩ := integers_fracValuation.exists_of_le_one hx
    obtain ⟨b, rfl⟩ := integers_fracValuation.exists_of_le_one hy
    rw [← map_add, sharpMap_apply, sharpMap_apply, sharpMap_apply, untiltField_algebraMap, untiltField_algebraMap,
      untiltField_algebraMap]
    exact valuation_untilt_add_sub_le a b
  lift a ha := by
    rcases le_total (w (a 0)) 1 with h | h
    · exact lift_intCast a ha h
    · obtain ⟨z, hz⟩ := lift_intCast (p := p) (fun N => (a N)⁻¹) (fun N => by rw [inv_pow, ha])
        (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)
      refine ⟨z⁻¹, fun N => ?_⟩
      have := hz N
      rw [sharpMap_apply] at this ⊢
      rw [map_inv₀, map_inv₀, this, inv_inv]
  complete := isComplete_fracValuation

variable (p w) in
noncomputable def completedAlgebraicClosureTilt (k : Type u) [Field k] [Algebra k Ω] : Subfield (tiltMaximalIdeal p w) :=
  tiltSubring (isTilt p w) MixedCharValuedField.wp_lt (⊥ : IntermediateField k Ω)

theorem mem_tilt {k : Type u} [Field k] [Algebra k Ω] {z : tiltMaximalIdeal p w} :
    z ∈ completedAlgebraicClosureTilt p w k ↔ ∀ N, MemAlgebraicClosure w (⊥ : IntermediateField k Ω) (untiltField p w (TiltOfAlgebraicClosure.root p N z)) :=
  Iff.rfl

theorem tiltAlgClosure_isAlgClosed [IsAlgClosed Ω] : IsAlgClosed (tiltMaximalIdeal p w) := by
  have h := tiltField_isAlgClosed (k := Ω) (isTilt p w) MixedCharValuedField.wp_lt MixedCharValuedField.wp_ne
  have htop : ∀ z : tiltMaximalIdeal p w,
      z ∈ tiltSubring (isTilt p w) MixedCharValuedField.wp_lt (⊥ : IntermediateField Ω Ω) := fun z N =>
    mem_closure_of_mem (IntermediateField.mem_bot.2 ⟨_, rfl⟩)
  let e : tiltSubring (isTilt p w) MixedCharValuedField.wp_lt (⊥ : IntermediateField Ω Ω) ≃+* tiltMaximalIdeal p w :=
    { toFun := fun x => x.1
      invFun := fun y => ⟨y, htop y⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact IsAlgClosed.of_ringEquiv _ _ e

section
variable {k : Type u} [Field k] [Algebra k Ω]

instance instCharPCompletedAlgebraicClosureTilt : CharP (completedAlgebraicClosureTilt p w k) p :=
  instCharPTiltSubring (isTilt p w) MixedCharValuedField.wp_lt

theorem tilt_perfectRing : PerfectRing (completedAlgebraicClosureTilt p w k) p := tiltSubfield_perfectRing (isTilt p w) MixedCharValuedField.wp_lt

theorem tilt_isAlgClosedNontrivialCountableValued (hG : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω))) :
    Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (PositiveCharacteristic.restrictChart (tiltFieldValuation p w) (completedAlgebraicClosureTilt p w k)) :=
  tiltField_isAlgClosedNontrivialCountableValued (isTilt p w) MixedCharValuedField.wp_lt MixedCharValuedField.wp_ne hG

theorem range_tilt [IsAlgClosed k] :
    Set.range (PositiveCharacteristic.restrictChart (tiltFieldValuation p w) (completedAlgebraicClosureTilt p w k)) = Set.range (w.comap (algebraMap k Ω)) :=
  range_tiltField (isTilt p w) MixedCharValuedField.wp_lt

theorem exists_sharp_eq_of_mem_tilt [IsAlgClosed k] (c : k) :
    ∃ z ∈ completedAlgebraicClosureTilt p w k, untiltField p w z = algebraMap k Ω c :=
  exists_sharp_eq (isTilt p w) roots_bot (IntermediateField.algebraMap_mem _ c)

theorem isTilt_tilt [IsAlgClosed Ω] (hG : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω))) :
    PositiveCharacteristic.LocalUniformizationSetting p (tiltFieldValuation p w) (completedAlgebraicClosureTilt p w k) :=
  ⟨inferInstance, tiltAlgClosure_isAlgClosed, isComplete_fracValuation, tilt_isAlgClosedNontrivialCountableValued hG⟩

end

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TiltOfAlgebraicClosure

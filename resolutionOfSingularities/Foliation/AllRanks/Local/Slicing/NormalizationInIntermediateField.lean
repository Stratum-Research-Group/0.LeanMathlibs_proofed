import Mathlib
import Foliation.AllRanks.Local.Slicing.KummerSubfieldSetup
import Foliation.Algebra.IntegralClosureFinite

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts

section Basic

variable {k E : Type u} [Field k] [CharZero k] [Field E] [Algebra k E] (K : IntermediateField k E)
  (O : Subalgebra k E)

def normalizationIn (F1 : IntermediateField K E) : Subalgebra k E :=
  (integralClosure O E).restrictScalars k ⊓ (F1.restrictScalars k).toSubalgebra

theorem mem_normalizationIn_iff (F1 : IntermediateField K E) {x : E} : x ∈ normalizationIn K O F1 ↔ IsIntegral O x ∧ x ∈ F1 := by
  show x ∈ (integralClosure O E).restrictScalars k ∧ x ∈ (F1.restrictScalars k).toSubalgebra ↔ _
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  exact Iff.rfl

theorem kummerNormalization_eq_normalizationIn {r : ℕ} (n : Fin r → E) (m : ℕ) : Statement.RationalCharts.kummerNormalization K O n m = normalizationIn K O (kummerField K n m) := rfl

theorem normalizationIn_mono {F1 F2 : IntermediateField K E} (h : F1 ≤ F2) : normalizationIn K O F1 ≤ normalizationIn K O F2 := fun x hx =>
  (mem_normalizationIn_iff K O F2).2 ⟨((mem_normalizationIn_iff K O F1).1 hx).1, h ((mem_normalizationIn_iff K O F1).1 hx).2⟩

variable (hOK : ∀ x ∈ O, x ∈ K)

noncomputable def algebraSubalgebraField : Algebra O K := (baseToField K O hOK).toAlgebra

include hOK in
theorem mem_normalizationIn_of_mem (F1 : IntermediateField K E) {x : E} (hx : x ∈ O) : x ∈ normalizationIn K O F1 :=
  (mem_normalizationIn_iff K O F1).2 ⟨isIntegral_algebraMap (x := (⟨x, hx⟩ : O)), F1.algebraMap_mem ⟨x, hOK x hx⟩⟩

variable (hfrac : ∀ x ∈ K, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ x = a / b)

include hOK hfrac in
theorem isFractionRing_subalgebra_field : @IsFractionRing O _ K _ (algebraSubalgebraField K O hOK) := by
  letI := algebraSubalgebraField K O hOK
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    rw [isUnit_iff_ne_zero]
    intro h
    have h2 : (y : E) = 0 := congrArg Subtype.val h
    exact (mem_nonZeroDivisors_iff_ne_zero.1 hy) (Subtype.ext h2)
  · intro z
    obtain ⟨a, ha, b, hb, hb0, hz⟩ := hfrac z z.2
    refine ⟨(⟨a, ha⟩, ⟨⟨b, hb⟩, mem_nonZeroDivisors_of_ne_zero (fun h => hb0 (congrArg Subtype.val h))⟩), ?_⟩
    apply Subtype.ext
    show (z : E) * b = a
    rw [hz]; field_simp
  · intro x y h
    refine ⟨1, ?_⟩
    have : (x : E) = y := congrArg (fun z : K => (z : E)) h
    rw [Subtype.ext this]

include hOK hfrac in
theorem exists_eq_div_normalizationIn [Algebra.IsAlgebraic K E] (F1 : IntermediateField K E) {x : E} (hx : x ∈ F1) :
    ∃ a ∈ normalizationIn K O F1, ∃ b ∈ O, b ≠ 0 ∧ x = a / b := by
  letI := algebraSubalgebraField K O hOK
  haveI := isFractionRing_subalgebra_field K O hOK hfrac
  haveI : IsScalarTower O K E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h1 : IsAlgebraic K x := Algebra.IsAlgebraic.isAlgebraic x
  have h2 : IsAlgebraic O x := (IsFractionRing.isAlgebraic_iff O K E).2 h1
  obtain ⟨y, hy0, hy⟩ := h2.exists_integral_multiple
  have hy0' : (y : E) ≠ 0 := fun h => hy0 (Subtype.ext h)
  have hyF : (y : E) ∈ F1 := F1.algebraMap_mem ⟨y, hOK y y.2⟩
  refine ⟨(y : E) * x, (mem_normalizationIn_iff K O F1).2 ⟨?_, F1.mul_mem hyF hx⟩, y, y.2, hy0', ?_⟩
  · rw [Algebra.smul_def] at hy; exact hy
  · field_simp

include hOK hfrac in
theorem isNoetherianRing_normalizationIn [IsNoetherianRing O] [IsIntegrallyClosed O] (F1 : IntermediateField K E)
    [FiniteDimensional K F1] : IsNoetherianRing (normalizationIn K O F1) := by
  letI := algebraSubalgebraField K O hOK
  haveI := isFractionRing_subalgebra_field K O hOK hfrac
  haveI : IsScalarTower O K E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI hfin := Algebra.integralClosureFiniteCharZero O K E F1
  haveI : IsNoetherianRing (Algebra.integralClosureIn O F1) := IsNoetherianRing.of_finite O _
  have heq : (Algebra.integralClosureIn O F1).toSubring = (normalizationIn K O F1).toSubring := by
    ext x
    show x ∈ Algebra.integralClosureIn O F1 ↔ x ∈ normalizationIn K O F1
    rw [Algebra.mem_integralClosureIn, mem_normalizationIn_iff]
  exact isNoetherianRing_of_ringEquiv _ (RingEquiv.subringCongr heq)

include hOK hfrac in
theorem isIntegrallyClosed_normalizationIn (F1 : IntermediateField K E) [FiniteDimensional K F1] : IsIntegrallyClosed (normalizationIn K O F1) := by
  letI := algebraSubalgebraField K O hOK
  haveI := isFractionRing_subalgebra_field K O hOK hfrac
  haveI : IsScalarTower O K E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Algebra O F1 := ((algebraMap K F1).comp (algebraMap O K)).toAlgebra
  haveI : IsScalarTower O K F1 := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower O F1 E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI := integralClosure.isIntegrallyClosedOfFiniteExtension (R := O) K (L := F1)
  let f : F1 →ₐ[O] E := (IsScalarTower.toAlgHom O F1 E)
  have hf : Function.Injective f := (algebraMap F1 E).injective
  let eqv : integralClosure O F1 ≃+* normalizationIn K O F1 :=
    { toFun := fun z => ⟨((z : F1) : E), (mem_normalizationIn_iff K O F1).2
        ⟨(isIntegral_algHom_iff f hf).2 z.2, (z : F1).2⟩⟩
      invFun := fun w => ⟨⟨w, ((mem_normalizationIn_iff K O F1).1 w.2).2⟩,
        ((isIntegral_algHom_iff f hf).1 ((mem_normalizationIn_iff K O F1).1 w.2).1)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact IsIntegrallyClosed.of_equiv eqv

end Basic

end Foliation.AllRanks.Local.Slicing

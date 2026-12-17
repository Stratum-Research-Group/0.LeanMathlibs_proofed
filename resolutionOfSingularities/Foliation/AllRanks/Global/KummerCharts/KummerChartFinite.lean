import Foliation.AllRanks.Global.KummerCharts.KummerChartNormal

namespace Foliation.AllRanks.Global.KummerCharts
open Polynomial Statement.RationalCharts

universe u

section Frac

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

@[reducible] noncomputable def algebraToFunctionField (K : IntermediateField k E) (A : Subalgebra k E) (hAK : ∀ a ∈ A, a ∈ K) :
    Algebra A K :=
  RingHom.toAlgebra
    { toFun := fun a => ⟨a, hAK a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

theorem algebraToFunctionField_isScalarTower (K : IntermediateField k E) (A : Subalgebra k E) (hAK : ∀ a ∈ A, a ∈ K) :
    letI := algebraToFunctionField K A hAK; IsScalarTower A K E := by
  letI := algebraToFunctionField K A hAK
  exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem algebraToFunctionField_isFractionRing (K : IntermediateField k E) (A : Subalgebra k E) (hAK : ∀ a ∈ A, a ∈ K)
    (hfrac : ∀ x ∈ K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) :
    letI := algebraToFunctionField K A hAK; IsFractionRing A K := by
  letI := algebraToFunctionField K A hAK
  have hinj : Function.Injective (algebraMap A K) := fun a b h => Subtype.ext (congrArg Subtype.val h :)
  refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
  · intro ⟨d, hd⟩
    refine IsUnit.mk0 _ ?_
    intro h0
    exact (mem_nonZeroDivisors_iff_ne_zero.1 hd) (hinj (by rw [h0, _root_.map_zero]))
  · intro z
    obtain ⟨a, ha, b, hb, hb0, hz⟩ := hfrac z z.2
    refine ⟨(⟨a, ha⟩, ⟨⟨b, hb⟩, mem_nonZeroDivisors_of_ne_zero ?_⟩), ?_⟩
    · intro h; exact hb0 (congrArg Subtype.val h)
    · apply Subtype.ext
      show (z : E) * b = a
      rw [hz, div_mul_cancel₀ _ hb0]
  · intro x y h
    exact ⟨1, by rw [hinj h]⟩

theorem exists_isIntegral_mul_of_isAlgebraic (K : IntermediateField k E) (A : Subalgebra k E) (hAK : ∀ a ∈ A, a ∈ K)
    (hfrac : ∀ x ∈ K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) {x : E} (hx : IsAlgebraic K x) :
    ∃ d ∈ A, d ≠ 0 ∧ IsIntegral A (d * x) := by
  letI := algebraToFunctionField K A hAK
  haveI := algebraToFunctionField_isScalarTower K A hAK
  haveI := algebraToFunctionField_isFractionRing K A hAK hfrac
  have hxA : IsAlgebraic A x := (IsFractionRing.isAlgebraic_iff A K E).2 hx
  obtain ⟨d, hd, hint⟩ := hxA.exists_integral_multiple
  refine ⟨d, d.2, fun h => hd (Subtype.ext h), ?_⟩
  rw [Algebra.smul_def] at hint
  exact hint

theorem exists_kummerChart_div_eq (K : IntermediateField k E) (A : Subalgebra k E) (piA : Ideal A) {r' t : ℕ}
    (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) (hD : IsKummerDatum K A piA G m h e) :
    ∀ x ∈ kummerField K G m h e, ∃ a ∈ kummerChart K A G m h e, ∃ b ∈ kummerChart K A G m h e, b ≠ 0 ∧ x = a / b := by
  haveI := hD.isAlgClosed_ambient
  have hG : ∀ i, G i ∈ K := fun i => (hD.frame_mem_ne_zero i).1
  have hh : ∀ a, h a ∈ K := fun a => (hD.equation_mem_ne_zero a).1
  haveI := kummerExtension_finiteDimensional K G m h e hG hh hD.rootDegree_pos hD.equationOrder_pos
  intro x hx
  have hxL : x ∈ kummerExtension K G m h e := hx
  have hint : IsIntegral K (⟨x, hxL⟩ : kummerExtension K G m h e) := Algebra.IsIntegral.isIntegral _
  have hint' : IsIntegral K x := by
    have := hint.map (kummerExtension K G m h e).val
    simpa using this
  obtain ⟨d, hdA, hd0, hdx⟩ := exists_isIntegral_mul_of_isAlgebraic K A hD.mem_functionField hD.exists_eq_div hint'.isAlgebraic
  have hdC := le_kummerChart K A G m h e hD.mem_functionField hdA
  refine ⟨d * x, ⟨hdx, ?_⟩, d, hdC, hd0, by field_simp⟩
  show d * x ∈ kummerField K G m h e
  exact mul_mem (hdC.2 : d ∈ kummerField K G m h e) hx

end Frac

section Finite

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem kummerChart_finite (K : IntermediateField k E) (A : Subalgebra k E) (piA : Ideal A) {r' t : ℕ}
    (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) (hD : IsKummerDatum K A piA G m h e) :
    ∃ s : Finset E, (∀ x ∈ s, x ∈ kummerChart K A G m h e) ∧
      ∀ x ∈ kummerChart K A G m h e, x ∈ Submodule.span A (s : Set E) := by
  classical
  haveI := hD.isAlgClosed_base; haveI := hD.charZero_base; haveI := hD.isAlgClosed_ambient
  have hG : ∀ i, G i ∈ K := fun i => (hD.frame_mem_ne_zero i).1
  have hh : ∀ a, h a ∈ K := fun a => (hD.equation_mem_ne_zero a).1
  haveI := kummerExtension_finiteDimensional K G m h e hG hh hD.rootDegree_pos hD.equationOrder_pos
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : Algebra.IsAlgebraic K (kummerExtension K G m h e) := Algebra.IsAlgebraic.of_finite _ _
  haveI : Algebra.IsSeparable K (kummerExtension K G m h e) := inferInstance
  letI := algebraToFunctionField K A hD.mem_functionField
  haveI := algebraToFunctionField_isScalarTower K A hD.mem_functionField
  haveI := algebraToFunctionField_isFractionRing K A hD.mem_functionField hD.exists_eq_div
  haveI : IsIntegrallyClosed A := hD.isIntegrallyClosed
  haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hD.fg
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  set L := kummerExtension K G m h e with hL
  set C := kummerChart K A G m h e with hC
  letI iAL : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  haveI : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hCL : ∀ c ∈ C, c ∈ L := fun c hc => hc.2
  letI iCL : Algebra C L := RingHom.toAlgebra
    { toFun := fun c => ⟨c, hCL c c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI iAC : Algebra A C := algebraOfLE (le_kummerChart K A G m h e hD.mem_functionField)
  haveI : IsScalarTower A C L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower A C E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let vL : L →ₐ[A] E :=
    { toRingHom := L.val.toRingHom
      commutes' := fun _ => rfl }
  have hvL : Function.Injective vL := Subtype.val_injective
  haveI : IsIntegralClosure C A L :=
    { algebraMap_injective := fun a b hab => Subtype.ext (congrArg Subtype.val hab :)
      isIntegral_iff := by
        intro x
        rw [← isIntegral_algHom_iff vL hvL]
        constructor
        · intro hx
          exact ⟨⟨(x : E), hx, x.2⟩, rfl⟩
        · rintro ⟨y, rfl⟩
          exact y.2.1 }
  haveI : Module.Finite A C := IsIntegralClosure.finite A K L C
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := C)
  refine ⟨s.image Subtype.val, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨y, -, rfl⟩ := hx
    exact y.2
  · intro x hx
    let f : C →ₗ[A] E := (IsScalarTower.toAlgHom A C E).toLinearMap
    have h1 : (⟨x, hx⟩ : C) ∈ Submodule.span A (s : Set C) := by rw [hs]; trivial
    have h2 := Submodule.mem_map_of_mem (f := f) h1
    rw [Submodule.map_span] at h2
    have h3 : f ⟨x, hx⟩ = x := rfl
    have h4 : (f '' (s : Set C)) = ((s.image Subtype.val : Finset E) : Set E) := by
      ext z; simp [f]
    rw [h4, h3] at h2
    exact h2

end Finite

end Foliation.AllRanks.Global.KummerCharts

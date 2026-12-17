import Foliation.AllRanks.Global.Assembly.KummerChartLayerStatements
import Foliation.Curves.GaloisCharts.FunctionFieldOfSpecDomain
import Foliation.Curves.GaloisCharts.AwayLocalizationFunctionField
import Foliation.AllRanks.Global.InvariantIdeals.DerivationExtensionToClosure

open AlgebraicGeometry CategoryTheory Foliation.Statement RationalCharts

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Assembly

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def subalgebraToIntermediateField (L : IntermediateField k E) (B : Subalgebra k E) (hBL : B ≤ L.toSubalgebra) : B →+* L where
  toFun b := ⟨b, hBL b.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem isFractionRing_kummerField (L : IntermediateField k E) (B : Subalgebra k E) (hBL : B ≤ L.toSubalgebra)
    (hfrac : ∀ z ∈ L, ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ z = a / b) :
    @IsFractionRing B _ L _ (subalgebraToIntermediateField L B hBL).toAlgebra := by
  letI := (subalgebraToIntermediateField L B hBL).toAlgebra
  have hinj : Function.Injective (algebraMap B L) := fun a b h =>
    Subtype.ext (congrArg (fun x : L => (x : E)) h)
  refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
  · intro ⟨d, hd⟩
    refine IsUnit.mk0 _ ?_
    intro h0
    exact (mem_nonZeroDivisors_iff_ne_zero.1 hd) (hinj (by rw [h0, map_zero]))
  · intro z
    obtain ⟨a, ha, b, hb, hb0, hz⟩ := hfrac z z.2
    refine ⟨(⟨a, ha⟩, ⟨⟨b, hb⟩, mem_nonZeroDivisors_of_ne_zero ?_⟩), ?_⟩
    · intro h; exact hb0 (congrArg Subtype.val h)
    · apply Subtype.ext
      show (z : E) * b = a
      rw [hz, div_mul_cancel₀ _ hb0]
  · intro x y h
    exact ⟨1, by rw [hinj h]⟩

noncomputable def fieldEquivFunctionFieldSpec (L : IntermediateField k E) (B : Subalgebra k E) (hBL : B ≤ L.toSubalgebra)
    (hfrac : ∀ z ∈ L, ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ z = a / b) : L ≃+* (Spec (.of B)).functionField :=
  letI := (subalgebraToIntermediateField L B hBL).toAlgebra
  letI := specFunctionFieldAlgebra B
  haveI := isFractionRing_kummerField L B hBL hfrac
  haveI : IsFractionRing B (Spec (.of B)).functionField := Curves.GaloisCharts.isFractionRing_specFunctionFieldOfDomain B
  (IsLocalization.algEquiv (nonZeroDivisors B) L (Spec (.of B)).functionField).toRingEquiv

theorem fieldEquivFunctionFieldSpec_subalgebraToIntermediateField (L : IntermediateField k E) (B : Subalgebra k E) (hBL : B ≤ L.toSubalgebra)
    (hfrac : ∀ z ∈ L, ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ z = a / b) (b : B) :
    letI := specFunctionFieldAlgebra B
    fieldEquivFunctionFieldSpec L B hBL hfrac (subalgebraToIntermediateField L B hBL b) = algebraMap B (Spec (.of B)).functionField b := by
  letI := (subalgebraToIntermediateField L B hBL).toAlgebra
  letI := specFunctionFieldAlgebra B
  haveI := isFractionRing_kummerField L B hBL hfrac
  haveI : IsFractionRing B (Spec (.of B)).functionField := Curves.GaloisCharts.isFractionRing_specFunctionFieldOfDomain B
  exact (IsLocalization.algEquiv (nonZeroDivisors B) L (Spec (.of B)).functionField).commutes b

theorem fieldEquivFunctionFieldSpec_algebraMap (L : IntermediateField k E) (B : Subalgebra k E) (hBL : B ≤ L.toSubalgebra)
    (hfrac : ∀ z ∈ L, ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ z = a / b) (c : k) :
    letI := specFunctionFieldAlgebra B
    letI := specFunctionFieldKAlgebra k B
    fieldEquivFunctionFieldSpec L B hBL hfrac (algebraMap k L c) = algebraMap k (Spec (.of B)).functionField c := by
  letI := specFunctionFieldAlgebra B
  letI := specFunctionFieldKAlgebra k B
  have h1 : algebraMap k L c = subalgebraToIntermediateField L B hBL (algebraMap k B c) := Subtype.ext rfl
  rw [h1, fieldEquivFunctionFieldSpec_subalgebraToIntermediateField]
  rfl

noncomputable def baseFieldToChartFunctionField (K L : IntermediateField k E) (hKL : K ≤ L) (B : Subalgebra k E) (hBL : B ≤ L.toSubalgebra)
    (hfrac : ∀ z ∈ L, ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ z = a / b) : K →+* (Spec (.of B)).functionField :=
  (fieldEquivFunctionFieldSpec L B hBL hfrac).toRingHom.comp (IntermediateField.inclusion hKL).toRingHom

theorem baseFieldToChartFunctionField_apply (K L : IntermediateField k E) (hKL : K ≤ L) (B : Subalgebra k E) (hBL : B ≤ L.toSubalgebra)
    (hfrac : ∀ z ∈ L, ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ z = a / b) (a : K) :
    baseFieldToChartFunctionField K L hKL B hBL hfrac a = fieldEquivFunctionFieldSpec L B hBL hfrac (IntermediateField.inclusion hKL a) := rfl

theorem isAlgebraic_of_le_intermediateField (K L : IntermediateField k E) (hKL : K ≤ L) (hK : Algebra.IsAlgebraic K E) :
    Algebra.IsAlgebraic L E := by
  refine ⟨fun x => ?_⟩
  obtain ⟨p, hp0, hpx⟩ := hK.isAlgebraic x
  let φ : K →+* L := (IntermediateField.inclusion hKL).toRingHom
  refine ⟨p.map φ, (Polynomial.map_ne_zero_iff φ.injective).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact hpx

theorem derivation_mapsTo_kummerField [CharZero k] (K L : IntermediateField k E) (hKum : IsKummerRadicalExtension K L) (θ : Derivation k E E)
    (D : Derivation k K K) (hθ : ∀ a : K, θ (a : E) = ((D a : K) : E)) : ∀ z ∈ L, θ z ∈ L := by
  obtain ⟨t, h, e, he, hh, hL⟩ := hKum
  set S : Set E := {z : E | ∃ a, z ^ e a = ((h a : K) : E)}
  let M : IntermediateField K E := IntermediateField.adjoin K S
  have hKM : ∀ a : K, (a : E) ∈ M := fun a => M.algebraMap_mem a
  let T : IntermediateField K E :=
    { carrier := {z | z ∈ M ∧ θ z ∈ M}
      mul_mem' := fun {a b} ha hb => ⟨M.mul_mem ha.1 hb.1, by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact M.add_mem (M.mul_mem ha.1 hb.2) (M.mul_mem hb.1 ha.2)⟩
      one_mem' := ⟨M.one_mem, by rw [Derivation.map_one_eq_zero]; exact M.zero_mem⟩
      add_mem' := fun {a b} ha hb => ⟨M.add_mem ha.1 hb.1, by rw [map_add]; exact M.add_mem ha.2 hb.2⟩
      zero_mem' := ⟨M.zero_mem, by rw [map_zero]; exact M.zero_mem⟩
      algebraMap_mem' := fun c => ⟨M.algebraMap_mem c, by
        show θ (c : E) ∈ M
        rw [hθ]; exact hKM _⟩
      inv_mem' := fun a ha => ⟨M.inv_mem ha.1, by
        rw [Derivation.leibniz_inv, smul_eq_mul]
        exact M.mul_mem (M.neg_mem (by exact pow_mem (M.inv_mem ha.1) 2)) ha.2⟩ }
  have hST : S ⊆ T := by
    rintro z ⟨a, hz⟩
    have hzM : z ∈ M := IntermediateField.subset_adjoin K S ⟨a, hz⟩
    refine ⟨hzM, ?_⟩
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow (he a).ne'] at hz
      exact hh a (Subtype.ext (by simpa using hz.symm))
    have hE0 : ((e a : ℕ) : E) ≠ 0 := by
      haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
      exact Nat.cast_ne_zero.2 (he a).ne'
    have h1 : θ (z ^ e a) = ((D (h a) : K) : E) := by rw [hz, hθ]
    rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h1
    have hne : ((e a : ℕ) : E) * z ^ (e a - 1) ≠ 0 := mul_ne_zero hE0 (pow_ne_zero _ hz0)
    have h2 : θ z = ((D (h a) : K) : E) / (((e a : ℕ) : E) * z ^ (e a - 1)) := by
      rw [eq_div_iff hne, ← h1]; ring
    rw [h2]
    refine M.div_mem (hKM _) (M.mul_mem ?_ (by exact pow_mem hzM _))
    exact M.natCast_mem _
  have hMT : M ≤ T := IntermediateField.adjoin_le_iff.2 hST
  intro z hz
  rw [hL] at hz
  have := (hMT hz).2
  rw [hL]; exact this

end Foliation.AllRanks.Global.Assembly

import Mathlib
import Foliation.AllRanks.Local.Slicing.DerivationsEssEtaleExtension

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts CodimOne.PowerSeries Slicing

variable {k E : Type u} [Field k] [CharZero k] [Field E] [Algebra k E]

def fractionIntermediateFieldOver (K : IntermediateField k E) (A : Subalgebra k E)
    (hfrac : ∀ x ∈ K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) : IntermediateField K E :=
  (fractionSubfield A).toIntermediateField (fun x => hfrac x x.2)

theorem derivation_apply_mem_fractionSubfield (K : IntermediateField k E) [Algebra.IsAlgebraic K E] (A : Subalgebra k E)
    (hfrac : ∀ x ∈ K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) (θ : Derivation k E E) (D : Derivation k K K)
    (hθ : ∀ a : K, θ (a : E) = ((D a : K) : E)) : ∀ z ∈ fractionSubfield A, θ z ∈ fractionSubfield A := by
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let Lf := fractionIntermediateFieldOver K A hfrac
  haveI : IsScalarTower k Lf E := IsScalarTower.of_algebraMap_eq (fun c => rfl)
  haveI : Algebra.IsAlgebraic K Lf := inferInstance
  haveI : Algebra.IsSeparable K Lf := inferInstance
  haveI : Algebra.FormallyEtale K Lf := Algebra.FormallyEtale.of_isSeparable K Lf
  obtain ⟨D', hD'⟩ := Curves.GaloisCharts.derivation_extend_of_formallyEtale (R := k) (S := K) (T := Lf) (M := Lf)
    ((Algebra.linearMap K Lf).compDer D)
  have key := Curves.GaloisCharts.derivation_ext_of_formallyUnramified (R := k) (S := K) (T := Lf) (M := E) (θ.compAlgebraMap Lf)
    ((Algebra.linearMap Lf E).compDer D') (fun a => by
      rw [Derivation.compAlgebraMap_apply, ← IsScalarTower.algebraMap_apply]
      show θ (algebraMap K E a) = ((D' (algebraMap K Lf a) : Lf) : E)
      rw [hD' a]
      exact hθ a)
  intro z hz
  have h2 := congrArg (fun D : Derivation k Lf E => D ⟨z, hz⟩) key
  have h3 : θ z = ((D' ⟨z, hz⟩ : Lf) : E) := h2
  rw [h3]
  exact (D' ⟨z, hz⟩).2

theorem derivation_eq_zero_of_vanish_on_subalgebra (K : IntermediateField k E) [Algebra.IsAlgebraic K E] (A : Subalgebra k E)
    (hfrac : ∀ x ∈ K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) (θ : Derivation k E E)
    (h : ∀ s ∈ A, θ s = 0) : θ = 0 := by
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let Lf := fractionIntermediateFieldOver K A hfrac
  haveI : CharZero Lf := charZero_of_injective_algebraMap (algebraMap K Lf).injective
  haveI : IsScalarTower k Lf E := IsScalarTower.of_algebraMap_eq (fun c => rfl)
  haveI : Algebra.IsAlgebraic Lf E := Algebra.IsAlgebraic.tower_top (K := K) Lf
  haveI : Algebra.IsSeparable Lf E := inferInstance
  haveI : Algebra.FormallyUnramified Lf E := Algebra.FormallyUnramified.of_isSeparable Lf E
  have hL : ∀ z ∈ fractionSubfield A, θ z = 0 := by
    rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
    rw [Derivation.leibniz_div, h a ha, h b hb]; simp
  have key := Curves.GaloisCharts.derivation_ext_of_formallyUnramified (R := k) (S := Lf) (T := E) (M := E) θ 0 (fun z => by
    rw [Derivation.zero_apply]; exact hL z z.2)
  exact key

end Foliation.AllRanks.Local.Slicing

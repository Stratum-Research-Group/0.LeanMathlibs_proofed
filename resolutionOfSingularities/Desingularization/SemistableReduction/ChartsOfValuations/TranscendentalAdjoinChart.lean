import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductions
import Desingularization.SemistableReduction.ChartsOfValuations.ValuationIndependence
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization

namespace TranscendentalAdjunction
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem essFiniteType_sup_adjoin_of_valuation_le_one (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {l : IntermediateField k Ω}
    (C : MonomialChart w l) {T : Ω} (hT : w T ≤ 1) :
    Algebra.EssFiniteType k (l ⊔ k⟮T⟯ : IntermediateField k Ω) := by
  obtain ⟨B, hB, -⟩ := C.exists_isAffineModel_localRing_eq
  have := hB.sup_adjoin hw {T} (by simpa using hT)
  rw [Finset.coe_singleton] at this
  exact this.essFiniteType

theorem exists_isResidueMinpolyLift (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) (hA : AbhyankarInequality k Ω w)
    (hR : ResidueTranscendentalOrHasMinpoly k Ω w) {l K : IntermediateField k Ω} (C : MonomialChart w l)
    (hK : Algebra.EssFiniteType k K) (hS : Desingularization.residueTrdeg k (Desingularization.restrict w l) = Desingularization.residueTrdeg k (Desingularization.restrict w K))
    (hlK : l ≤ K) {z : Ω} (hz : z ∈ K) (hz1 : w z ≤ 1) : ∃ h, IsResidueMinpolyLift w C.R z h := by
  rcases hR l C z hz1 with ⟨h1, -⟩ | h
  · exfalso
    have := le_resTrdeg_of_resIndep hw hA hK (W := Fin.snoc (α := fun _ => Ω) C.W z) (fun i => ?_) h1
    · rw [← hS, ← C.s_eq] at this; omega
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hz
      · simpa using hlK (C.mem_field_of_mem_localRing (C.W_mem j))
  · exact h

theorem polynomial_eval_mem_of_coeff_mem {R : Subalgebra k Ω} {P : Polynomial Ω} (hP : ∀ i, P.coeff i ∈ R) {a : Ω}
    (ha : a ∈ R) : P.eval a ∈ R := by
  rw [eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hP i) (pow_mem ha _)

end TranscendentalAdjunction

end Desingularization.SemistableReduction.Charts

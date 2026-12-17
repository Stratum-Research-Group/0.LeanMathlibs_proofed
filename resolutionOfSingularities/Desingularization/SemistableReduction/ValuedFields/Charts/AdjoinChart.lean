import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.Charts.ChartDescent
import Desingularization.SemistableReduction.ValuedFields.Charts.ResidueFieldExtension
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.InitialIdeals.AbhyankarInequality
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ValuationProperties
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuationCharts
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

namespace AdjoinChart
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem isAlgClosedNontrivialCountableValued_of_chart (hw : ValuedFieldExtensions.trivialValuation k Ω w) {l : IntermediateField k Ω} (C : MonomialChart w l) :
    type_of% (Or.resolve_left hw fun h => ne_of_lt C.pi_lt (h _ C.pi_ne)) :=
  Or.resolve_left hw fun h => ne_of_lt C.pi_lt (h _ C.pi_ne)

theorem essFiniteType_sup {l : IntermediateField k Ω}
    (C : MonomialChart w l) {T : Ω} (hT : w T ≤ 1) :
    Algebra.EssFiniteType k (l ⊔ k⟮T⟯ : IntermediateField k Ω) := by
  obtain ⟨B, hB, -⟩ := C.exists_isAffine
  have := hB.sup_adjoin {T} (by simpa using hT)
  rw [Finset.coe_singleton] at this
  exact this.essFiniteType

theorem exists_minimal_residue (hw : ValuedFieldExtensions.trivialValuation k Ω w) (hA : IsAbhyankar k Ω w)
    (hR : ResidueFieldDichotomy k Ω w) {l K : IntermediateField k Ω} (C : MonomialChart w l)
    (hK : Algebra.EssFiniteType k K) (hS : residueTranscendenceDegree k (restrict w l) = residueTranscendenceDegree k (restrict w K))
    (hlK : l ≤ K) {z : Ω} (hz : z ∈ K) (hz1 : w z ≤ 1) : ∃ h, IsMinimalOverResidueField w C.R z h := by
  rcases hR l C z hz1 with ⟨h1, -⟩ | h
  · exfalso
    have := le_trdeg_residueField hw hA hK (W := Fin.snoc (α := fun _ => Ω) C.W z) (fun i => ?_) h1
    · rw [← hS, ← C.s_eq] at this; omega
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hz
      · simpa using hlK (C.mem_field (C.W_mem j))
  · exact h

theorem eval_mem {R : Subalgebra (valuationRing k w) Ω} {P : Polynomial Ω} (hP : ∀ i, P.coeff i ∈ R) {a : Ω}
    (ha : a ∈ R) : P.eval a ∈ R := by
  rw [eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hP i) (pow_mem ha _)

end AdjoinChart

end Desingularization.SemistableReduction.RegularModels.ValuationCharts

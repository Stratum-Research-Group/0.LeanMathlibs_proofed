import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.StandardCoordinateModel
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomology.ChartAlgebra
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionData.ValuationEstimates
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTransfer

open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω}

theorem mem_of_isAlgClosedNontrivialCountableValued (C : MonomialChart w K) (i : C.Index) : tauConstant w C i ∈ C.R := by
  rcases i with a | b | c
  · exact (C.x_mem a).1
  · exact add_mem (one_mem _) (C.y_mem b).1
  · exact C.W_mem c

theorem pi_le_of_isAlgClosedNontrivialCountableValued (C : MonomialChart w K) (i : C.Index) : w (algebraMap k Ω C.π) ≤ w (tauConstant w C i) := by
  classical
  rcases i with a | b | c
  · change _ ≤ w (C.x a)
    rw [← C.prod_eq, ← Finset.mul_prod_erase Finset.univ C.x (Finset.mem_univ a), map_mul, map_mul, map_prod]
    have h1 : ∏ i ∈ Finset.univ.erase a, w (C.x i) ≤ 1 := Finset.prod_le_one' (fun i _ => (C.x_mem i).2.le)
    calc w C.x0 * (w (C.x a) * ∏ i ∈ Finset.univ.erase a, w (C.x i)) ≤ 1 * (w (C.x a) * 1) := by
          gcongr
          exact C.x0_mem.2.le
      _ = w (C.x a) := by ring
  · change _ ≤ w (1 + C.y b)
    rw [Valuation.map_one_add_of_lt w (C.y_mem b).2]
    exact C.pi_lt.le
  · change _ ≤ w (C.W c)
    have := C.resIndep (MvPolynomial.X c) (fun d => by
      rw [MvPolynomial.coeff_X]; split_ifs <;> simp) ⟨Finsupp.single c 1, by simp⟩
    rw [MvPolynomial.aeval_X] at this
    rw [this]
    exact C.pi_lt.le

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTransfer

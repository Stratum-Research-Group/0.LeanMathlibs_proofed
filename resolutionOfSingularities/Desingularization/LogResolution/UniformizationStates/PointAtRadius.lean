import Desingularization.LogResolution.UniformizationStates.RationalFunctionRepresentation
open Polynomial
open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

variable {C N N' : Type u} [NormedField C] [NormedField N] [NormedField N'] [NormedAlgebra C N]
  [NormedAlgebra C N'] (a : N) (hN : ∀ n : N, ∃ P Q : C[X], n = aeval a P / aeval a Q)

noncomputable def denominator (z : N ⊗[C] N') : C[X] := Classical.choose (exists_mul_evalAtTmulOne_eq_evalAtTmulOne a hN z)

noncomputable def numerator (z : N ⊗[C] N') : N'[X] :=
  Classical.choose (Classical.choose_spec (exists_mul_evalAtTmulOne_eq_evalAtTmulOne a hN z)).2

theorem aeval_denominator_ne_zero (z : N ⊗[C] N') : aeval a (denominator a hN z) ≠ 0 :=
  (Classical.choose_spec (exists_mul_evalAtTmulOne_eq_evalAtTmulOne a hN z)).1

theorem mul_evalAtTmulOne_denominator_eq_numerator (z : N ⊗[C] N') :
    z * evalAtTmulOne (C := C) (N' := N') a ((denominator a hN z).map (algebraMap C N')) = evalAtTmulOne a (numerator a hN z) :=
  Classical.choose_spec (Classical.choose_spec (exists_mul_evalAtTmulOne_eq_evalAtTmulOne a hN z)).2

noncomputable def pointAtRadius (x : N ⊗[C] N' → ℝ) (r : ℝ) (z : N ⊗[C] N') : ℝ :=
  Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius (evalAtTmulOne (C := C) (N' := N') a) x r (numerator a hN z) / ‖aeval a (denominator a hN z)‖

variable {a hN} {x : N ⊗[C] N' → ℝ} {r : ℝ}

theorem pointAtRadius_eq_seminormOfRadius_div [IsAlgClosed C] (ha : Transcendental C a) (hx : x ∈ tensorSpectrum C N N') (hr : 0 ≤ r)
    (hρ : ∀ c : C, r ≤ ‖a - algebraMap C N c‖) (z : N ⊗[C] N') (Q : C[X]) (hQ : aeval a Q ≠ 0)
    (f : N'[X]) (hf : z * evalAtTmulOne (C := C) (N' := N') a (Q.map (algebraMap C N')) = evalAtTmulOne a f) :
    pointAtRadius a hN x r z = Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius (evalAtTmulOne (C := C) (N' := N') a) x r f / ‖aeval a Q‖ := by
  obtain ⟨hv, -⟩ := isMulUltrametricSeminorm_of_mem_tensorSpectrum hx
  have e : numerator a hN z * Q.map (algebraMap C N') = f * (denominator a hN z).map (algebraMap C N') := by
    apply evalAtTmulOne_injective a ha
    rw [map_mul, map_mul, ← mul_evalAtTmulOne_denominator_eq_numerator a hN z, ← hf]; ring
  have e2 := congrArg (Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius (evalAtTmulOne (C := C) (N' := N') a) x r) e
  rw [Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius_mul hv hr, Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius_mul hv hr, seminormOfRadius_map a hx hr hρ, seminormOfRadius_map a hx hr hρ] at e2
  rw [pointAtRadius, div_eq_div_iff (norm_ne_zero_iff.mpr (aeval_denominator_ne_zero a hN z)) (norm_ne_zero_iff.mpr hQ), e2]

theorem pointAtRadius_zero (hx : x ∈ tensorSpectrum C N N') : pointAtRadius a hN x 0 = x := by
  obtain ⟨hv, -⟩ := isMulUltrametricSeminorm_of_mem_tensorSpectrum hx
  funext z
  rw [pointAtRadius, Desingularization.NonarchimedeanAnalysis.DiscSeminorms.seminormOfRadius_zero hv, ← mul_evalAtTmulOne_denominator_eq_numerator a hN z, hx.1, apply_evalAtTmulOne_map a hx, mul_div_assoc,
    div_self (norm_ne_zero_iff.mpr (aeval_denominator_ne_zero a hN z)), mul_one]

theorem continuous_pointAtRadius : Continuous fun r => pointAtRadius a hN x r := by
  refine continuous_pi fun z => ?_
  exact (Desingularization.NonarchimedeanAnalysis.DiscSeminorms.continuous_seminormOfRadius _).div_const _

theorem pointAtRadius_distToBaseField_eq {y : N ⊗[C] N' → ℝ} (hx : x ∈ tensorSpectrum C N N') (hy : y ∈ tensorSpectrum C N N') :
    pointAtRadius a hN x (distToBaseField (C := C) a) = pointAtRadius a hN y (distToBaseField (C := C) a) := by
  funext z
  rw [pointAtRadius, pointAtRadius, seminormOfRadius_distToBaseField_eq a hx hy]

end Desingularization.LogResolution.AlgClosedValuedFields.SimpleAdjoinConnectedness

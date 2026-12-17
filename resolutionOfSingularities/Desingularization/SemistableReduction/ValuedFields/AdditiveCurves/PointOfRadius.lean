import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.RationalTensorRepresentation
open Polynomial
open scoped TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DiskConnectedness

variable {C N N' : Type u} [NormedField C] [NormedField N] [NormedField N'] [NormedAlgebra C N]
  [NormedAlgebra C N'] (a : N) (hN : ∀ n : N, ∃ P Q : C[X], n = aeval a P / aeval a Q)

noncomputable def residueQuotient (z : N ⊗[C] N') : C[X] := Classical.choose (exists_tensor_repr a hN z)

noncomputable def residueFieldMap (z : N ⊗[C] N') : N'[X] :=
  Classical.choose (Classical.choose_spec (exists_tensor_repr a hN z)).2

theorem rationalRadius_ne (z : N ⊗[C] N') : aeval a (residueQuotient a hN z) ≠ 0 :=
  (Classical.choose_spec (exists_tensor_repr a hN z)).1

theorem radius_spec (z : N ⊗[C] N') :
    z * inclusion (C := C) (N' := N') a ((residueQuotient a hN z).map (algebraMap C N')) = inclusion a (residueFieldMap a hN z) :=
  Classical.choose_spec (Classical.choose_spec (exists_tensor_repr a hN z)).2

noncomputable def rationalPoint (x : N ⊗[C] N' → ℝ) (r : ℝ) (z : N ⊗[C] N') : ℝ :=
  group (inclusion (C := C) (N' := N') a) x r (residueFieldMap a hN z) / ‖aeval a (residueQuotient a hN z)‖

variable {a hN} {x : N ⊗[C] N' → ℝ} {r : ℝ}

theorem pointOfRadius_repr [IsAlgClosed C] (ha : Transcendental C a) (hx : x ∈ specPair C N N') (hr : 0 ≤ r)
    (hρ : ∀ c : C, r ≤ ‖a - algebraMap C N c‖) (z : N ⊗[C] N') (Q : C[X]) (hQ : aeval a Q ≠ 0)
    (f : N'[X]) (hf : z * inclusion (C := C) (N' := N') a (Q.map (algebraMap C N')) = inclusion a f) :
    rationalPoint a hN x r z = group (inclusion (C := C) (N' := N') a) x r f / ‖aeval a Q‖ := by
  obtain ⟨hv, -⟩ := isSeminorm_of_mem hx
  have e : residueFieldMap a hN z * Q.map (algebraMap C N') = f * (residueQuotient a hN z).map (algebraMap C N') := by
    apply embedding_injective a ha
    rw [map_mul, map_mul, ← radius_spec a hN z, ← hf]; ring
  have e2 := congrArg (group (inclusion (C := C) (N' := N') a) x r) e
  rw [diskNorm_mul hv hr, diskNorm_mul hv hr, diskNorm_map a hx hr hρ, diskNorm_map a hx hr hρ] at e2
  rw [rationalPoint, div_eq_div_iff (norm_ne_zero_iff.mpr (rationalRadius_ne a hN z)) (norm_ne_zero_iff.mpr hQ), e2]

theorem pointOfRadius_zero (hx : x ∈ specPair C N N') : rationalPoint a hN x 0 = x := by
  obtain ⟨hv, -⟩ := isSeminorm_of_mem hx
  funext z
  rw [rationalPoint, diskNorm_zero hv, ← radius_spec a hN z, hx.1, eval_embedding_map a hx, mul_div_assoc,
    div_self (norm_ne_zero_iff.mpr (rationalRadius_ne a hN z)), mul_one]

theorem continuous_pointOfRadius : Continuous fun r => rationalPoint a hN x r := by
  refine continuous_pi fun z => ?_
  exact (continuous_diskNorm _).div_const _

theorem pointOfRadius_radius {y : N ⊗[C] N' → ℝ} (hx : x ∈ specPair C N N') (hy : y ∈ specPair C N N') :
    rationalPoint a hN x (restrictionMap (C := C) a) = rationalPoint a hN y (restrictionMap (C := C) a) := by
  funext z
  rw [rationalPoint, rationalPoint, diskNorm_radius_eq a hx hy]

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DiskConnectedness

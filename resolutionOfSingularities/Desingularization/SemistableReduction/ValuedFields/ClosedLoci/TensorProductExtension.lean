import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuedFieldExtensions.ValuedExtension
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Fibrations
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TensorValuationMul
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TensorCokernel
open scoped NNReal TensorProduct Cardinal
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics

theorem tensorProduct_mul_compat : tensorMul.{u} := by
  intro P E N _ _ _ _ _ _ i j hP hi hj
  letI : Algebra P E := i.toAlgebra
  letI : Algebra P N := j.toAlgebra
  have hE : ∀ c : P, ‖algebraMap P E c‖ = ‖c‖ := hi
  have hN : ∀ c : P, ‖algebraMap P N c‖ = ‖c‖ := hj
  haveI := hP.ac
  obtain ⟨H, nH, uH, ψ, hψ, hcard⟩ := exists_intermediateField hE hN hP.sph hP.onto
  refine ⟨H, nH, uH, ψ.comp Algebra.TensorProduct.includeLeftRingHom,
    ψ.comp (Algebra.TensorProduct.includeRight (R := P) (A := E) (B := N)).toRingHom,
    fun x => ?_, fun n => ?_, fun c => ?_, hcard, fun r x hx c s => ?_⟩
  · show ‖ψ (x ⊗ₜ[P] 1)‖ = ‖x‖
    rw [hψ, valuation_tmul hE hN hP.sph hP.onto, norm_one, mul_one]
  · show ‖ψ (1 ⊗ₜ[P] n)‖ = ‖n‖
    rw [hψ, valuation_tmul hE hN hP.sph hP.onto, norm_one, one_mul]
  · show ψ (i c ⊗ₜ[P] 1) = ψ (1 ⊗ₜ[P] j c)
    congr 1
    rw [show i c = c • (1 : E) from Algebra.algebraMap_eq_smul_one c, TensorProduct.smul_tmul,
      show c • (1 : N) = j c from (Algebra.algebraMap_eq_smul_one c).symm]
  · have hx' : ∀ (c : Fin r → P) s, ‖c s‖ ≤ ‖∑ s', c s' • x s'‖ := fun c s => by
      rw [show (∑ s', c s' • x s') = ∑ s', i (c s') * x s' from
        Finset.sum_congr rfl fun _ _ => Algebra.smul_def _ _]
      exact hx c s
    have h := lowerBound_of_equiv hE hN hP.sph hP.onto x hx' c s
    rw [← hψ] at h
    convert h using 2
    rw [map_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    show ψ (1 ⊗ₜ[P] c s') * ψ (x s' ⊗ₜ[P] 1) = ψ (x s' ⊗ₜ[P] c s')
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

theorem exists_large_extension {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (hU : universalEmbedding.{u}) :
    largeExtension k :=
  Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ValuedExtension.exists_valued_extension (p := p) hU

end Desingularization.SemistableReduction.RegularModels.HullDynamics

import Desingularization.LogResolution.HahnFieldEmbeddings.FamilyOnHenselization
import Mathlib
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AbhyankarInequality.ValuedFieldProperties
import Desingularization.HahnEmbedding.GenericOverArithmetic
open Set IntermediateField
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.TransformedEmbedding
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid
universe u
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ] {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {N : ℕ}

theorem isNear_iff_isNear {P Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} : IsNear P Q ↔ Desingularization.AbsorbingWords.IsNear P Q := Iff.rfl

theorem mkPointClassOver_eq_of_isNear {P Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K))
    (h : Desingularization.AbsorbingWords.IsNear P Q) : Desingularization.AbsorbingWords.mkPointClassOver P hP = Desingularization.AbsorbingWords.mkPointClassOver Q hQ := Subtype.ext (Desingularization.AbsorbingWords.embeddingClass_eq_iff.2 h)

theorem isNear_of_mkPointClassOver_eq {P Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)} {hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)}
    (h : Desingularization.AbsorbingWords.mkPointClassOver P hP = Desingularization.AbsorbingWords.mkPointClassOver Q hQ) : Desingularization.AbsorbingWords.IsNear P Q := Desingularization.AbsorbingWords.embeddingClass_eq_iff.1 (congrArg Subtype.val h)

theorem isGaussTuple_of_isGaussPoint {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {b : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} (h : Desingularization.AbsorbingWords.IsGaussPoint P b)
    (hb : ∀ i, ‖b i‖ = 1) : IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P b 1 := by
  refine ⟨fun i => ?_, fun f d => ?_⟩
  · change ‖b i‖₊ = 1
    exact NNReal.eq (by rw [coe_nnnorm]; exact hb i)
  · simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one]
    change ‖P (f.coeff d)‖₊ ≤ ‖MvPolynomial.eval₂ (P : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) b f‖₊
    exact_mod_cast h.2 f d

theorem isGaussPoint_of_isGaussTuple {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {b : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} (h : IsGaussTuple (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P b 1) :
    Desingularization.AbsorbingWords.IsGaussPoint P b := by
  refine ⟨fun i => ?_, fun f d => ?_⟩
  · have := h.1 i
    change ‖b i‖₊ = 1 at this
    rw [← coe_nnnorm, this]; simp
  · have := h.2 f d
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at this
    change ‖P (f.coeff d)‖₊ ≤ ‖MvPolynomial.eval₂ (P : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) b f‖₊ at this
    exact_mod_cast this

theorem ne_zero_of_algebraicIndependent {L : Type*} [Field L] [Algebra L κ] {ι : Type*} {x : ι → κ}
    (h : AlgebraicIndependent L x) (i : ι) : x i ≠ 0 := by
  intro h0
  exact (h.transcendental i) (h0 ▸ isAlgebraic_zero)

end Desingularization.LogResolution.AdditiveWords.TransformedEmbedding

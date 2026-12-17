import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.IntegrallyClosedSupAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubePointLiesOverUniquePoint
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

variable {k K L : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field L] [Algebra k L]

def toFieldRange (i : K →ₐ[k] L) (S : Subalgebra vk.integer L) (hS : ∀ x ∈ S, x ∈ i.fieldRange) : S →+* i.fieldRange where
  toFun x := ⟨x, hS x x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem aeval_map_toFieldRange (i : K →ₐ[k] L) (S : Subalgebra vk.integer L) (hS : ∀ x ∈ S, x ∈ i.fieldRange) {ι : Type} (v : ι → L)
    (p : MvPolynomial ι S) : MvPolynomial.aeval v (p.map (toFieldRange i S hS)) = MvPolynomial.aeval v p := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def]
  rfl

theorem algebraicIndependent_of_subset_fieldRange (i : K →ₐ[k] L) (S : Subalgebra vk.integer L) (hS : ∀ x ∈ S, x ∈ i.fieldRange) {ι : Type} (v : ι → L)
    (hv : AlgebraicIndependent i.fieldRange v) : AlgebraicIndependent S v := by
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro p hp
  have h2 : p.map (toFieldRange i S hS) = 0 := (injective_iff_map_eq_zero _).1
    (algebraicIndependent_iff_injective_aeval.1 hv) _ (by rw [aeval_map_toFieldRange]; exact hp)
  ext d
  have := congrArg (fun q => ((MvPolynomial.coeff d q : i.fieldRange) : L)) h2
  simpa [MvPolynomial.coeff_map, toFieldRange] using this

theorem coeff_mul_eq_of_mul_aeval_eq (i : K →ₐ[k] L) (S : Subalgebra vk.integer L) (hS : ∀ x ∈ S, x ∈ i.fieldRange) {ι : Type} (v : ι → L)
    (hv : AlgebraicIndependent i.fieldRange v) (x : L) (hx : x ∈ i.fieldRange) (P Q : MvPolynomial ι S)
    (h : x * MvPolynomial.aeval v P = MvPolynomial.aeval v Q) (d : ι →₀ ℕ) :
    x * ((MvPolynomial.coeff d P : S) : L) = ((MvPolynomial.coeff d Q : S) : L) := by
  have h2 := (algebraicIndependent_iff_injective_aeval.1 hv)
    (a₁ := MvPolynomial.C ⟨x, hx⟩ * P.map (toFieldRange i S hS)) (a₂ := Q.map (toFieldRange i S hS))
    (by rw [map_mul, MvPolynomial.aeval_C, aeval_map_toFieldRange, aeval_map_toFieldRange]; exact h)
  have := congrArg (fun q => ((MvPolynomial.coeff d q : i.fieldRange) : L)) h2
  simpa [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, toFieldRange] using this

theorem aeval_mem_nonunitsIn (hB : SpecLocalizationProperties vk) {R' : Subalgebra vk.integer L} (hl : CommutativeAlgebra.IsLocalSubalgebra R') (S : Subalgebra vk.integer L) {ι : Type}
    (v : ι → L) (hv : ∀ a, v a ∈ R') (P : MvPolynomial ι S) (hP : ∀ d, ((MvPolynomial.coeff d P : S) : L) ∈ nonunitsIn R') :
    MvPolynomial.aeval v P ∈ nonunitsIn R' := by
  rw [← hB.nonU_add hl, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  unfold span
  rw [SetLike.mem_coe]
  refine Submodule.sum_mem _ fun d _ => ?_
  have hp : (∏ j ∈ d.support, v j ^ d j) ∈ R' := prod_mem fun j _ => pow_mem (hv j) _
  have := Submodule.smul_mem (Submodule.span R' (nonunitsIn R')) (⟨_, hp⟩ : R') (Submodule.subset_span (hP d))
  rw [Subalgebra.smul_def, smul_eq_mul, mul_comm] at this
  exact this

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubePointLiesOverUniquePoint

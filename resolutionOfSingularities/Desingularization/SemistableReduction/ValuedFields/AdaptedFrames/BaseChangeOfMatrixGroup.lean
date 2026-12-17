import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.NotWoundOfSubgroup
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ElementaryMatrixFiltration
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {M : ℕ}

noncomputable def baseChange {ι : Type*} {B : Type u} [CommRing B] [Algebra κ B]
    (Pr : Matrix (Fin M) (Fin M) κ →ₗ[κ] (ι → κ)) (x : Matrix (Fin M) (Fin M) B) : ι → B :=
  fun j => ∑ a, ∑ l, algebraMap κ B (Pr (Matrix.single a l 1) j) * x a l

lemma baseChange_add {ι : Type*} {B : Type u} [CommRing B] [Algebra κ B] (Pr : Matrix (Fin M) (Fin M) κ →ₗ[κ] (ι → κ))
    (x y : Matrix (Fin M) (Fin M) B) : baseChange Pr (x + y) = baseChange Pr x + baseChange Pr y := by
  funext j
  simp only [baseChange, Matrix.add_apply, mul_add, Finset.sum_add_distrib, Pi.add_apply]

lemma baseChange_smul {ι : Type*} {B : Type u} [CommRing B] [Algebra κ B] (Pr : Matrix (Fin M) (Fin M) κ →ₗ[κ] (ι → κ))
    (r : B) (x : Matrix (Fin M) (Fin M) B) : baseChange Pr (r • x) = r • baseChange Pr x := by
  funext j
  simp only [baseChange, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma baseChange_map {ι : Type*} {B : Type u} [CommRing B] [Algebra κ B] (Pr : Matrix (Fin M) (Fin M) κ →ₗ[κ] (ι → κ))
    (y : Matrix (Fin M) (Fin M) κ) : baseChange Pr (y.map (algebraMap κ B)) = fun j => algebraMap κ B (Pr y j) := by
  classical
  funext j
  conv_rhs => rw [Matrix.matrix_eq_sum_single y]
  simp only [baseChange, Matrix.map_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
  have hs : Matrix.single a l (y a l) = y a l • Matrix.single a l (1 : κ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul, Pi.smul_apply, smul_eq_mul, map_mul, mul_comm]

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ElementaryMatrixFiltration

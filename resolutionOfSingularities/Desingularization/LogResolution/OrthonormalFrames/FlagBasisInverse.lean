import Desingularization.LogResolution.OrthonormalFrames.SubstitutionCoeffNorm
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.InverseSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}

lemma exists_mul_eq_one_of_isOrthonormalFlagBasis (T : UltrametricSetting p η n n' j) {M : ℕ} (h : Fin M → K) (A : Matrix (Fin M) (Fin M) P)
    (hW : IsOrthonormalFlagBasis T h A) : ∃ B : Matrix (Fin M) (Fin M) P, (∀ a l, B a l ∈ T.K') ∧ B * A = 1 := by
  let A₀ : Matrix (Fin M) (Fin M) T.K' := Matrix.of fun a l => ⟨A a l, hW.mem a l⟩
  have hA : A₀.map T.K'.subtype = A := by ext a l; rfl
  have hdet : A₀.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular A₀ ?_]
    · refine Finset.prod_ne_zero_iff.2 fun a _ => ?_
      intro h0
      apply (hW.diag a).2
      have := congrArg Subtype.val h0
      simpa [A₀] using this
    · intro a l hal
      exact Subtype.ext (hW.tri a l (OrderDual.toDual_lt_toDual.1 hal))
  refine ⟨A₀⁻¹.map T.K'.subtype, fun a l => (A₀⁻¹ a l).2, ?_⟩
  rw [← hA, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet),
    Matrix.map_one _ (map_zero _) (map_one _)]

lemma inv_map_eq_map_of_mul_eq_one {Q : Type u} [Field Q] {M : ℕ} {A B : Matrix (Fin M) (Fin M) P} (hBA : B * A = 1)
    (f : P →+* Q) : (A.map f)⁻¹ = B.map f :=
  Matrix.inv_eq_left_inv (by rw [← Matrix.map_mul, hBA, Matrix.map_one _ f.map_zero f.map_one])

end
end Desingularization.LogResolution.DeckTransformations.InverseSeries

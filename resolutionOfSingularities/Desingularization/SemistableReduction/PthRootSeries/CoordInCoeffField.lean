import Desingularization.SemistableReduction.PthRootSeries.InitialCoordsPBasis
import Desingularization.SemistableReduction.PthRootSeries.BasisMonomialExpansion
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseExpansion
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}

lemma coord_mem_baseField (Y : LevelData p η t (j + 1) hj .flat) (m : Fin (j + 1)) : t (Fin.castLE hj m) ∈ Y.T.B₀ := by
  rw [Y.B₀_eq]
  exact IntermediateField.subset_adjoin _ _ ⟨Fin.castLE hj m, show ((Fin.castLE hj m : Fin n) : ℕ) < j + 1
    from m.2, rfl⟩

noncomputable def coordInCoeffField (Y : LevelData p η t (j + 1) hj .flat) (m : Fin (j + 1)) : Y.T.K' :=
  ⟨η (t (Fin.castLE hj m)), Y.T.B₀_le _ (coord_mem_baseField Y m)⟩

lemma coe_coordInCoeffField (Y : LevelData p η t (j + 1) hj .flat) (m : Fin (j + 1)) :
    ((coordInCoeffField Y m : Y.T.K') : P) = η (t (Fin.castLE hj m)) := rfl

theorem exists_eq_sum_basisMonomial_coordInCoeffField [Fact p.Prime] [CharP P p] (Y : LevelData p η t (j + 1) hj .flat)
    (hβ : ∀ m, Y.tay' (coordInCoeffField Y m) = Y.β' m) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian Y.β')) :
    ∀ x : Y.T.K', ∃ c : (Fin (j + 1) → Fin p) → Y.T.K', x = ∑ I, basisMonomial (coordInCoeffField Y) I * c I ^ p := by
  have : CharP Y.T.K' p := Subfield.charP Y.T.K' p
  have hdet : IsUnit (Matrix.of fun a l => MvPowerSeries.pderiv (R := P) l (Y.tay' (coordInCoeffField Y a))).det := by
    have e : (Matrix.of fun a l => MvPowerSeries.pderiv (R := P) l (Y.tay' (coordInCoeffField Y a))).det = Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian Y.β' := by
      simp only [hβ, Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv]
    rw [e, MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    exact hJ.1
  exact exists_eq_sum_basisMonomial_mul_pow_of_independent p Y.T.u (coordInCoeffField Y) Y.T.opb.1 fun a ha =>
    eq_zero_of_sum_basisMonomial_mul_pow_eq_zero p Y.tay' Y.T.K'.subtype Y.tay'_c (coordInCoeffField Y) hdet a ha

end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseExpansion

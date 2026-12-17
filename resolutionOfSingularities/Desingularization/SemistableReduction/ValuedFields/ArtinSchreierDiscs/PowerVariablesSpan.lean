import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.TransformedBasis
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.MonomialLinearIndependence
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseExpansion
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}

lemma X_mem_unitBall (Y : ChartDatum p η t (j + 1) hj .flat) (m : Fin (j + 1)) : t (Fin.castLE hj m) ∈ Y.T.B₀ := by
  rw [Y.B₀_eq]
  exact IntermediateField.subset_adjoin _ _ ⟨Fin.castLE hj m, show ((Fin.castLE hj m : Fin n) : ℕ) < j + 1
    from m.2, rfl⟩

noncomputable def parameter (Y : ChartDatum p η t (j + 1) hj .flat) (m : Fin (j + 1)) : Y.T.K' :=
  ⟨η (t (Fin.castLE hj m)), Y.T.B₀_le _ (X_mem_unitBall Y m)⟩

lemma coe_pow_variables (Y : ChartDatum p η t (j + 1) hj .flat) (m : Fin (j + 1)) :
    ((parameter Y m : Y.T.K') : P) = η (t (Fin.castLE hj m)) := rfl

theorem span_pow_variables [Fact p.Prime] [CharP P p] (Y : ChartDatum p η t (j + 1) hj .flat)
    (hβ : ∀ m, Y.tay' (parameter Y m) = Y.β' m) (hJ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian Y.β')) :
    ∀ x : Y.T.K', ∃ c : (Fin (j + 1) → Fin p) → Y.T.K', x = ∑ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.monomial (parameter Y) I * c I ^ p := by
  have : CharP Y.T.K' p := Subfield.charP Y.T.K' p
  have hdet : IsUnit (Matrix.of fun a l => MvPowerSeries.pderiv (R := P) l (Y.tay' (parameter Y a))).det := by
    have e : (Matrix.of fun a l => MvPowerSeries.pderiv (R := P) l (Y.tay' (parameter Y a))).det = jacobian Y.β' := by
      simp only [hβ, jacobian, ← SeriesComposition.pderiv_eq]
    rw [e, MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    exact hJ.1
  exact span_monomials p Y.T.u (parameter Y) Y.T.opb.1 fun a ha =>
    linearIndependent_monomials p Y.tay' Y.T.K'.subtype Y.tay'_c (parameter Y) hdet a ha

end
end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseExpansion

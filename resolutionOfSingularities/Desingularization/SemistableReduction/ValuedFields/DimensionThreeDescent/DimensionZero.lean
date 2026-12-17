import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.RenameCoefficients
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.FirstExtensionCompletion

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.BasePolynomialFrobenius

theorem exists_of_dim_zero {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : ExtensionKind}
    (Y : ChartDatum p η t j hj κ) (F : OrthogonalFrame Y.T.toReductionSetting) (Δ : ReductionData F) (z : Fin j → Y.T.K')
    (hz : ∀ m, (z m : P) = η (t (Fin.castLE hj m)) / Y.i₀ (Y.ι₀ (t (Fin.castLE hj m))) - 1)
    (hsep : IsSeparatingBasis k t) : Nonempty (InitialEndomorphismData Y.T.toReductionSetting F Δ z) := by
  obtain ⟨θ₀, hθs, hθ⟩ := exists_theta Y z hz Δ.b fun s => Δ.b_sep s
  obtain ⟨Yp, hY1, hY2⟩ := exists_y Y F Δ
  exact ⟨⟨θ₀, hθs, bound_le_of Y z hz F Δ θ₀ hθ, n - j, translation (η := η) (t := t) (hj := hj),
    fun l => Y.T.L_le _, fun h => isAlgebraic_extension Y z hz hsep h, Yp, hY1, hY2⟩⟩

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.BasePolynomialFrobenius

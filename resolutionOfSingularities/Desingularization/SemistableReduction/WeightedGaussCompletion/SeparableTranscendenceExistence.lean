import Desingularization.SemistableReduction.WeightedGaussCompletion.IntegralPolynomialRelations
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.AdditivePolynomials.ConstantFieldClosure

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.PerfectSubfieldTaylorSubstitution

theorem separableTranscendenceData_nonempty {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : DiscQuotientKind}
    (Y : LevelData p η t j hj κ) (F : OrthonormalFlagFrame Y.T.toTangentSetting) (Δ : FramedDatum F) (z : Fin j → Y.T.K')
    (hz : ∀ m, (z m : P) = η (t (Fin.castLE hj m)) / Y.i₀ (Y.ι₀ (t (Fin.castLE hj m))) - 1)
    (hsep : IsSeparatingTranscendenceBasis k t) : Nonempty (SeparableTranscendenceData Y.T.toTangentSetting F Δ z) := by
  obtain ⟨θ₀, hθs, hθ⟩ := exists_primitive_element Y z hz Δ.b fun s => Δ.b_sep s
  obtain ⟨Yp, hY1, hY2⟩ := exists_integral_mvPolynomials_norm_coeff_le Y F Δ
  exact ⟨⟨θ₀, hθs, coeffField_le_sup_closure_of_forall Y z hz F Δ θ₀ hθ, n - j, liftTail (η := η) (t := t) (hj := hj),
    fun l => Y.T.L_le _, fun h => isAlgebraic_map_over_sup_liftTail Y z hz hsep h, Yp, hY1, hY2⟩⟩

end Desingularization.SemistableReduction.AdditivePolynomials.PerfectSubfieldTaylorSubstitution

import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.IsometricAlgEquivOfEvaluation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsometricAutomorphisms
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem familyRepresentedByIsometricAutomorphism_of_existsIsometricEvaluation (hEv : ExistsIsometricEvaluation vk) : FamilyRepresentedByIsometricAutomorphism vk := by
  intro K _ _ Ω _ _ _ _ N η P L a R₀ S p e hEmb hBig hP hL hfin hg _ hc hm hF
  have hR : η.R = ⊤ := hP.1
  obtain ⟨ιN, hιN⟩ := hEv η P L a hEmb hBig hP hL hfin hg
  let τE : K →ₐ[k] boundedAlgebraicSeriesAlgebra η (Fin N) :=
    (renameAlgHom e η).comp (p.τ.codRestrict (boundedAlgebraicSeriesAlgebra η (Fin p.N)) (expansion_mem_boundedAlgebraicSeriesAlgebra hR hF))
  let τR : K →+* MvPowerSeries (Fin N) K := ((boundedAlgebraicSeriesAlgebra η (Fin N)).val.comp τE).toRingHom
  have hτR : ∀ f, τR f = rename e (p.τ f) := fun f => rfl
  have hτ0 : ∀ f, constantCoeff (τR f) = f := fun f => by rw [hτR, constantCoeff_rename, p.id0]
  have hτb : ∀ f d, η.v (coeff d (τR f)) ≤ η.v f := by
    intro f d
    rw [hτR]
    rcases coeff_rename_eq_zero_or_exists e (p.τ f) d with h | ⟨d', h⟩
    · rw [h, toFun_zero]; exact η.nonneg _
    · rw [h]
      have := (hF.isInvariantUnderUnitPolydisc f (by rw [hR]; trivial)).2 d'
      rwa [radiusPow_one, mul_one] at this
  let κ : K →ₐ[k] Ω := ιN.comp τE
  let jR : MvPolynomial (Fin N) K →+* boundedAlgebraicSeriesAlgebra η (Fin N) :=
    MvPolynomial.eval₂Hom (τE : K →+* boundedAlgebraicSeriesAlgebra η (Fin N)) fun i => ⟨X i, X_mem_boundedAlgebraicSeriesAlgebra hR hP i⟩
  have hj1 : ∀ Q, evalAlgHom κ a Q = ιN (jR Q) := by
    intro Q
    have : (evalAlgHom κ a : MvPolynomial (Fin N) K →+* Ω) = (ιN : boundedAlgebraicSeriesAlgebra η (Fin N) →+* Ω).comp jR := by
      refine MvPolynomial.ringHom_ext (fun f => ?_) (fun i => ?_)
      · simp [jR, evalAlgHom_apply, κ]
      · simp only [RingHom.coe_comp, Function.comp_apply, jR, MvPolynomial.coe_eval₂Hom,
          MvPolynomial.eval₂_X]
        show evalAlgHom κ a (MvPolynomial.X i) = ιN ⟨X i, X_mem_boundedAlgebraicSeriesAlgebra hR hP i⟩
        rw [hιN.2.1, evalAlgHom_apply, MvPolynomial.eval₂_X]
    exact congrArg (fun φ : MvPolynomial (Fin N) K →+* Ω => φ Q) this
  have hj2 : ∀ Q, ((jR Q : boundedAlgebraicSeriesAlgebra η (Fin N)) : MvPowerSeries (Fin N) K) = MvPolynomial.eval₂ τR X Q := by
    intro Q
    have : ((boundedAlgebraicSeriesAlgebra η (Fin N)).val : boundedAlgebraicSeriesAlgebra η (Fin N) →+* MvPowerSeries (Fin N) K).comp jR =
        MvPolynomial.eval₂Hom τR X := by
      refine MvPolynomial.ringHom_ext (fun f => ?_) (fun i => ?_)
      · simp [jR, τR]
      · simp [jR]
    exact congrArg (fun φ : MvPolynomial (Fin N) K →+* MvPowerSeries (Fin N) K => φ Q) this
  have ha1 : ∀ i, ‖a i‖ ≤ 1 := fun i => (norm_eq_one_of_isGaussTuple hg i).le
  have hκ : ∀ Q, ‖evalAlgHom κ a Q‖ = ‖evalAlgHom P a Q‖ := by
    intro Q
    have hlow := toFun_coeff_le_norm_eval₂ hP hL hg Q
    have hTb := toFun_coeff_eval₂_le_of_le hP τR hτb Q (norm_nonneg (evalAlgHom P a Q)) hlow
    rw [hj1, hιN.2.2, hj2]
    refine le_antisymm (gaussNorm_le hTb) (norm_eval₂_le_of_toFun_coeff_le hP ha1 Q (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsometricAutomorphisms.gaussNorm_nonneg _) fun d => ?_)
    obtain ⟨x, hx⟩ := exists_le_toFun_coeff_eval₂ hP τR hτ0 hτb Q d
    exact hx.trans (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsometricAutomorphisms.le_gaussNorm ⟨_, norm_nonneg _, hTb⟩ x)
  have hinj : Function.Injective (evalAlgHom P a) := by
    refine (injective_iff_map_eq_zero _).2 fun Q hQ => MvPolynomial.ext _ _ fun d => ?_
    have := toFun_coeff_le_norm_eval₂ hP hL hg Q d
    rw [← evalAlgHom_apply, hQ, norm_zero] at this
    rw [MvPolynomial.coeff_zero_apply]
    exact (toFun_eq_zero_iff hP).1 (le_antisymm this (η.nonneg _))
  obtain ⟨g, hgiso, hgev⟩ := exists_isometric_algEquiv_map_evalAlgHom (vk := vk) hfin hBig κ hinj hκ
  refine ⟨g, hgiso, fun i => ?_, fun f => expansion_mem_boundedAlgebraicSeriesAlgebra hR hF f, fun ι hι f h => ?_⟩
  · have := hgev (MvPolynomial.X i)
    simpa [evalAlgHom_apply] using this
  · have h1 := hgev (MvPolynomial.C f)
    simp only [evalAlgHom_apply, MvPolynomial.eval₂_C] at h1
    rw [AlgHom.coe_toRingHom, AlgHom.coe_toRingHom] at h1
    rw [h1]
    let ι'' : boundedAlgebraicSeriesAlgebra η (Fin p.N) →ₐ[k] Ω := ιN.comp (renameAlgHom e η)
    have hι'' : IsIsometricEvaluation η P (fun i => a (e i)) ι'' := by
      refine ⟨fun f' hf' => ?_, fun i hi => ?_, fun F => ?_⟩
      · have : renameAlgHom e η ⟨C f', hf'⟩ = ⟨C f', C_mem_boundedAlgebraicSeriesAlgebra hR hP f'⟩ := Subtype.ext (rename_C _ _)
        simp only [ι'', AlgHom.comp_apply, this]; exact hιN.1 _ _
      · have : renameAlgHom e η ⟨X i, hi⟩ = ⟨X (e i), X_mem_boundedAlgebraicSeriesAlgebra hR hP (e i)⟩ := Subtype.ext (rename_X _ _)
        simp only [ι'', AlgHom.comp_apply, this]; exact hιN.2.1 _ _
      · simp only [ι'', AlgHom.comp_apply]
        rw [hιN.2.2, coe_renameAlgHom_apply, gaussNorm_rename e (isBoundedCoeff_of_mem hP F.2)]
    exact isIsometricEvaluation_apply_expansion_eq hR hP hc hm hF hι'' hι f

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls

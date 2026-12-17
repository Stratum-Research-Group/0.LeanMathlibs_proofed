import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.OrthonormalFrames.ResidueClassesConstant
import Desingularization.LogResolution.OrthonormalFrames.CoeffFieldClosed
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.ReductionRelations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NilpotentDerivations.Reduction Desingularization.LogResolution.DeckTransformations.TateFractionField Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap Desingularization.LogResolution.DeckTransformations Desingularization.FiniteGeneration Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
  Desingularization.LogResolution.DeckTransformations.CompletedCompositum

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : SettingWithHull p η n n' j m}

set_option maxHeartbeats 1000000 in
theorem not_algebraicIndependent_succ_of_existsReductionRelation [Fact p.Prime] [CharP P p] (hExistsReductionRelation : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ExistsReductionRelation.{u} p) (hR : RestrictTaylorProperties T) :
    ∀ w' : Fin (m + 1) → reductionSubalgebra hR, ¬ AlgebraicIndependent (residueSubfield T.K') w' := by
  classical
  intro w' hind
  choose z hzS hz1 hzr using fun i => exists_lift_of_mem_reductionSubalgebra hR ((w' i : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P))) (w' i).2
  haveI : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete T.big.sph
  haveI : CompleteSpace T.KK := by exact T.closed.completeSpace_coe
  haveI : CharP T.KK p := (RingHom.charP_iff_charP T.KK.subtype p).2 inferInstance
  haveI : CharP K p := (RingHom.charP_iff_charP (η : K →+* P) p).2 inferInstance
  have hK'c : IsClosed ((T.K'.comap T.KK.subtype : Subfield T.KK) : Set T.KK) := by
    haveI : CompleteSpace T.K' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete T.sph
    exact (completeSpace_coe_iff_isComplete.1 inferInstance).isClosed.preimage continuous_subtype_val
  obtain ⟨y, hy⟩ := T.ysep
  have hle : generatedSubring T.toUltrametricSetting ≤ (T.K' ⊔ η.fieldRange.toSubfield).toSubring := by
    rw [generatedSubring, Subring.closure_le]
    refine Set.union_subset (fun x hx => (le_sup_left : T.K' ≤ T.K' ⊔ η.fieldRange.toSubfield) hx) ?_
    rintro _ ⟨h, rfl⟩
    exact (le_sup_right : η.fieldRange.toSubfield ≤ T.K' ⊔ η.fieldRange.toSubfield) ⟨h, rfl⟩
  have hzL : ∀ i, ((z i : T.KK) : P) ∈ T.K' ⊔ η.fieldRange.toSubfield := fun i => hle (hzS i)
  have hReductionRelation : ∃ Gp : MvPolynomial (Fin (m + 1)) T.KK,
      (∀ I, Gp.coeff I ∈ T.K'.comap T.KK.subtype ∧ ‖Gp.coeff I‖ ≤ 1) ∧ (∃ I, ‖Gp.coeff I‖ = 1) ∧
        ‖MvPolynomial.eval z Gp‖ < 1 :=
    hExistsReductionRelation T.KK (T.K'.comap T.KK.subtype) hK'c K (Desingularization.LogResolution.DeckTransformations.CompletedCompositum.pBasisDatum T y hy) z (fun i => ⟨Desingularization.LogResolution.DeckTransformations.CompletedCompositum.mem_completedCompositum_pBasisDatum T y hy _ (hzL i), hz1 i⟩)
  obtain ⟨Gp, hGc, ⟨I₁, hI₁⟩, hGlt⟩ := hReductionRelation
  set W : MvPolynomial (Fin (m + 1)) P := MvPolynomial.map T.KK.subtype Gp with hWdef
  have hW : ∀ I, W.coeff I ∈ T.K' ∧ ‖W.coeff I‖ ≤ 1 := fun I => by
    rw [hWdef, MvPolynomial.coeff_map]; exact hGc I
  obtain ⟨W', W₀, hW', hW₀⟩ := exists_unitBall_lift_and_reduction T.K' W hW
  have hred := reduction_restrictTaylor_evalAmbient hR z hz1 (fun i => ((w' i : reductionSubalgebra hR) : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)))
    (fun i => (hzr i).symm) W hW W' W₀ hW' hW₀
  have hev : ((evalAmbient W (fun I => (hW I).1) z : T.KK) : P) = ((MvPolynomial.eval z Gp : T.KK) : P) := by
    rw [coe_evalAmbient, hWdef, MvPolynomial.eval_map, MvPolynomial.eval_eq', MvPolynomial.eval₂_eq']
    push_cast
    rfl
  have hsmall : ‖((evalAmbient W (fun I => (hW I).1) z : T.KK) : P)‖ < 1 := by
    rw [hev]; exact hGlt
  have h0 : Desingularization.NilpotentDerivations.Reduction.reduction (T.restrictTaylor (evalAmbient W (fun I => (hW I).1) z)) = 0 := by
    rw [Desingularization.NilpotentDerivations.Reduction.reduction_eq_zero_iff (hasIntegralCoeffs_restrictTaylor hR hsmall.le)]
    intro I
    exact lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hR.iso _).1 I) (by rw [supNorm_restrictTaylor hR]; exact hsmall)
  rw [h0] at hred
  have h1 : MvPolynomial.aeval (fun i => ((w' i : reductionSubalgebra hR) : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P))) W₀ = 0 := by
    have := hred.symm
    exact MvPolynomial.coe_eq_zero_iff.1 this
  have h2 : MvPolynomial.aeval w' W₀ = 0 := by
    apply Subtype.ext
    have := MvPolynomial.comp_aeval_apply (f := w') (reductionSubalgebra hR).val W₀
    rw [Subalgebra.coe_val] at this
    rw [this, ZeroMemClass.coe_zero]
    exact h1
  have h5 : W₀ = 0 := (algebraicIndependent_iff.1 hind) W₀ h2
  have h6 := congrArg (MvPolynomial.coeff I₁) hW₀
  rw [h5, map_zero, MvPolynomial.coeff_zero_apply, MvPolynomial.coeff_map] at h6
  have h7 : ‖((W'.coeff I₁ : Desingularization.NilpotentDerivations.Reduction.unitBall P) : P)‖ = 1 := by
    have := congrArg (MvPolynomial.coeff I₁) hW'
    rw [MvPolynomial.coeff_map] at this
    rw [show ((W'.coeff I₁ : Desingularization.NilpotentDerivations.Reduction.unitBall P) : P) = W.coeff I₁ from this, hWdef, MvPolynomial.coeff_map]
    exact hI₁
  exact (Desingularization.NilpotentDerivations.Reduction.residue_ne_zero_iff _).2 h7 h6

end
end Desingularization.LogResolution.DeckTransformations.ReductionRelations

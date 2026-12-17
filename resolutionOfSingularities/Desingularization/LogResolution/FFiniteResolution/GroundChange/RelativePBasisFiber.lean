import Desingularization.LogResolution.FFiniteResolution.GroundChange.AnchorFlowBounds
import Desingularization.LogResolution.FFiniteResolution.GroundChange.LeafAnchor
import Desingularization.LogResolution.ContractionFlows.FiberSystemOfTangentModel
import Desingularization.LogResolution.IsometricExtensions.VirtualCoordinatesFiberSystem
import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame
import Desingularization.LogResolution.OrthonormalFrames.SeriesRename
import Desingularization.LogResolution.OrthonormalFrames.RestrictToFiber
import Desingularization.LogResolution.OrthonormalFrames.RadicialSubstitution
import Desingularization.LogResolution.AdditivePolynomials.MonomialSubstitutionOrder
import Desingularization.BoundedPowerSeries.IntegralSubstInverse
import Desingularization.LogResolution.IsometricExtensions.PartialDerivativeCoeffBounds
import Desingularization.CompleteValuedFields.SubstAlgHom
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.FiniteGeneration Desingularization.LogResolution.ThickLocalUniformization

namespace FiberSystemSubstitution

lemma map_coe_algHom_id {k P : Type u} [Field k] [NormedField P] [Algebra k P] {σ : Type} (f : MvPowerSeries σ P) :
    map ((AlgHom.id k P : P →ₐ[k] P) : P →+* P) f = f := by
  ext I; simp

lemma exists_subst_eq_of_isFiberSystem {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {m : ℕ} {B : IntermediateField k L} {y y' : Fin m → L} {η : L →ₐ[k] P}
    {Ψ Ψ' : L →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hΨ : Desingularization.LogResolution.FiberSystems.IsFiberSystem B y η Ψ) (hΨ' : Desingularization.LogResolution.FiberSystems.IsFiberSystem B y' η Ψ') :
    ∃ τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, (∀ l, CoeffNormLeOne (τ l) ∧ constantCoeff (τ l) = 0) ∧
      (∀ h, Ψ h = subst τ (Ψ' h)) ∧ ∀ F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F → Desingularization.NonarchimedeanAnalysis.supNorm (subst τ F) = Desingularization.NonarchimedeanAnalysis.supNorm F := by
  obtain ⟨τ, hτ, hΨτ⟩ := hΨ'.univ P (AlgHom.id k P) (fun x => rfl) (Fin m) Ψ (by simpa using hΨ.ctr)
  obtain ⟨τ', hτ', hΨτ'⟩ := hΨ.univ P (AlgHom.id k P) (fun x => rfl) (Fin m) Ψ' (by simpa using hΨ'.ctr)
  simp only [map_coe_algHom_id] at hΨτ hΨτ'
  have h0 : ∀ l, constantCoeff (τ l) = 0 := fun l => (hτ l).2
  have h0' : ∀ l, constantCoeff (τ' l) = 0 := fun l => (hτ' l).2
  have hρ0 : ∀ l, constantCoeff (subst τ' (τ l)) = 0 := fun l =>
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero h0') h0' (h0 l)
  have hfix : ∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => subst τ' (τ l)) (Ψ' (y' a)) = Ψ' (y' a) := by
    intro a
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hρ0, ← Desingularization.PolydiscAutomorphisms.SubstitutionInverse.subst_subst h0 h0', ← hΨτ, ← hΨτ']
  have hX := Desingularization.LogResolution.AnalyticFrames.CombinationCoefficientMap.eq_X_of_comp_fixes_of_det_ne_zero hρ0 hfix hΨ'.et
  exact ⟨τ, hτ, hΨτ, fun F hF => Desingularization.LogResolution.DeckTransformations.FiberBlockNorm.supNorm_subst_eq_of_inverse (fun l => ⟨(hτ l).1, (hτ l).2⟩)
    (fun l => ⟨(hτ' l).1, (hτ' l).2⟩) hX hF⟩

end FiberSystemSubstitution

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FiberSystemSubstitution in
theorem fiberSystemEqSubstRestrictToFiber_of_relativePBasis [CharP k p] (hSep : Desingularization.LogResolution.ArtinSchreierFlows.IntermediateFieldHasRelativePBasis k p) (hRadicialFibration : Desingularization.LogResolution.ArtinSchreierFlows.RadicialExtensionFibration k p) : FiberSystemEqSubstRestrictToFiber k p := by
  intro K P _ _ _ _ _ v G η h1 h2 h3 h4 n t s e' j hj S y Ψ hF hsj hB hRS hFib
  obtain ⟨B, yM, Ψ₀, ΨR, c', hcoef, -, -, -, hR, hc', hΨc'⟩ :=
    Desingularization.LogResolution.ArtinSchreierFlows.FiberSystem.exists_isFiberSystem_of_tangentModelData hSep Desingularization.LogResolution.FiberSystems.virtualCoordinatesIsFiberSystem hRadicialFibration η (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.hasFinitePBasis hF) hB h4 t
      (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hF) S
  obtain ⟨τ, hτ, hΨτ, hτiso⟩ := exists_subst_eq_of_isFiberSystem hFib hR
  set e := Desingularization.LogResolution.ArtinSchreierFlows.FiberSystem.verticalIndexEquiv n j with he
  have hren : ∀ h, Ψ₀ h = Desingularization.LogResolution.DeckTransformations.RenameVariables.rename e.symm (restrictToFiber (j := j) (S.Φ h)) := by
    intro h; ext I
    rw [hcoef]
    conv_rhs => rw [show I = Finsupp.mapDomain e.symm (Finsupp.mapDomain e I) by
      rw [← Finsupp.mapDomain_comp]; simp]
    rw [Desingularization.LogResolution.DeckTransformations.RenameVariables.coeff_rename_mapDomain e.symm.injective]
  have hc'0 : ∀ m, constantCoeff (c' m) = 0 := fun m => (hc'.1.1 m).2
  have hτ0 : ∀ l, constantCoeff (τ l) = 0 := fun l => (hτ l).2
  have hsc' : HasSubst c' := hasSubst_of_constantCoeff_zero hc'0
  have hsτ : HasSubst τ := hasSubst_of_constantCoeff_zero hτ0
  have k1 : ∀ f : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) P,
      subst c' (Desingularization.LogResolution.DeckTransformations.RenameVariables.rename e.symm f) = subst (fun l => c' (e.symm l)) f := by
    intro f
    unfold Desingularization.LogResolution.DeckTransformations.RenameVariables.rename
    rw [subst_comp_subst_apply (Desingularization.LogResolution.DeckTransformations.RenameVariables.hasSubst_X_comp _) hsc']
    congr 1; funext l; exact subst_X hsc' _
  have k2 : ∀ f : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) P,
      subst τ (subst (fun l => c' (e.symm l)) f) = subst (fun l => subst τ (c' (e.symm l))) f :=
    fun f => subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun l => hc'0 _) hsτ f
  refine ⟨fun l => subst τ (c' (e.symm l)), fun l => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact fun I => Desingularization.LogResolution.FiberSystems.TranslationComposition.norm_coeff_subst_le hτ0 (fun l => (hτ l).1) zero_le_one
      (hc'.1.1 _).1 I
  · exact constantCoeff_subst_eq_zero hsτ hτ0 (hc'0 _)
  · intro f hf
    have hb1 := Desingularization.LogResolution.DeckTransformations.RenameVariables.hasBoundedCoeffs_rename e.symm.injective hf
    rw [← k2, ← k1, hτiso _ (Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage.hasBoundedCoeffs_subst hc'.1 hb1), Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage.supNorm_subst hc'.1 hb1,
      Desingularization.LogResolution.DeckTransformations.RenameVariables.supNorm_rename e.symm.injective hf]
  · intro h
    rw [hΨτ, show (h : K) = S.M.val h from rfl, hΨc', hren, k1, k2]

theorem fiberCloseToConstant_of_intermediateFieldHasRelativePBasis [CharP k p] (hSep : Desingularization.LogResolution.ArtinSchreierFlows.IntermediateFieldHasRelativePBasis k p) (hRadicialFibration : Desingularization.LogResolution.ArtinSchreierFlows.RadicialExtensionFibration k p) : FiberCloseToConstantOfRelativePBasis k p :=
  fiberCloseToConstantOfRelativePBasis_of_fiberSystemEqSubstRestrictToFiber k p (fiberSystemEqSubstRestrictToFiber_of_relativePBasis k p hSep hRadicialFibration)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

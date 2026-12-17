import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.AmplenessConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.DenseIsomorphismLocus
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupIsoOverDenseOpen
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BlowupIsoOverDenseOpenSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisor
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalNonZeroDivisorSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.CartierPullback
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.isEffectiveCartier_comap_normalizedBlowup {S W : Scheme.{u}} {π : W ⟶ S} {K M : S.IdealSheafData} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π K)
    (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor M) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (M.comap π) := by
  obtain ⟨B, b, ν', hb, rfl, -, hN, U, hUd, hUi, hUd'⟩ := h
  have hbi : IsIso (b ∣_ K.support.compl) := _root_.Desingularization.Blowup.blowupIsIsoOffCenter _ _ b K hb
  have hbd : Dense (b.base ⁻¹' (K.support : Set S)ᶜ) := by
    have hc := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.dense_compl_support_of_isLocallyPrincipalNonZeroDivisor hb.1
    simpa [Scheme.IdealSheafData.support_comap] using hc
  let O : B.Opens := U ⊓ b ⁻¹ᵁ K.support.compl
  have hOd : Dense (O : Set B) := hUd.inter_of_isOpen_left hbd U.isOpen
  have hνi : IsIso (ν' ∣_ U) := hUi
  have hWd := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.dense_preimage_of_isIso_restrict ν' U hUd' hOd
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.isLocallyPrincipalNonZeroDivisor_comap_of_dense (ν' ≫ b) hM (fun t => (hN t).1) (hWd.mono ?_)
  intro w hw
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.stalkMap_injective_of_isIso_restrict ν' U w hw.1
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupComposition.CompositeNormalizedBlowup.stalkMap_injective_of_isIso_restrict b K.support.compl (ν'.base w) hw.2
  show Function.Injective ((ν' ≫ b).stalkMap w).hom
  rw [Scheme.Hom.stalkMap_comp]
  exact h1.comp h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.cartier_pullback_normalizedBlowup : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.NormalizedBlowupPullsBackCartier.{u} := fun _ _ _ _ _ _ _ h hM => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.isEffectiveCartier_comap_normalizedBlowup h hM

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AmpleTowerIdeal.CartierPullback

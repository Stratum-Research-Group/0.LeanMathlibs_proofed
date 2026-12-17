import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ResidueTrdegAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.SeparatingResidueBasis
noncomputable section
open scoped NNReal
open Polynomial IntermediateField
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ResidueTranscendenceDegree
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.AlgebraicResidueExtensions

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {κ : Type u} [Field κ] [Algebra (groundValuationRing k w) κ]
  (ρ : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) →ₐ[groundValuationRing k w] κ) (hρ : ∀ f : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω), ρ f = 0 ↔ w f < 1)

include hρ in
theorem exists_residuesAlgebraicIndependent_card_eq_trdeg [IsAlgClosed k] {S : Set Ω} (hfin : S.Finite) (hS : ∀ a ∈ S, w a ≤ 1) :
    ∃ (s : ℕ) (W : Fin s → Ω), (∀ l, W l ∈ localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) S)) ∧ ResiduesAlgebraicIndependent k w W ∧
      ResidueSeparableOver w (localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) S)) W ∧
      (s : Cardinal.{u}) = Algebra.trdeg (baseResidueField ρ hρ) (subalgebraResidueField ρ hρ (localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) S))) := by
  classical
  have hR : localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) S) ≤ (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) := centerSubalgebra_adjoin_le_valuationSubalgebra hS
  have hLeq := subalgebraResidueField_centerSubalgebra_adjoin ρ hρ hS
  have hLfin : (ρ '' {f : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω) | (f : Ω) ∈ S}).Finite :=
    (hfin.preimage Subtype.val_injective.injOn).image _
  set L := subalgebraResidueField ρ hρ (localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) S)) with hL
  have : Algebra.EssFiniteType (baseResidueField ρ hρ) L :=
    IntermediateField.essFiniteType_iff.mpr ⟨hLfin.toFinset, by rw [Set.Finite.coe_toFinset]; exact hLeq.symm⟩
  have hmem : ∀ f : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω), (f : Ω) ∈ localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) S) → ρ f ∈ L :=
    fun f hf => residue_mem_subalgebraResidueField ρ hρ hR hf
  have := perfectField_baseResidueField ρ hρ
  obtain ⟨b, hb, hbsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField (baseResidueField ρ hρ) L
  let e : Fin b.card ≃ b := b.equivFin.symm
  have hlift : ∀ l : Fin b.card, ∃ f : (valuationSubalgebra : Subalgebra (groundValuationRing k w) Ω),
      (f : Ω) ∈ localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) S) ∧ ρ f = ((e l : L) : κ) := by
    intro l
    obtain ⟨f, hf, hfe⟩ := (mem_subalgebraResidueField_iff ρ hρ hR (centerSubalgebra_centerSubalgebra _)).1 (e l : L).2
    exact ⟨⟨f, hR hf⟩, hf, hfe⟩
  choose F hFc hFρ using hlift
  refine ⟨b.card, fun l => (F l : Ω), hFc, ?_, ?_, ?_⟩
  · rw [residuesAlgebraicIndependent_iff ρ hρ F]
    have h1 : AlgebraicIndependent (baseResidueField ρ hρ) (fun l => (e l : L)) := hb.1.comp _ e.injective
    have h2 := h1.map' (f := L.val) L.val.injective
    convert h2 using 1
    ext l; simp [hFρ]
  · rw [residueSeparableOver_iff ρ hρ hR F]
    intro f hf
    have ha := hmem ⟨f, hR hf⟩ hf
    have hsep : IsSeparable (adjoin (baseResidueField ρ hρ) (b : Set L)) (⟨_, ha⟩ : L) := Algebra.IsSeparable.isSeparable _ _
    have h3 := SeparableAdjunction.isSeparable_adjoin_image_val L (b : Set L) _ hsep
    have hset : Set.range (fun l => ρ (F l)) = L.val '' (b : Set L) := by
      ext z; constructor
      · rintro ⟨l, rfl⟩; exact ⟨e l, (e l).2, (hFρ l).symm⟩
      · rintro ⟨y, hy, rfl⟩; exact ⟨e.symm ⟨y, hy⟩, by simp [hFρ]⟩
    rw [hset]; exact h3
  · rw [← hb.cardinalMk_eq_trdeg]; simp

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ResidueTranscendenceDegree

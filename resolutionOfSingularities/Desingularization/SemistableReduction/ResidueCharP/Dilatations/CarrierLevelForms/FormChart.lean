import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.FormSpace
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.EventuallyFormModel
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.SubalgebraNormalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.RestrictedSpaceNormalization
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.LevelIdeals
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'}
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups

theorem mem_residueSpace_iff_of_chart_cover (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hρ : IsResidueMap ξ ρ) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) (hξX : ξ ∈ X)
    {𝒮 : Set (Subalgebra vk.integer K)} (hch : ∀ O ∈ 𝒮, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart O) (hcov : X = ⋃ O ∈ 𝒮, spec O) (R' : Subalgebra vk.integer K') :
    R' ∈ restrictedSpace X ρ ↔ ∃ O ∈ 𝒮, O ≤ ξ ∧ R' ∈ spec (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (residueImage ρ O)) := by
  have hsub : ∀ O ∈ 𝒮, spec O ⊆ X := fun O hO R hR => hcov ▸ Set.mem_iUnion₂.2 ⟨O, hO, hR⟩
  constructor
  · rintro ⟨R, hb, hs⟩
    have hRX := hb.1
    rw [hcov] at hRX
    obtain ⟨O, hO, hRO⟩ := Set.mem_iUnion₂.1 hRX
    have hOξ : O ≤ ξ := (LocalSubalgebras.le_of_mem_spec hRO).trans hb.2.1
    exact ⟨O, hO, hOξ, (Desingularization.SemistableReduction.LevelSubrings.ResidueImage.mem_spec_normalization_iff hB hV hρ hX hξX (hch O hO) (hsub O hO) hOξ R').2 ⟨⟨R, hb, hs⟩, R, hRO, hb⟩⟩
  · rintro ⟨O, hO, hOξ, h⟩
    exact ((Desingularization.SemistableReduction.LevelSubrings.ResidueImage.mem_spec_normalization_iff hB hV hρ hX hξX (hch O hO) (hsub O hO) hOξ R').1 h).1
end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem restrictSubalgebra_le_restrictSubalgebra {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldFormOver g B K) {R S : Subalgebra g.vE.integer K}
    (h : R ≤ S) : L.restrictSubalgebra R ≤ L.restrictSubalgebra S := fun _ hx => h hx

theorem restrictSubalgebra_le_restrictSubalgebra_iff {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldFormOver g B K) {O ξ : Subalgebra g.vE.integer K}
    (hO : IsChartDefinedOverForm L O) : L.restrictSubalgebra O ≤ L.restrictSubalgebra ξ ↔ O ≤ ξ := by
  refine ⟨fun h => ?_, restrictSubalgebra_le_restrictSubalgebra L⟩
  rw [hO]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨x, hx, rfl⟩
  exact h hx

theorem baseChange_adjoin {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldFormOver g B K) (t : Set L.FormField) :
    L.baseChangeSubalgebra (Algebra.adjoin L.valuation.integer t) = Algebra.adjoin g.vE.integer (L.incl '' t) := by
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨y, hy, rfl⟩
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | algebraMap r =>
      have h : L.incl (algebraMap L.valuation.integer L.FormField r) = algebraMap g.Eb K ((r : L.E) : g.Eb) := L.compat (r : L.E)
      rw [SetLike.mem_coe, h]
      exact Subalgebra.algebraMap_mem _ (⟨((r : L.E) : g.Eb), r.2⟩ : g.vE.integer)
    | add x y _ _ hx hy => rw [SetLike.mem_coe, map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [SetLike.mem_coe, map_mul]; exact mul_mem hx hy
  · exact Algebra.adjoin_mono (Set.image_mono Algebra.subset_adjoin)

theorem eventually_formChart_of_fg (hd : FieldFormsDirected.{u}) (h1 : AdjoinHasForm.{u}) {K : Type u} [Field K] [Algebra g.Eb K] (hn : Nonempty (FunctionFieldForm g K))
    {N : Subalgebra g.vE.integer K} (hN : N.FG) : EventuallyLarge fun L : FunctionFieldForm g K => IsChartDefinedOverForm L N := by
  classical
  obtain ⟨t, rfl⟩ := hN
  refine eventuallyLarge_mono (EventuallyLarge.forall_of_finite hn (hd kk g K).1 t.finite_toSet (P := fun x L => x ∈ L.incl.fieldRange)
    fun x _ => eventually_mem_fieldRange hd hn x) fun L hL => ?_
  choose! w hw using fun x hx => RingHom.mem_fieldRange.1 (hL x hx)
  have e : (t : Set K) = L.incl '' ((t.image w : Finset L.FormField) : Set L.FormField) := by
    ext x
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    constructor
    · intro hx; exact ⟨w x, ⟨x, hx, rfl⟩, hw x hx⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rw [hw y hy]; exact hy
  rw [e]
  exact (h1 kk g K L (t.image w)).1

end

end Desingularization.SemistableReduction.LevelIdeals

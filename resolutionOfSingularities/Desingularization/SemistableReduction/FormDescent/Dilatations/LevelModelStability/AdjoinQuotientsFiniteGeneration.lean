import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.NormalizedBlowupChart
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ChartIntegralClosure
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.ChartAlgebraFiniteGeneration
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueImage
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.UnitsAndRadicals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecOfAway
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.DilatationCharts.BlowupChartAlgebra
open Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Submodule
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem adjoinQuotients_fg (hB : SpecLocalizationProperties vk) {O : Subalgebra vk.integer K} (hN : IsNoetherianRing O) (hO : O.FG) {Js : Set K} (hJs : Js ⊆ O) (g : K) :
    (adjoinQuotients O Js g).FG := by
  classical
  haveI : IsNoetherian O O := hN
  have key : ∃ T0 : Set O, T0 ⊆ {x : O | (x : K) ∈ Js} ∧ T0.Finite ∧
      ∀ s : O, (s : K) ∈ Js → s ∈ Submodule.span O T0 := by
    obtain ⟨t, htf, ht⟩ :=
      Submodule.fg_def.mp (IsNoetherian.noetherian (Submodule.span O {x : O | (x : K) ∈ Js}))
    have hmem : ∀ x ∈ t, ∃ F : Finset O, (F : Set O) ⊆ {x : O | (x : K) ∈ Js} ∧
        x ∈ Submodule.span O (F : Set O) := by
      intro x hx
      have hx' : x ∈ Submodule.span O {x : O | (x : K) ∈ Js} := by
        rw [← ht]
        exact Submodule.subset_span hx
      exact Submodule.mem_span_finite_of_mem_span hx'
    choose! F hFS hxF using hmem
    refine ⟨⋃ x ∈ t, (F x : Set O), Set.iUnion₂_subset fun x hx => hFS x hx,
      htf.biUnion fun x _ => (F x).finite_toSet, ?_⟩
    intro s hs
    have h1 : s ∈ Submodule.span O t := by
      rw [ht]
      exact Submodule.subset_span hs
    refine (Submodule.span_le.mpr ?_) h1
    intro x hx
    exact Submodule.span_mono (Set.subset_biUnion_of_mem hx) (hxF x hx)
  obtain ⟨T0, hT0S, hT0f, hT0⟩ := key
  have hall : ∀ x ∈ Submodule.span O T0, ((x : O) : K) / g ∈
      Algebra.adjoin vk.integer ((O : Set K) ∪ (fun f => f / g) '' (Subtype.val '' T0)) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact Algebra.subset_adjoin (Or.inr ⟨(y : K), ⟨y, hy, rfl⟩, rfl⟩)
    | zero =>
      have h0 : ((0 : O) : K) / g = 0 := by simp
      rw [h0]
      exact Subalgebra.zero_mem _
    | add y z _ _ hy hz =>
      have h2 : ((y + z : O) : K) / g = (y : K) / g + (z : K) / g := by
        rw [← add_div]
        rfl
      rw [h2]
      exact Subalgebra.add_mem _ hy hz
    | smul a y _ hy =>
      have h3 : ((a • y : O) : K) / g = (a : K) * ((y : K) / g) := by
        rw [← mul_div_assoc]
        rfl
      rw [h3]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl a.2)) hy
  have he : adjoinQuotients O Js g =
      Algebra.adjoin vk.integer ((O : Set K) ∪ (fun f => f / g) '' (Subtype.val '' T0)) := by
    apply le_antisymm
    · refine Algebra.adjoin_le ?_
      rintro z (hz | ⟨h, hh, rfl⟩)
      · exact Algebra.subset_adjoin (Or.inl hz)
      · exact hall ⟨h, hJs hh⟩ (hT0 ⟨h, hJs hh⟩ hh)
    · refine Algebra.adjoin_mono (Set.union_subset_union_right _ (Set.image_mono ?_))
      rintro _ ⟨y, hy, rfl⟩
      exact hT0S hy
  rw [he]
  obtain ⟨s, hs⟩ := hO
  have hFfin : ((fun f => f / g) '' (Subtype.val '' T0 : Set K)).Finite :=
    (hT0f.image _).image _
  have h4 : Algebra.adjoin vk.integer (s : Set K) ≤
      Algebra.adjoin vk.integer ((s : Set K) ∪ (fun f => f / g) '' (Subtype.val '' T0)) :=
    Algebra.adjoin_mono Set.subset_union_left
  refine ⟨s ∪ hFfin.toFinset, ?_⟩
  rw [Finset.coe_union, Set.Finite.coe_toFinset]
  apply le_antisymm
  · refine Algebra.adjoin_mono (Set.union_subset_union_left _ ?_)
    intro z hz
    have hz' : z ∈ Algebra.adjoin vk.integer (s : Set K) := Algebra.subset_adjoin hz
    rw [hs] at hz'
    exact hz'
  · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · intro z hz
      have hz' : z ∈ O := hz
      rw [← hs] at hz'
      exact h4 hz'
    · exact fun z hz => Algebra.subset_adjoin (Or.inr hz)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.DilatationCharts.BlowupChartAlgebra

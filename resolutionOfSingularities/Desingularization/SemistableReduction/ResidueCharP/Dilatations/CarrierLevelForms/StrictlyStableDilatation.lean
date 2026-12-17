import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.GroundConstantIdeal
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.FormChart
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelModelConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNorm
open scoped BigOperators NNReal Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.LevelIdeals
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.BallFamilies

theorem hasCoeffsIn_span_mul_of_mem (τ : K →ₐ[k] MvPowerSeries σ K) (R : Subalgebra vk.integer K) {P Q : Set K} (hP : MapsCoeffsInto τ P) (hQ : MapsCoeffsInto τ Q) :
    ∀ f ∈ {f | ∃ a ∈ P, ∃ b ∈ Q, f = a * b}, HasCoeffsIn (span R {f | ∃ a ∈ P, ∃ b ∈ Q, f = a * b}) (τ f) := by
  classical
  rintro _ ⟨a, ha, b, hb, rfl⟩ d
  rw [map_mul, coeff_mul]
  exact Submodule.sum_mem _ fun p _ => Submodule.subset_span ⟨_, hP a ha p.1, _, hQ b hb p.2, rfl⟩

theorem span_span (R : Subalgebra vk.integer K) (S : Set K) : span R (span R S) = span R S := by
  unfold span
  rw [Submodule.span_eq]

theorem span_submodule_eq (R : Subalgebra vk.integer K) (N : Submodule R K) : span R (N : Set K) = N := by
  unfold span
  rw [Submodule.span_eq]

theorem fg_span_span_of_finite (R : Subalgebra vk.integer K) {S : Set K} (hS : S.Finite) : (Submodule.span R (span R S)).FG := by
  unfold span
  rw [Submodule.span_eq]
  exact ⟨hS.toFinset, by rw [Set.Finite.coe_toFinset]⟩

theorem exists_finite_span_eq_of_fg (R : Subalgebra vk.integer K) (N : Submodule R K) (hN : N.FG) :
    ∃ S' : Set K, S'.Finite ∧ span R S' = span R (N : Set K) := by
  obtain ⟨t, ht⟩ := hN
  refine ⟨t, t.finite_toSet, ?_⟩
  rw [span_submodule_eq]
  unfold span
  rw [ht]
end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_descent_of_coeff_mem_formField (L : FunctionFieldForm g K) {σ : Type} (τ : K →ₐ[g.Eb] MvPowerSeries σ K)
    (h : ∀ (f : L.FormField) (d : σ →₀ ℕ), ∃ c : L.FormField, L.incl c = coeff d (τ (L.incl f))) :
    ∃ τs : L.FormField →ₐ[L.E] MvPowerSeries σ L.FormField, ∀ f : L.FormField, MvPowerSeries.map L.incl (τs f) = τ (L.incl f) := by
  choose F hF using h
  let T : L.FormField → MvPowerSeries σ L.FormField := fun f d => F f d
  have hT : ∀ f, MvPowerSeries.map L.incl (T f) = τ (L.incl f) := fun f => by
    ext d; rw [coeff_map]; exact hF f d
  have inj : Function.Injective (MvPowerSeries.map (σ := σ) L.incl) := fun a b hab => by
    ext d; have := congrArg (coeff d) hab; rw [coeff_map, coeff_map] at this; exact L.incl.injective this
  refine ⟨{ toFun := T, map_one' := inj ?_, map_mul' := fun a b => inj ?_, map_zero' := inj ?_, map_add' := fun a b => inj ?_, commutes' := fun c => inj ?_ }, hT⟩
  · rw [hT, map_one, map_one, map_one]
  · rw [hT, map_mul, map_mul, map_mul, hT, hT]
  · rw [hT, map_zero, map_zero, map_zero]
  · rw [hT, map_add, map_add, map_add, hT, hT]
  · rw [hT, L.compat, AlgHom.commutes, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, map_C, L.compat]

theorem inclusion_coeff_eq_coeff_of_map_eq (L : FunctionFieldForm g K) {σ : Type} {τ : K →ₐ[g.Eb] MvPowerSeries σ K} {τs : L.FormField →ₐ[L.E] MvPowerSeries σ L.FormField}
    (hτ : ∀ f : L.FormField, MvPowerSeries.map L.incl (τs f) = τ (L.incl f)) (f : L.FormField) (d : σ →₀ ℕ) :
    L.incl (coeff d (τs f)) = coeff d (τ (L.incl f)) := by
  rw [← hτ f, coeff_map]

theorem mapsFieldOfDefinitionToPowerSeries_formField (L : FunctionFieldForm g K) {σ : Type} (τs : L.FormField →ₐ[L.E] MvPowerSeries σ L.FormField) : Desingularization.SemistableReduction.TerminalPresentations.MapsFieldOfDefinitionToPowerSeries L.valuation ⇑τs := by
  obtain ⟨s, hs⟩ := L.fg
  refine ⟨⊤, ⟨⟨s, ?_⟩, ?_, fun n x c _ hc he => ⟨c, fun i => trivial, hc, he⟩⟩, fun _ _ _ => trivial⟩
  · symm
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ (IntermediateField.adjoin L.E (s : Set L.FormField)).toSubfield := by rw [hs]; trivial
    rw [IntermediateField.adjoin_toSubfield] at hx
    refine Subfield.closure_mono (Set.union_subset_union ?_ le_rfl) hx
    rintro _ ⟨c, rfl⟩
    exact ⟨c, trivial, rfl⟩
  · rw [eq_top_iff]; intro x _; exact Subfield.subset_closure (Or.inl trivial)

theorem mapsCoeffsInto_restrictSubalgebra_of_descent (L : FunctionFieldForm g K) {σ : Type} {τ : K →ₐ[g.Eb] MvPowerSeries σ K} {τs : L.FormField →ₐ[L.E] MvPowerSeries σ L.FormField}
    (hτ : ∀ f : L.FormField, MvPowerSeries.map L.incl (τs f) = τ (L.incl f)) {R : Subalgebra g.vE.integer K} (hR : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto τ R) :
    Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto τs (L.restrictSubalgebra R) := fun f hf d => by
  show L.incl _ ∈ R
  rw [inclusion_coeff_eq_coeff_of_map_eq L hτ]; exact hR _ hf d
end

end Desingularization.SemistableReduction.LevelIdeals

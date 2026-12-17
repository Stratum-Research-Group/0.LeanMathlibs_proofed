import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SpanCoefficientsArithmetic
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpan
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ σ' : Type}

theorem subset_coeffSpan_of_isDeformationMap {R : Subalgebra vk.integer K} {τ : K → MvPowerSeries σ K} {I : Set K} (h : IsDeformationMap τ) :
    I ⊆ coeffSpan R τ I := by
  intro f hf
  apply Submodule.subset_span
  exact ⟨f, hf, 0, by rw [coeff_zero_eq_constantCoeff_apply, h f]⟩

theorem coeffSet_mono {τ : K → MvPowerSeries σ K} {I J : Set K} (h : I ⊆ J) : coeffSet τ I ⊆ coeffSet τ J :=
  fun _ ⟨f, hf, d, e⟩ => ⟨f, h hf, d, e⟩

theorem coeffSpan_subset_coeffSpan {R : Subalgebra vk.integer K} {τ : K → MvPowerSeries σ K} {I J : Set K} (h : I ⊆ J) :
    coeffSpan R τ I ⊆ coeffSpan R τ J :=
  fun _ hx => Submodule.span_mono (coeffSet_mono h) hx

theorem coeffSpan_subset_span_of_coeffSet_subset {R : Subalgebra vk.integer K} {τ : K → MvPowerSeries σ K} {I X : Set K}
    (h : coeffSet τ I ⊆ span R X) : coeffSpan R τ I ⊆ span R X :=
  fun _ hx => (Submodule.span_le (p := Submodule.span R X)).mpr h hx

theorem coeffSet_subset_coeffSpan {R : Subalgebra vk.integer K} {τ : K → MvPowerSeries σ K} {I : Set K} :
    coeffSet τ I ⊆ coeffSpan R τ I := Submodule.subset_span

theorem span_mono_subalgebra {R R' : Subalgebra vk.integer K} (h : R ≤ R') (X : Set K) : span R X ⊆ span R' X := by
  intro x hx
  rw [mem_span_iff_mem_submoduleSpan] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have e : r • x = (⟨r, h r.2⟩ : R') • x := rfl
    rw [e]
    exact Submodule.smul_mem _ _ hx

theorem hasCoeffsIn_coeffSpan_of_mem_span (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K} {S : Set K} (hk : MapsCoeffsInto τ (R : Set K))
    {f : K} (hf : f ∈ span R S) : HasCoeffsIn (coeffSpan R τ S) (τ f) := by
  rw [mem_span_iff_mem_submoduleSpan] at hf
  induction hf using Submodule.span_induction with
  | mem x hx => intro d; exact Submodule.subset_span ⟨x, hx, d, rfl⟩
  | zero => intro d; rw [map_zero, map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => intro d; rw [map_add, map_add]; exact Submodule.add_mem _ (hx d) (hy d)
  | smul r x _ hx =>
    have e : r • x = (r : K) * x := rfl
    rw [e, map_mul]
    exact hasCoeffsIn_span_mul (hk r r.2) hx

theorem coeffSpan_span_of_le {R R' : Subalgebra vk.integer K} (τ : PowerSeriesHom vk K σ) {S : Set K} (hk : MapsCoeffsInto τ (R' : Set K))
    (hR : R ≤ R') : coeffSpan R' τ (span R' S) = coeffSpan R' τ S ∧ span R' (coeffSpan R τ S) = coeffSpan R' τ S := by
  constructor
  · apply Set.Subset.antisymm
    · apply coeffSpan_subset_span_of_coeffSet_subset
      rintro _ ⟨f, hf, d, rfl⟩
      exact hasCoeffsIn_coeffSpan_of_mem_span τ hk hf d
    · exact coeffSpan_subset_coeffSpan Submodule.subset_span
  · apply Set.Subset.antisymm
    · intro x hx
      exact (Submodule.span_le (p := Submodule.span R' (coeffSet τ S))).mpr
        (span_mono_subalgebra hR _) hx
    · intro x hx
      exact Submodule.span_mono (Submodule.subset_span (R := R)) hx

theorem coeffSet_composeExpansions (τ₁ : K → MvPowerSeries σ K) (τ₂ : K → MvPowerSeries σ' K) (I : Set K) :
    coeffSet (composeExpansions τ₁ τ₂) I = coeffSet τ₁ (coeffSet τ₂ I) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨f, hf, d, rfl⟩
    exact ⟨_, ⟨f, hf, _, rfl⟩, _, rfl⟩
  · rintro _ ⟨_, ⟨f, hf, e', rfl⟩, e, rfl⟩
    refine ⟨f, hf, Finsupp.sumFinsuppEquivProdFinsupp.symm (e, e'), ?_⟩
    show _ = coeff _ (τ₁ (coeff _ (τ₂ f)))
    rw [Equiv.apply_symm_apply]

theorem coeffSpan_composeExpansions_eq {R : Subalgebra vk.integer K} (τ₁ : PowerSeriesHom vk K σ) (τ₂ : K → MvPowerSeries σ' K)
    {I : Set K} (hk : MapsCoeffsInto τ₁ (R : Set K)) : coeffSpan R (composeExpansions τ₁ τ₂) I = coeffSpan R τ₁ (coeffSpan R τ₂ I) := by
  show span R (coeffSet (composeExpansions τ₁ τ₂) I) = coeffSpan R τ₁ (span R (coeffSet τ₂ I))
  rw [(coeffSpan_span_of_le τ₁ hk le_rfl).1, coeffSet_composeExpansions]
  rfl

theorem coeffSpan_subst_subset [Finite σ] {R : Subalgebra vk.integer K} {τ : K → MvPowerSeries σ K}
    {τ' : K → MvPowerSeries σ' K} {c : σ → MvPowerSeries σ' K} {I : Set K} (hc : HasCoeffsInWithoutConstant (R : Set K) c)
    (h : ∀ f, τ' f = subst c (τ f)) : coeffSpan R τ' I ⊆ coeffSpan R τ I := by
  apply coeffSpan_subset_span_of_coeffSet_subset
  rintro _ ⟨f, hf, d, rfl⟩
  rw [h f]
  exact hasCoeffsIn_span_subst hc (fun e => coeffSet_subset_coeffSpan ⟨f, hf, e, rfl⟩) d

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpan

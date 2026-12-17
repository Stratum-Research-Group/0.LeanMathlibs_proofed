import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.HasCoeffsInSpan
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientSpans
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ σ' : Type}

theorem subset_coeffSpan_of_isConstantCoeffSection {R : Subalgebra k K} {τ : K → MvPowerSeries σ K} {I : Set K} (h : IsConstantCoeffSection τ) :
    I ⊆ coeffSpan R τ I := by
  intro f hf
  apply Submodule.subset_span
  exact ⟨f, hf, 0, by rw [coeff_zero_eq_constantCoeff_apply, h f]⟩

theorem coeffSet_mono {τ : K → MvPowerSeries σ K} {I J : Set K} (h : I ⊆ J) : coeffSet τ I ⊆ coeffSet τ J :=
  fun _ ⟨f, hf, d, e⟩ => ⟨f, h hf, d, e⟩

theorem coeffSpan_subset_coeffSpan {R : Subalgebra k K} {τ : K → MvPowerSeries σ K} {I J : Set K} (h : I ⊆ J) :
    coeffSpan R τ I ⊆ coeffSpan R τ J :=
  fun _ hx => Submodule.span_mono (coeffSet_mono h) hx

theorem coeffSpan_subset_spanIn_of_coeffSet_subset {R : Subalgebra k K} {τ : K → MvPowerSeries σ K} {I X : Set K}
    (h : coeffSet τ I ⊆ spanIn R X) : coeffSpan R τ I ⊆ spanIn R X :=
  fun _ hx => (Submodule.span_le (p := Submodule.span R X)).mpr h hx

theorem coeffSet_subset_coeffSpan {R : Subalgebra k K} {τ : K → MvPowerSeries σ K} {I : Set K} :
    coeffSet τ I ⊆ coeffSpan R τ I := Submodule.subset_span

theorem spanIn_mono_of_le {R R' : Subalgebra k K} (h : R ≤ R') (X : Set K) : spanIn R X ⊆ spanIn R' X := by
  intro x hx
  rw [mem_spanIn_iff_mem_span] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have e : r • x = (⟨r, h r.2⟩ : R') • x := rfl
    rw [e]
    exact Submodule.smul_mem _ _ hx

theorem hasCoeffsIn_coeffSpan_of_mem_spanIn (τ : PowerSeriesHom k K σ) {R : Subalgebra k K} {S : Set K} (hk : Preserves τ (R : Set K))
    {f : K} (hf : f ∈ spanIn R S) : HasCoeffsIn (coeffSpan R τ S) (τ f) := by
  rw [mem_spanIn_iff_mem_span] at hf
  induction hf using Submodule.span_induction with
  | mem x hx => intro d; exact Submodule.subset_span ⟨x, hx, d, rfl⟩
  | zero => intro d; rw [map_zero, map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => intro d; rw [map_add, map_add]; exact Submodule.add_mem _ (hx d) (hy d)
  | smul r x _ hx =>
    have e : r • x = (r : K) * x := rfl
    rw [e, map_mul]
    exact hasCoeffsIn_spanIn_mul (hk r r.2) hx

theorem coeffSpan_spanIn_eq_of_le_of_preserves {R R' : Subalgebra k K} (τ : PowerSeriesHom k K σ) {S : Set K} (hk : Preserves τ (R' : Set K))
    (hR : R ≤ R') : coeffSpan R' τ (spanIn R' S) = coeffSpan R' τ S ∧ spanIn R' (coeffSpan R τ S) = coeffSpan R' τ S := by
  constructor
  · apply Set.Subset.antisymm
    · apply coeffSpan_subset_spanIn_of_coeffSet_subset
      rintro _ ⟨f, hf, d, rfl⟩
      exact hasCoeffsIn_coeffSpan_of_mem_spanIn τ hk hf d
    · exact coeffSpan_subset_coeffSpan Submodule.subset_span
  · apply Set.Subset.antisymm
    · intro x hx
      exact (Submodule.span_le (p := Submodule.span R' (coeffSet τ S))).mpr
        (spanIn_mono_of_le hR _) hx
    · intro x hx
      exact Submodule.span_mono (Submodule.subset_span (R := R)) hx

theorem coeffSet_compExpansion (τ₁ : K → MvPowerSeries σ K) (τ₂ : K → MvPowerSeries σ' K) (I : Set K) :
    coeffSet (compExpansion τ₁ τ₂) I = coeffSet τ₁ (coeffSet τ₂ I) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨f, hf, d, rfl⟩
    exact ⟨_, ⟨f, hf, _, rfl⟩, _, rfl⟩
  · rintro _ ⟨_, ⟨f, hf, e', rfl⟩, e, rfl⟩
    refine ⟨f, hf, Finsupp.sumFinsuppEquivProdFinsupp.symm (e, e'), ?_⟩
    show _ = coeff _ (τ₁ (coeff _ (τ₂ f)))
    rw [Equiv.apply_symm_apply]

theorem coeffSpan_compExpansion_eq_coeffSpan_coeffSpan {R : Subalgebra k K} (τ₁ : PowerSeriesHom k K σ) (τ₂ : K → MvPowerSeries σ' K)
    {I : Set K} (hk : Preserves τ₁ (R : Set K)) : coeffSpan R (compExpansion τ₁ τ₂) I = coeffSpan R τ₁ (coeffSpan R τ₂ I) := by
  show spanIn R (coeffSet (compExpansion τ₁ τ₂) I) = coeffSpan R τ₁ (spanIn R (coeffSet τ₂ I))
  rw [(coeffSpan_spanIn_eq_of_le_of_preserves τ₁ hk le_rfl).1, coeffSet_compExpansion]
  rfl

theorem coeffSpan_subset_of_eq_subst [Finite σ] {R : Subalgebra k K} {τ : K → MvPowerSeries σ K}
    {τ' : K → MvPowerSeries σ' K} {c : σ → MvPowerSeries σ' K} {I : Set K} (hc : HasZeroConstantCoeffIn (R : Set K) c)
    (h : ∀ f, τ' f = subst c (τ f)) : coeffSpan R τ' I ⊆ coeffSpan R τ I := by
  apply coeffSpan_subset_spanIn_of_coeffSet_subset
  rintro _ ⟨f, hf, d, rfl⟩
  rw [h f]
  exact hasCoeffsIn_spanIn_subst hc (fun e => coeffSet_subset_coeffSpan ⟨f, hf, e, rfl⟩) d

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientSpans

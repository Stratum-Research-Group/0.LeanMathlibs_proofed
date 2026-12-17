import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PresentationGroupLaw
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FamilyLiftsToCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mem_span_singleton {R : Subalgebra vk.integer K} {t x : K} : x ∈ span R {t} ↔ ∃ r ∈ R, x = r * t := by
  unfold span
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem span_span (R : Subalgebra vk.integer K) (S : Set K) : span R (span R S) = span R S := by
  unfold span
  exact congrArg SetLike.coe (Submodule.span_eq _)

theorem subset_span (R : Subalgebra vk.integer K) (S : Set K) : S ⊆ span R S :=
  fun _ hx => Submodule.subset_span hx

theorem span_subset_of_subset_span {R : Subalgebra vk.integer K} {S T : Set K} (h : S ⊆ span R T) :
    span R S ⊆ span R T := by
  unfold span at *
  intro x hx
  exact (Submodule.span_le.mpr h) hx

theorem span_mono {R : Subalgebra vk.integer K} {S T : Set K} (h : S ⊆ T) : span R S ⊆ span R T :=
  span_subset_of_subset_span (h.trans (subset_span R T))

theorem mem_integralClosureIdeal_of_mem_span {R : Subalgebra vk.integer K} {I : Set K} {x : K} (h : x ∈ span R I) : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I := by
  classical
  refine ⟨1, fun j => if j = 1 then -x else 0, one_pos, fun j => ?_, ?_⟩
  · dsimp only
    by_cases hj : j = 1
    · subst hj
      rw [if_pos rfl, pow_one]
      exact Submodule.neg_mem _ h
    · rw [if_neg hj]
      exact Submodule.zero_mem _
  · simp

theorem dominates_refl (R : Subalgebra vk.integer K) : Dominates R R := ⟨le_rfl, fun _ h => h⟩

theorem pullback_eq_span (hV : VarietyProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {R : Subalgebra vk.integer K} (hR : R ∈ X)
    (hl : IsLocalSubalgebra R) (J : IdealSheaf vk K) : pullback X J R = span R (J R) := by
  unfold pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R₁, hR₁, hd, hf⟩
    rw [hV.dom_eq hX hR₁ hR hl hd (dominates_refl R)] at hf
    exact hf
  · intro hf
    exact ⟨R, hR, dominates_refl R, hf⟩

theorem isLocalizationOf_away (hB : SpecLocalizationProperties vk) {A : Subalgebra vk.integer K} {h : K} (hh : h ∈ A) (h0 : h ≠ 0) :
    IsLocalizationOf A (away A h) := by
  refine ⟨fun x hx => Algebra.subset_adjoin (Or.inl hx), fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := (hB.mem_away hh h0).mp hx
  have hhA : ∀ y ∈ A, y ∈ away A h := fun y hy => Algebra.subset_adjoin (Or.inl hy)
  refine ⟨h ^ n * x, hn, h ^ n, A.pow_mem hh n, ⟨hhA _ (A.pow_mem hh n), pow_ne_zero _ h0, ?_⟩, ?_⟩
  · have hinv : h⁻¹ ∈ away A h := Algebra.subset_adjoin (Or.inr (Set.mem_singleton _))
    rw [← inv_pow]
    exact (away A h).pow_mem hinv n
  · field_simp

theorem exists_finite_away_cover_ideal_eq_span (hB : SpecLocalizationProperties vk) {X : ModelSpace vk K} {π : IdealSheaf vk K} (hI : IsCoherentIdealSheaf X π)
    (hP : ∀ R ∈ X, GlobalPrincipalization.IsPrincipalAt π R) {A : Subalgebra vk.integer K} (hA : GlobalPrincipalization.IsAffineChart A) (hAX : spec A ⊆ X) :
    ∃ T : Set K, T.Finite ∧ T ⊆ A ∧ (∀ R ∈ spec A, ∃ h ∈ T, IsUnitIn R h) ∧
      ∀ h ∈ T, h ≠ 0 ∧ ∃ g ∈ away A h, g ≠ 0 ∧ ∀ R ∈ spec (away A h), π R = span R {g} := by
  obtain ⟨S, hSf, hSA, ⟨f₀, hf₀S, hf₀⟩, hS⟩ := hI A hA hAX
  let G : Set K := {h | h ∈ A ∧ h ≠ 0 ∧ ∃ g ∈ away A h, g ≠ 0 ∧ ∀ R ∈ spec (away A h), π R = span R {g}}
  have hcov : ∀ R ∈ spec A, ∃ h ∈ G, IsUnitIn R h := by
    intro R hR
    obtain ⟨hRl, hRA⟩ := hB.spec_iff.mp hR
    obtain ⟨g₀, hg₀⟩ := hP R (hAX hR)
    have hS' : span R S = span R {g₀} := by rw [← hS R hR, hg₀]
    have hg₀0 : g₀ ≠ 0 := by
      rintro rfl
      have : f₀ ∈ span R {(0 : K)} := hS' ▸ subset_span R S hf₀S
      obtain ⟨r, _, hr⟩ := mem_span_singleton.mp this
      exact hf₀ (by simp [hr])
    obtain ⟨t, htS, ht0, ht⟩ := hB.gen_of_princ hRl hg₀0 hS'
    have hT : {x | ∃ s ∈ S, x = s / t}.Finite := by
      have : {x | ∃ s ∈ S, x = s / t} = (fun s => s / t) '' S := by
        ext x
        simp [eq_comm]
      rw [this]
      exact hSf.image _
    have hTR : {x | ∃ s ∈ S, x = s / t} ⊆ R := by
      rintro _ ⟨s, hs, rfl⟩
      have : s ∈ span R {t} := ht ▸ subset_span R S hs
      obtain ⟨r, hr, rfl⟩ := mem_span_singleton.mp this
      rw [mul_div_assoc, div_self ht0, mul_one]
      exact hr
    obtain ⟨h, hhA, hhU, hsub⟩ := hB.spread hR hT hTR
    refine ⟨h, ⟨hhA, hhU.2.1, t, Algebra.subset_adjoin (Or.inl (hSA htS)), ht0, ?_⟩, hhU⟩
    intro R₂ hR₂
    have hR₂A : R₂ ∈ spec A :=
      ((hB.away_chart hA hhA hhU.2.1).2 ▸ hR₂ : R₂ ∈ {R ∈ spec A | IsUnitIn R h}).1
    rw [hS R₂ hR₂A]
    apply le_antisymm
    · apply span_subset_of_subset_span
      intro s hs
      have hst : s / t ∈ away A h := hsub ⟨s, hs, rfl⟩
      have hle : away A h ≤ R₂ := (hB.spec_iff.mp hR₂).2.1
      exact mem_span_singleton.mpr ⟨s / t, hle hst, by rw [div_mul_cancel₀ _ ht0]⟩
    · exact span_mono (Set.singleton_subset_iff.mpr htS)
  obtain ⟨T', hT'G, hT'f, hT'⟩ := hB.qc hA (T := G) (fun h hh => hh.1)
  refine ⟨T', hT'f, fun h hh => (hT'G hh).1, fun R hR => hT' R hR (hcov R hR), fun h hh => ?_⟩
  exact (hT'G hh).2

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FamilyLiftsToCube

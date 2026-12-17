import Desingularization.SemistableReduction.SeriesFamilies.LiftedGroupLaw
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CubeFamilyLifts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mem_spanIn_singleton {R : Subalgebra k K} {t x : K} : x ∈ Desingularization.LogRegularModels.spanIn R {t} ↔ ∃ r ∈ R, x = r * t := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem spanIn_spanIn (R : Subalgebra k K) (S : Set K) : Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.spanIn R S := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_coe_eq_restrictScalars, Submodule.restrictScalars_self]

theorem subset_spanIn (R : Subalgebra k K) (S : Set K) : S ⊆ Desingularization.LogRegularModels.spanIn R S :=
  fun _ hx => Submodule.subset_span hx

theorem spanIn_subset_of_subset {R : Subalgebra k K} {S T : Set K} (h : S ⊆ Desingularization.LogRegularModels.spanIn R T) : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R T := by
  unfold Desingularization.LogRegularModels.spanIn at *
  intro x hx
  exact (Submodule.span_le.mpr h) hx

theorem spanIn_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R T :=
  spanIn_subset_of_subset (h.trans (subset_spanIn R T))

theorem mem_integralClosure_of_mem_spanIn {R : Subalgebra k K} {I : Set K} {x : K} (h : x ∈ Desingularization.LogRegularModels.spanIn R I) : x ∈ Desingularization.LogRegularModels.integralClosureIdeal R I := by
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

theorem dominates_refl (R : Subalgebra k K) : Desingularization.LogRegularModels.Dominates R R := ⟨le_rfl, fun _ h => h⟩

theorem pull_eq_spanIn (hV : NormalVarietyProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {R : Subalgebra k K} (hR : R ∈ X)
    (hl : IsLocalSubalgebra R) (J : Desingularization.LogRegularModels.IdealSheaf k K) : Desingularization.LogRegularModels.pullback X J R = Desingularization.LogRegularModels.spanIn R (J R) := by
  unfold Desingularization.LogRegularModels.pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R₁, hR₁, hd, hf⟩
    rw [hV.dom_eq hX hR₁ hR hl hd (dominates_refl R)] at hf
    exact hf
  · intro hf
    exact ⟨R, hR, dominates_refl R, hf⟩

theorem isLocalizationOf_away (hB : SubalgebraSpectrumProperties k) {A : Subalgebra k K} {h : K} (hh : h ∈ A) (h0 : h ≠ 0) :
    IsLocalizationOf A (away A h) := by
  refine ⟨fun x hx => Algebra.subset_adjoin (Or.inl hx), fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := (hB.mem_away hh h0).mp hx
  have hhA : ∀ y ∈ A, y ∈ away A h := fun y hy => Algebra.subset_adjoin (Or.inl hy)
  refine ⟨h ^ n * x, hn, h ^ n, A.pow_mem hh n, ⟨hhA _ (A.pow_mem hh n), pow_ne_zero _ h0, ?_⟩, ?_⟩
  · have hinv : h⁻¹ ∈ away A h := Algebra.subset_adjoin (Or.inr (Set.mem_singleton _))
    rw [← inv_pow]
    exact (away A h).pow_mem hinv n
  · field_simp

theorem exists_finite_principal_cover (hB : SubalgebraSpectrumProperties k) {X : Desingularization.LogRegularModels.Model k K} {π : Desingularization.LogRegularModels.IdealSheaf k K} (hI : Desingularization.LogRegularModels.IsCoherentIdeal X π)
    (hP : ∀ R ∈ X, BallPresentations.IsPrincipalAt π R) {A : Subalgebra k K} (hA : Desingularization.LogRegularModels.IsAffineChart A) (hAX : Desingularization.LogRegularModels.spec A ⊆ X) :
    ∃ T : Set K, T.Finite ∧ T ⊆ A ∧ (∀ R ∈ Desingularization.LogRegularModels.spec A, ∃ h ∈ T, Desingularization.LogRegularModels.IsUnitIn R h) ∧
      ∀ h ∈ T, h ≠ 0 ∧ ∃ g ∈ away A h, g ≠ 0 ∧ ∀ R ∈ Desingularization.LogRegularModels.spec (away A h), π R = Desingularization.LogRegularModels.spanIn R {g} := by
  obtain ⟨S, hSf, hSA, ⟨f₀, hf₀S, hf₀⟩, hS⟩ := hI A hA hAX
  let G : Set K := {h | h ∈ A ∧ h ≠ 0 ∧ ∃ g ∈ away A h, g ≠ 0 ∧ ∀ R ∈ Desingularization.LogRegularModels.spec (away A h), π R = Desingularization.LogRegularModels.spanIn R {g}}
  have hcov : ∀ R ∈ Desingularization.LogRegularModels.spec A, ∃ h ∈ G, Desingularization.LogRegularModels.IsUnitIn R h := by
    intro R hR
    obtain ⟨hRl, hRA⟩ := hB.spec_iff.mp hR
    obtain ⟨g₀, hg₀⟩ := hP R (hAX hR)
    have hS' : Desingularization.LogRegularModels.spanIn R S = Desingularization.LogRegularModels.spanIn R {g₀} := by rw [← hS R hR, hg₀]
    have hg₀0 : g₀ ≠ 0 := by
      rintro rfl
      have : f₀ ∈ Desingularization.LogRegularModels.spanIn R {(0 : K)} := hS' ▸ subset_spanIn R S hf₀S
      obtain ⟨r, _, hr⟩ := mem_spanIn_singleton.mp this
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
      have : s ∈ Desingularization.LogRegularModels.spanIn R {t} := ht ▸ subset_spanIn R S hs
      obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.mp this
      rw [mul_div_assoc, div_self ht0, mul_one]
      exact hr
    obtain ⟨h, hhA, hhU, hsub⟩ := hB.spread hR hT hTR
    refine ⟨h, ⟨hhA, hhU.2.1, t, Algebra.subset_adjoin (Or.inl (hSA htS)), ht0, ?_⟩, hhU⟩
    intro R₂ hR₂
    have hR₂A : R₂ ∈ Desingularization.LogRegularModels.spec A :=
      ((hB.away_chart hA hhA hhU.2.1).2 ▸ hR₂ : R₂ ∈ {R ∈ Desingularization.LogRegularModels.spec A | IsUnitIn R h}).1
    rw [hS R₂ hR₂A]
    apply le_antisymm
    · apply spanIn_subset_of_subset
      intro s hs
      have hst : s / t ∈ away A h := hsub ⟨s, hs, rfl⟩
      have hle : away A h ≤ R₂ := (hB.spec_iff.mp hR₂).2.1
      exact mem_spanIn_singleton.mpr ⟨s / t, hle hst, by rw [div_mul_cancel₀ _ ht0]⟩
    · exact spanIn_mono (Set.singleton_subset_iff.mpr htS)
  obtain ⟨T', hT'G, hT'f, hT'⟩ := hB.qc hA (T := G) (fun h hh => hh.1)
  refine ⟨T', hT'f, fun h hh => (hT'G hh).1, fun R hR => hT' R hR (hcov R hR), fun h hh => ?_⟩
  exact (hT'G hh).2

end Desingularization.SemistableReduction.BallFamilies.CubeFamilyLifts

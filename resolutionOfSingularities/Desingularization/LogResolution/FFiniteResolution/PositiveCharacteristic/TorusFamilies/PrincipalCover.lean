import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.FormalGroupLaw
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeFamilyLifts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem mem_spanIn_singleton {R : Subalgebra k K} {t x : K} : x ∈ spanIn R {t} ↔ ∃ r ∈ R, x = r * t := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem spanIn_spanIn (R : Subalgebra k K) (S : Set K) : spanIn R (spanIn R S) = spanIn R S := by
  unfold spanIn
  rw [Submodule.span_coe_eq_restrictScalars, Submodule.restrictScalars_self]

theorem subset_spanIn (R : Subalgebra k K) (S : Set K) : S ⊆ spanIn R S :=
  fun _ hx => Submodule.subset_span hx

theorem spanIn_subset_of_subset_spanIn {R : Subalgebra k K} {S T : Set K} (h : S ⊆ spanIn R T) :
    spanIn R S ⊆ spanIn R T := by
  unfold spanIn at *
  intro x hx
  exact (Submodule.span_le.mpr h) hx

theorem spanIn_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : spanIn R S ⊆ spanIn R T :=
  spanIn_subset_of_subset_spanIn (h.trans (subset_spanIn R T))

theorem mem_integralClosureIdeal_of_mem_spanIn {R : Subalgebra k K} {I : Set K} {x : K} (h : x ∈ spanIn R I) : x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I := by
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

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, fun _ h => h⟩

theorem pullback_eq_spanIn (hV : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R : Subalgebra k K} (hR : R ∈ X)
    (hl : IsLocalSubalgebra R) (J : IdealSheaf k K) : pullback X J R = spanIn R (J R) := by
  unfold pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R₁, hR₁, hd, hf⟩
    rw [hV.dom_eq hX hR₁ hR hl hd (dominates_refl R)] at hf
    exact hf
  · intro hf
    exact ⟨R, hR, dominates_refl R, hf⟩

theorem isLocalizationOf_localizationAway (hB : SubalgebraSpecProperties k) {A : Subalgebra k K} {h : K} (hh : h ∈ A) (h0 : h ≠ 0) :
    IsLocalizationOf A (localizationAway A h) := by
  refine ⟨fun x hx => Algebra.subset_adjoin (Or.inl hx), fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := (hB.mem_away hh h0).mp hx
  have hhA : ∀ y ∈ A, y ∈ localizationAway A h := fun y hy => Algebra.subset_adjoin (Or.inl hy)
  refine ⟨h ^ n * x, hn, h ^ n, A.pow_mem hh n, ⟨hhA _ (A.pow_mem hh n), pow_ne_zero _ h0, ?_⟩, ?_⟩
  · have hinv : h⁻¹ ∈ localizationAway A h := Algebra.subset_adjoin (Or.inr (Set.mem_singleton _))
    rw [← inv_pow]
    exact (localizationAway A h).pow_mem hinv n
  · field_simp

theorem exists_finite_principal_cover_of_isAffineChart (hB : SubalgebraSpecProperties k) {X : BirationalSpace k K} {π : IdealSheaf k K} (hI : IsCoherentIdeal X π)
    (hP : ∀ R ∈ X, GlobalPresentations.IsPrincipalAt π R) {A : Subalgebra k K} (hA : GlobalPresentations.IsAffineChart A) (hAX : spec A ⊆ X) :
    ∃ T : Set K, T.Finite ∧ T ⊆ A ∧ (∀ R ∈ spec A, ∃ h ∈ T, IsUnitIn R h) ∧
      ∀ h ∈ T, h ≠ 0 ∧ ∃ g ∈ localizationAway A h, g ≠ 0 ∧ ∀ R ∈ spec (localizationAway A h), π R = spanIn R {g} := by
  obtain ⟨S, hSf, hSA, ⟨f₀, hf₀S, hf₀⟩, hS⟩ := hI A hA hAX
  let G : Set K := {h | h ∈ A ∧ h ≠ 0 ∧ ∃ g ∈ localizationAway A h, g ≠ 0 ∧
    ∀ R ∈ spec (localizationAway A h), π R = spanIn R {g}}
  have hcov : ∀ R ∈ spec A, ∃ h ∈ G, IsUnitIn R h := by
    intro R hR
    obtain ⟨hRl, hRA⟩ := hB.spec_iff.mp hR
    obtain ⟨g₀, hg₀⟩ := hP R (hAX hR)
    have hS' : spanIn R S = spanIn R {g₀} := by rw [← hS R hR, hg₀]
    have hg₀0 : g₀ ≠ 0 := by
      rintro rfl
      have : f₀ ∈ spanIn R {(0 : K)} := hS' ▸ subset_spanIn R S hf₀S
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
      have : s ∈ spanIn R {t} := ht ▸ subset_spanIn R S hs
      obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.mp this
      rw [mul_div_assoc, div_self ht0, mul_one]
      exact hr
    obtain ⟨h, hhA, hhU, hsub⟩ := hB.spread hR hT hTR
    refine ⟨h, ⟨hhA, hhU.2.1, t, Algebra.subset_adjoin (Or.inl (hSA htS)), ht0, ?_⟩, hhU⟩
    intro R₂ hR₂
    have hR₂A : R₂ ∈ spec A :=
      ((hB.away_chart hA hhA hhU.2.1).2 ▸ hR₂ : R₂ ∈ {R ∈ spec A | IsUnitIn R h}).1
    rw [hS R₂ hR₂A]
    apply le_antisymm
    · apply spanIn_subset_of_subset_spanIn
      intro s hs
      have hst : s / t ∈ localizationAway A h := hsub ⟨s, hs, rfl⟩
      have hle : localizationAway A h ≤ R₂ := (hB.spec_iff.mp hR₂).2.1
      exact mem_spanIn_singleton.mpr ⟨s / t, hle hst, by rw [div_mul_cancel₀ _ ht0]⟩
    · exact spanIn_mono (Set.singleton_subset_iff.mpr htS)
  obtain ⟨T', hT'G, hT'f, hT'⟩ := hB.qc hA (T := G) (fun h hh => hh.1)
  refine ⟨T', hT'f, fun h hh => (hT'G hh).1, fun R hR => hT' R hR (hcov R hR), fun h hh => ?_⟩
  exact (hT'G hh).2

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeFamilyLifts

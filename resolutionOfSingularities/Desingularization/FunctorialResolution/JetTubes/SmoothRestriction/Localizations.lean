import Desingularization.FunctorialResolution.JetTubes.SmoothRestriction.NormalizedBlowupCharts
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.JetTubes.SmoothRestriction

open Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallPresentations

noncomputable section

variable {k K L : Type u} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]

theorem le_away (A : Subalgebra k K) (f : K) : A ≤ Desingularization.SemistableReduction.BirationalAlgebra.away A f := by
  intro x hx
  unfold away
  exact Algebra.subset_adjoin (Set.mem_union_left _ hx)

theorem inv_mem_away (A : Subalgebra k K) (f : K) : f⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away A f := by
  unfold away
  exact Algebra.subset_adjoin (Set.mem_union_right _ rfl)

theorem isLocalization_away (A : Subalgebra k K) (f : K) (hf : f ∈ A) (hf0 : f ≠ 0) :
    @IsLocalization.Away A _ ⟨f, hf⟩ (Desingularization.SemistableReduction.BirationalAlgebra.away A f) _ (Subalgebra.inclusion (le_away A f)).toRingHom.toAlgebra := by
  let _ : Algebra A (away A f) := (Subalgebra.inclusion (le_away A f)).toRingHom.toAlgebra
  have hmap : ∀ a : A, ((algebraMap A (away A f) a : away A f) : K) = (a : K) := fun _ => rfl
  refine IsLocalization.Away.mk _ ?_ ?_ ?_
  · refine ⟨⟨algebraMap A _ ⟨f, hf⟩, ⟨f⁻¹, inv_mem_away A f⟩, ?_, ?_⟩, rfl⟩ <;>
      apply Subtype.ext <;> simp [hmap, hf0]
  · rintro ⟨s, hs⟩
    have key : ∃ n : ℕ, s * f ^ n ∈ A := by
      unfold away at hs
      induction hs using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with hx | hx
        · exact ⟨0, by rw [pow_zero, mul_one]; exact hx⟩
        · rw [Set.mem_singleton_iff] at hx
          subst hx
          exact ⟨1, by rw [pow_one, inv_mul_cancel₀ hf0]; exact A.one_mem⟩
      | algebraMap r => exact ⟨0, by rw [pow_zero, mul_one]; exact A.algebraMap_mem r⟩
      | add x y _ _ hx hy =>
        obtain ⟨n, hn⟩ := hx
        obtain ⟨m, hm⟩ := hy
        refine ⟨n + m, ?_⟩
        have e : (x + y) * f ^ (n + m) = (x * f ^ n) * f ^ m + (y * f ^ m) * f ^ n := by ring
        rw [e]
        exact A.add_mem (A.mul_mem hn (A.pow_mem hf m)) (A.mul_mem hm (A.pow_mem hf n))
      | mul x y _ _ hx hy =>
        obtain ⟨n, hn⟩ := hx
        obtain ⟨m, hm⟩ := hy
        refine ⟨n + m, ?_⟩
        have e : (x * y) * f ^ (n + m) = (x * f ^ n) * (y * f ^ m) := by ring
        rw [e]
        exact A.mul_mem hn hm
    obtain ⟨n, hn⟩ := key
    refine ⟨n, ⟨s * f ^ n, hn⟩, ?_⟩
    apply Subtype.ext
    simp [hmap]
  · intro a b h
    refine ⟨0, ?_⟩
    simp only [pow_zero, one_mul]
    apply Subtype.ext
    simpa [hmap] using congrArg Subtype.val h

theorem map_mem_away (Ψ : K →ₐ[k] L) {A : Subalgebra k K} {A' : Subalgebra k L} (hAA' : ∀ a ∈ A, Ψ a ∈ A') (f : K) :
    ∀ x ∈ Desingularization.SemistableReduction.BirationalAlgebra.away A f, Ψ x ∈ Desingularization.SemistableReduction.BirationalAlgebra.away A' (Ψ f) := by
  intro x hx
  unfold away at hx ⊢
  have h1 : Ψ x ∈ (Algebra.adjoin k ((A : Set K) ∪ {f⁻¹})).map Ψ := Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩
  rw [← Algebra.adjoin_image] at h1
  refine Algebra.adjoin_mono ?_ h1
  rintro _ ⟨y, hy, rfl⟩
  rcases hy with hy | hy
  · exact Or.inl (hAA' y hy)
  · rw [Set.mem_singleton_iff] at hy
    subst hy
    exact Or.inr (by simp [map_inv₀])

theorem away_restrict_smooth (Ψ : K →ₐ[k] L) {A : Subalgebra k K} {A' : Subalgebra k L} (hAA' : ∀ a ∈ A, Ψ a ∈ A')
    (hsm : (restrictMap Ψ A A' hAA').Smooth) {f : K} (hf : f ∈ A) (hf0 : f ≠ 0) :
    (restrictMap Ψ (Desingularization.SemistableReduction.BirationalAlgebra.away A f) (Desingularization.SemistableReduction.BirationalAlgebra.away A' (Ψ f)) (map_mem_away Ψ hAA' f)).Smooth := by
  have hfA' : Ψ f ∈ A' := hAA' f hf
  have hΨf0 : Ψ f ≠ 0 := (map_ne_zero Ψ).mpr hf0
  let _ : Algebra A (away A f) := (Subalgebra.inclusion (le_away A f)).toRingHom.toAlgebra
  let _ : Algebra A' (away A' (Ψ f)) := (Subalgebra.inclusion (le_away A' (Ψ f))).toRingHom.toAlgebra
  have : IsLocalization (Submonoid.powers (⟨f, hf⟩ : A)) (away A f) := isLocalization_away A f hf hf0
  have hpow : Submonoid.map (restrictMap Ψ A A' hAA') (Submonoid.powers (⟨f, hf⟩ : A)) =
      Submonoid.powers (⟨Ψ f, hfA'⟩ : A') := by
    rw [Submonoid.map_powers]
    rfl
  have : IsLocalization (Submonoid.map (restrictMap Ψ A A' hAA') (Submonoid.powers (⟨f, hf⟩ : A)))
      (away A' (Ψ f)) := by
    rw [hpow]
    exact isLocalization_away A' (Ψ f) hfA' hΨf0
  have key := RingHom.Smooth.isStableUnderBaseChange.localizationPreserves (restrictMap Ψ A A' hAA')
    (Submonoid.powers (⟨f, hf⟩ : A)) (away A f) (away A' (Ψ f)) hsm
  convert key using 1
  apply IsLocalization.ringHom_ext (Submonoid.powers (⟨f, hf⟩ : A))
  rw [IsLocalization.map_comp]
  ext x
  rfl

end

end Desingularization.FunctorialResolution.JetTubes.SmoothRestriction

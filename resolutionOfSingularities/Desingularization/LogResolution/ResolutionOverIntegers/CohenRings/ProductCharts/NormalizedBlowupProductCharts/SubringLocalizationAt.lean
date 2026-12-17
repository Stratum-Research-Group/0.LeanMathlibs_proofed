import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.NormalizedBlowupLocalizationConditions
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

namespace PullbackDomination

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem le_localizationAt (A : Subalgebra Λ K) (P : Ideal A) : A ≤ localizationAt A P := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem coe_ne_zero_of_not_mem {A : Subalgebra Λ K} {P : Ideal A} {b : A} (hb : b ∉ P) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem mem_localizationAt_iff {A : Subalgebra Λ K} {P : Ideal A} (hp : P.IsPrime) {x : K} :
    x ∈ localizationAt A P ↔ ∃ a b : A, b ∉ P ∧ x = a / b := by
  have h1 : (1 : A) ∉ P := (Ideal.ne_top_iff_one P).1 hp.ne_top
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap r => exact ⟨algebraMap Λ A r, 1, h1, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (le_localizationAt A P a.2) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem isUnitIn_localizationAt_of_not_mem {A : Subalgebra Λ K} {P : Ideal A} {b : A} (hb : b ∉ P) :
    IsUnitIn (localizationAt A P) (b : K) :=
  ⟨le_localizationAt _ P b.2, coe_ne_zero_of_not_mem hb, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩

theorem isLocalization_atPrime_localizationAt {A : Subalgebra Λ K} {P : Ideal A} (hp : P.IsPrime) :
    @IsLocalization.AtPrime A _ (localizationAt A P) _
      (Subalgebra.inclusion (le_localizationAt A P)).toRingHom.toAlgebra P hp := by
  let _ : Algebra A (localizationAt A P) := (Subalgebra.inclusion (le_localizationAt A P)).toRingHom.toAlgebra
  refine ⟨⟨fun y => ?_, fun z => ?_, fun {a b} e => ⟨1, ?_⟩⟩⟩
  · have u := isUnitIn_localizationAt_of_not_mem y.2
    exact IsUnit.of_mul_eq_one ⟨_, u.2.2⟩ (Subtype.ext (mul_inv_cancel₀ u.2.1))
  · obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff hp).1 z.2
    refine ⟨(a, ⟨b, hb⟩), Subtype.ext ?_⟩
    show (z : K) * b = a
    rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)]
  · rw [show a = b from Subtype.ext (congrArg Subtype.val e :)]

theorem isLocalRing_localizationAt {A : Subalgebra Λ K} {P : Ideal A} (hp : P.IsPrime) :
    IsLocalRing (localizationAt A P) := by
  let _ : Algebra A (localizationAt A P) := (Subalgebra.inclusion (le_localizationAt A P)).toRingHom.toAlgebra
  haveI := isLocalization_atPrime_localizationAt hp
  exact IsLocalization.AtPrime.isLocalRing (localizationAt A P) P

end

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K']

theorem span_image_span (ι : K →ₐ[Λ] K') (R : Subalgebra Λ K) (R' : Subalgebra Λ K')
    (hRR : ∀ x ∈ R, ι x ∈ R') (S : Set K) :
    Submodule.span R' (ι '' (Submodule.span R S : Set K)) = Submodule.span R' (ι '' S) := by
  refine le_antisymm (Submodule.span_le.2 ?_)
    (Submodule.span_mono (Set.image_mono Submodule.subset_span))
  rintro _ ⟨x, hx, rfl⟩
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add y w _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | smul r y _ h =>
    show ι ((r : K) * y) ∈ _
    rw [map_mul]
    exact Submodule.smul_mem _ (⟨ι r, hRR _ r.2⟩ : R') h

end

end PullbackDomination
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization

import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.WeightGrading
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LaurentMonomials
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousLogCoordinates
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsHomogeneousLogCoord
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem mem_localizationAt_iff {A : Subalgebra vk.integer K} {q : Ideal A} (hq : q.IsPrime) {x : K} :
    x ∈ localizationAt A q ↔ ∃ a : A, ∃ b : A, b ∉ q ∧ x = a / b := by
  have hb0 : ∀ b : A, b ∉ q → (b : K) ≠ 0 := fun b hb h0 =>
    hb (by rw [show b = 0 from Subtype.ext h0]; exact q.zero_mem)
  have h1 : (1 : A) ∉ q := fun h => hq.ne_top ((Ideal.eq_top_iff_one q).2 h)
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap r => exact ⟨algebraMap vk.integer A r, 1, h1, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, b, hb, rfl⟩ := hx
      obtain ⟨a', b', hb', rfl⟩ := hy
      refine ⟨a * b' + a' * b, b * b', fun h => (hq.mem_or_mem h).elim hb hb', ?_⟩
      have := hb0 b hb
      have := hb0 b' hb'
      push_cast
      field_simp
    | mul x y _ _ hx hy =>
      obtain ⟨a, b, hb, rfl⟩ := hx
      obtain ⟨a', b', hb', rfl⟩ := hy
      refine ⟨a * a', b * b', fun h => (hq.mem_or_mem h).elim hb hb', ?_⟩
      have := hb0 b hb
      have := hb0 b' hb'
      push_cast
      field_simp
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl a.2))
      (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem isUnitIn_localizationAt_iff {A : Subalgebra vk.integer K} {q : Ideal A} (hq : q.IsPrime) (a : A) :
    IsUnitIn (localizationAt A q) (a : K) ↔ a ∉ q := by
  constructor
  · rintro ⟨-, ha0, hinv⟩ haq
    obtain ⟨x, b, hb, hx⟩ := (mem_localizationAt_iff hq).1 hinv
    have hb0 : (b : K) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact q.zero_mem)
    have e : (b : K) = (a : K) * x := by
      rw [eq_div_iff hb0] at hx
      rw [← hx]
      field_simp
    have : b = a * x := Subtype.ext (by push_cast; exact e)
    exact hb (this ▸ q.mul_mem_right x haq)
  · intro ha
    have ha0 : (a : K) ≠ 0 := fun h0 => ha (by rw [show a = 0 from Subtype.ext h0]; exact q.zero_mem)
    exact ⟨Algebra.subset_adjoin (Or.inl a.2), ha0, Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩)⟩

theorem localizationAt_mem_spec {A : Subalgebra vk.integer K} {q : Ideal A} (hq : q.IsPrime) : localizationAt A q ∈ spec A :=
  ⟨q, hq, rfl⟩

theorem le_localizationAt (A : Subalgebra vk.integer K) (q : Ideal A) : A ≤ localizationAt A q :=
  fun x hx => Algebra.subset_adjoin (Or.inl hx)

end

variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'} {E : Subalgebra vk.integer K'}

noncomputable abbrev localizationAtLargestHomogeneousIdeal (ht : Transcendental i.fieldRange μ) (hinv : IsWeightInvariant i μ E) (p : Ideal E) : Subalgebra vk.integer K' :=
  localizationAt E (largestHomogeneousIdealIn i μ E ht hinv p)

section
variable (hb : SpecLocalizationProperties vk) (ht : Transcendental i.fieldRange μ) (hinv : IsWeightInvariant i μ E)
  {R' : Subalgebra vk.integer K'} (hR : R' ∈ spec E) {p : Ideal E} (hp : p.IsPrime)
  (hpU : ∀ a : E, a ∈ p ↔ ¬ IsUnitIn R' (a : K'))
include hp

theorem localizationAtLargestHomogeneousIdeal_mem_spec : localizationAtLargestHomogeneousIdeal ht hinv p ∈ spec E := localizationAt_mem_spec (largestHomogeneousIdealIn_isPrime ht hinv hp)

theorem isUnitIn_localizationAtLargestHomogeneousIdeal_iff (a : E) : IsUnitIn (localizationAtLargestHomogeneousIdeal ht hinv p) (a : K') ↔ a ∉ largestHomogeneousIdealIn i μ E ht hinv p :=
  isUnitIn_localizationAt_iff (largestHomogeneousIdealIn_isPrime ht hinv hp) a

include hb hR hpU in
theorem le_localizationAtLargestHomogeneousIdeal : R' ≤ localizationAtLargestHomogeneousIdeal ht hinv p := by
  intro x hx
  obtain ⟨a, ha, b, hbE, hbU, rfl⟩ := (hb.spec_iff.1 hR).2.2 x hx
  refine (mem_localizationAt_iff (largestHomogeneousIdealIn_isPrime ht hinv hp)).2 ⟨⟨a, ha⟩, ⟨b, hbE⟩, fun h => ?_, rfl⟩
  exact (hpU ⟨b, hbE⟩).1 (largestHomogeneousIdealIn_le ht hinv p h) hbU

include hpU in
theorem isUnitIn_iff_of_isWeightHomogeneous (a : E) (hh : IsWeightHomogeneous i μ (a : K')) : IsUnitIn (localizationAtLargestHomogeneousIdeal ht hinv p) (a : K') ↔ IsUnitIn R' (a : K') := by
  rw [isUnitIn_localizationAtLargestHomogeneousIdeal_iff ht hinv hp]
  constructor
  · intro h
    by_contra h'
    exact h (mem_largestHomogeneousIdealIn ht hinv hh ((hpU a).2 h'))
  · intro h h'
    exact (hpU a).1 (largestHomogeneousIdealIn_le ht hinv p h') h

variable (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (hG : GradedSubalgebraProperties vk)
include hb hR hpU hG htop

theorem mem_span_of_isWeightHomogeneous {S : Set K'} (hS : ∀ f ∈ S, IsWeightHomogeneous i μ f) {x : K'} (hx : IsWeightHomogeneous i μ x)
    (hxs : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (localizationAtLargestHomogeneousIdeal ht hinv p) S) : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R' S := by
  obtain ⟨h, hE, hh, hU, hhx⟩ := hG.denom (G := muGrading i ht htop) (A := E) (R := localizationAtLargestHomogeneousIdeal ht hinv p)
    (muGrading_isHomogeneousSubalgebra i ht htop hinv) (localizationAtLargestHomogeneousIdeal_mem_spec ht hinv hp) (fun f hf => (isHomogeneous_muGrading_iff i ht htop f).2 (hS f hf))
    ((isHomogeneous_muGrading_iff i ht htop x).2 hx) hxs
  have hU' := (isUnitIn_iff_of_isWeightHomogeneous ht hinv hp hpU ⟨h, hE⟩ ((isHomogeneous_muGrading_iff i ht htop h).1 hh)).1 hU
  have hle : E ≤ R' := (hb.spec_iff.1 hR).2.1
  have := mul_mem_span hU'.2.2 (span_mono_subalgebra hle S hhx)
  rwa [← mul_assoc, inv_mul_cancel₀ hU'.2.1, one_mul] at this

theorem mem_of_isWeightHomogeneous_of_mem {x : K'} (hx : IsWeightHomogeneous i μ x) (hxs : x ∈ localizationAtLargestHomogeneousIdeal ht hinv p) : x ∈ R' := by
  have h1 : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (localizationAtLargestHomogeneousIdeal ht hinv p) {1} :=
    (mem_span_singleton_iff _ _ _).2 ⟨x, hxs, (mul_one x).symm⟩
  have := mem_span_of_isWeightHomogeneous hb ht hinv hR hp hpU htop hG (S := {1})
    (fun f hf => by rw [Set.mem_singleton_iff.1 hf]; exact ⟨0, hasWeight_one i⟩) hx h1
  obtain ⟨r, hr, rfl⟩ := (mem_span_singleton_iff _ _ _).1 this
  simpa using hr

theorem isUnitIn_of_isWeightHomogeneous {x : K'} (hx : IsWeightHomogeneous i μ x) (hxU : IsUnitIn (localizationAtLargestHomogeneousIdeal ht hinv p) x) : IsUnitIn R' x := by
  obtain ⟨l, hl⟩ := hx
  exact ⟨mem_of_isWeightHomogeneous_of_mem hb ht hinv hR hp hpU htop hG ⟨l, hl⟩ hxU.1, hxU.2.1,
    mem_of_isWeightHomogeneous_of_mem hb ht hinv hR hp hpU htop hG ⟨-l, hasWeight_inv i hl⟩ hxU.2.2⟩

theorem mem_nonunitsIn_of_isWeightHomogeneous {x : K'} (hx : IsWeightHomogeneous i μ x) (hxR : x ∈ R') (hxU : ¬ IsUnitIn R' x) :
    x ∈ nonunitsIn (localizationAtLargestHomogeneousIdeal ht hinv p) :=
  ⟨le_localizationAtLargestHomogeneousIdeal hb ht hinv hR hp hpU hxR, fun h => hxU (isUnitIn_of_isWeightHomogeneous hb ht hinv hR hp hpU htop hG hx h)⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousLogCoordinates

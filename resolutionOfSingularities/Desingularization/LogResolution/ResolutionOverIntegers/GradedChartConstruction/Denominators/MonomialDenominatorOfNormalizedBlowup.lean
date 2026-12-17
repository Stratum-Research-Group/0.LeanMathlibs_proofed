import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.MonomialDenominators
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.BoundaryIdealPullback
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

universe u

namespace NormalizationDenominators

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem mem_spanIn_singleton_iff {R : Subalgebra k L} {x a : L} : x ∈ spanIn R {a} ↔ ∃ r ∈ R, x = r * a := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem isUnitIn_of_le {R1 R : Subalgebra k L} (hle : R1 ≤ R) {u : L} (hu : IsUnitIn R1 u) : IsUnitIn R u :=
  ⟨hle hu.1, hu.2.1, hle hu.2.2⟩

theorem mul_mem_boundaryMonoid {π : IdealSheaf k L} {R : Subalgebra k L} {a b : L} (ha : a ∈ boundaryMonoid π R) (hb : b ∈ boundaryMonoid π R) :
    a * b ∈ boundaryMonoid π R := by
  obtain ⟨haR, ha0, hra⟩ := ha
  obtain ⟨hbR, hb0, hrb⟩ := hb
  refine ⟨R.mul_mem haR hbR, mul_ne_zero ha0 hb0, fun f hf => ?_⟩
  obtain ⟨hfR, n, hn⟩ := hra hf
  obtain ⟨-, m, hm⟩ := hrb hf
  obtain ⟨r, hr, er⟩ := mem_spanIn_singleton_iff.1 hn
  obtain ⟨s, hs, es⟩ := mem_spanIn_singleton_iff.1 hm
  refine ⟨hfR, n + m, mem_spanIn_singleton_iff.2 ⟨r * s, R.mul_mem hr hs, ?_⟩⟩
  rw [pow_add, er, es]
  ring

theorem mem_boundaryMonoid_of_isUnitIn {π : IdealSheaf k L} {R : Subalgebra k L} (hπ : π R ⊆ R) {s : L} (hs : IsUnitIn R s) :
    s ∈ boundaryMonoid π R := by
  refine ⟨hs.1, hs.2.1, fun f hf => ⟨hπ hf, 1, mem_spanIn_singleton_iff.2 ⟨f * s⁻¹, R.mul_mem (hπ hf) hs.2.2, ?_⟩⟩⟩
  rw [pow_one, mul_assoc, inv_mul_cancel₀ hs.2.1, mul_one]

theorem mem_boundaryMonoid_of_isUnitIn_div_pow {π : IdealSheaf k L} {R : Subalgebra k L} {j y : L} (m : ℕ) (hj : j ∈ boundaryMonoid π R)
    (hy : y ∈ R) (hy0 : y ≠ 0) (hu : IsUnitIn R (y / j ^ m)) : y ∈ boundaryMonoid π R := by
  obtain ⟨-, hj0, hrj⟩ := hj
  refine ⟨hy, hy0, fun f hf => ?_⟩
  obtain ⟨hfR, n, hn⟩ := hrj hf
  obtain ⟨r, hr, er⟩ := mem_spanIn_singleton_iff.1 hn
  refine ⟨hfR, n * m, mem_spanIn_singleton_iff.2 ⟨r ^ m * (y / j ^ m)⁻¹, R.mul_mem (R.pow_mem hr m) hu.2.2, ?_⟩⟩
  have hjm : j ^ m ≠ 0 := pow_ne_zero m hj0
  rw [pow_mul, er, mul_pow, inv_div]
  field_simp

theorem div_mem_fractionsWithDenominatorIn {A : Subalgebra k L} {M : Set L} (hM : ∀ a ∈ M, ∀ b ∈ M, a * b ∈ M)
    (hM0 : ∀ a ∈ M, a ≠ 0) {x y : L} (hx : x ∈ fractionsWithDenominatorIn (A : Set L) M) (hy : y ∈ fractionsWithDenominatorIn (A : Set L) M)
    (hyM : y ∈ M) : x / y ∈ fractionsWithDenominatorIn (A : Set L) M := by
  obtain ⟨a', ha', s', hs', hs'M, rfl⟩ := hx
  obtain ⟨a, ha, s, hs, hsM, rfl⟩ := hy
  have hs0 := hM0 s hsM
  have hs'0 := hM0 s' hs'M
  have haM : a ∈ M := by
    have := hM _ hyM _ hsM
    rwa [div_mul_cancel₀ a hs0] at this
  have ha0 := hM0 a haM
  refine ⟨a' * s, A.mul_mem ha' hs, s' * a, A.mul_mem hs' ha, hM _ hs'M _ haM, ?_⟩
  field_simp

theorem mem_normalization_of_mem {B : Subalgebra k L} {x : L} (hx : x ∈ B) : x ∈ normalization B :=
  Algebra.subset_adjoin (show IsIntegral B x from isIntegral_algebraMap (R := B) (x := (⟨_, hx⟩ : B)))

theorem le_and_div_mem_of_mem_spec_normalization {T R1 : Subalgebra k L} {J : Set L} {j : L}
    (h : R1 ∈ spec (normalization (Algebra.adjoin k ((T : Set L) ∪ (fun f => f / j) '' J)))) :
    T ≤ R1 ∧ ∀ f ∈ J, f / j ∈ R1 :=
  ⟨fun _ hx => TrivialSeminorm.le_of_mem_spec h (mem_normalization_of_mem (Algebra.subset_adjoin (Or.inl hx))),
   fun f hf => TrivialSeminorm.le_of_mem_spec h (mem_normalization_of_mem (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))⟩

theorem isLocalSubalgebra_of_mem_spec {A R : Subalgebra k L} (h : R ∈ spec A) : IsLocalSubalgebra k R := by
  obtain ⟨q, hq, rfl⟩ := h
  exact fun x hx y hy hu => TrivialSeminorm.isUnitIn_or_of_isUnitIn_add hq hx hy hu

end

variable {k : Type u} [CommRing k]

theorem subset_of_mem_spec_normalizedBlowup (hN : NormalizedBlowupDenominator k) {L : Type u} [Field L] [Algebra k L] {T R1 R : Subalgebra k L} {J : Set L} {j : L}
    {π : IdealSheaf k L} {D : Set L} (hT : IsIntegrallyClosedIn k T) (hj : j ∈ J) (hj0 : j ≠ 0) (hJT : J ⊆ T)
    (hR1 : R1 ∈ spec (normalization (Algebra.adjoin k ((T : Set L) ∪ (fun f => f / j) '' J))))
    (hle : R1 ≤ R) (hjM : j ∈ boundaryMonoid π R) (hTD : (T : Set L) ⊆ D)
    (hdiv : ∀ x ∈ D, ∀ y ∈ D, y ∈ boundaryMonoid π R → x / y ∈ D) : (R1 : Set L) ⊆ D := by
  intro h hh
  obtain ⟨x, hx, y, hy, m, hy0, rfl, hu⟩ := hN L T R1 J j hT hj hj0 hJT hR1 h hh
  have hTR1 := (le_and_div_mem_of_mem_spec_normalization hR1).1
  exact hdiv x (hTD hx) y (hTD hy)
    (mem_boundaryMonoid_of_isUnitIn_div_pow m hjM (hle (hTR1 hy)) hy0 (isUnitIn_of_le hle hu))

theorem isIntegrallyClosedIn_of_mem_spec_normalization (hL : IntegrallyClosedLocalization k) (hNo : IntegrallyClosedNormalization k) {L : Type u} [Field L]
    [Algebra k L] {B R : Subalgebra k L} (h : R ∈ spec (normalization B)) : IsIntegrallyClosedIn k R := by
  obtain ⟨q, hq, rfl⟩ := h
  exact hL L _ q hq (hNo L B)

end NormalizationDenominators

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

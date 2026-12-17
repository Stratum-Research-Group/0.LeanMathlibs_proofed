import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LocalizationAtPrimeMembership
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousColonIdeal

open IsLocalRing DirectSum

universe u

section
variable {Λ : Type*} [CommRing Λ] {A : Type*} [CommRing A] [Algebra Λ A] {M : Type*} [AddCommGroup M]
  [DecidableEq M] (𝒜 : M → Submodule Λ A) [GradedAlgebra 𝒜]

theorem exists_homogeneous_mem_not_mem {J : Ideal A} (hJ : J.IsHomogeneous 𝒜) (P : Ideal A) {s : A} (hs : s ∈ J)
    (hsP : s ∉ P) : ∃ (d : M) (h : A), h ∈ 𝒜 d ∧ h ∈ J ∧ h ∉ P := by
  classical
  by_contra hcon
  push_neg at hcon
  apply hsP
  rw [← DirectSum.sum_support_decompose 𝒜 s]
  exact P.sum_mem fun l _ => hcon l _ (decompose 𝒜 s l).2 (hJ l hs)

theorem algebraMap_mem_zero (a : Λ) : algebraMap Λ A a ∈ 𝒜 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ a SetLike.GradedOne.one_mem

def colonSpanMapIdeal (I : Ideal Λ) (y : A) : Ideal A where
  carrier := {b | ∀ a ∈ I, b * algebraMap Λ A a ∈ Ideal.span {y}}
  add_mem' := fun {b c} hb hc a ha => by
    rw [add_mul]; exact Ideal.add_mem _ (hb a ha) (hc a ha)
  zero_mem' := fun a _ => by rw [zero_mul]; exact Ideal.zero_mem _
  smul_mem' := fun c b hb a ha => by
    rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ (hb a ha)

theorem mem_colonSpanMapIdeal {I : Ideal Λ} {y b : A} : b ∈ colonSpanMapIdeal I y ↔ ∀ a ∈ I, b * algebraMap Λ A a ∈ Ideal.span {y} :=
  Iff.rfl

theorem colonSpanMapIdeal_isHomogeneous (I : Ideal Λ) {y : A} {dy : M} (hy : y ∈ 𝒜 dy) :
    (colonSpanMapIdeal I y).IsHomogeneous 𝒜 := by
  intro l b hb
  rw [mem_colonSpanMapIdeal] at hb ⊢
  intro a ha
  have hspan : (Ideal.span {y}).IsHomogeneous 𝒜 :=
    Ideal.homogeneous_span 𝒜 {y} (by rintro _ rfl; exact ⟨dy, hy⟩)
  have h1 := hspan l (hb a ha)
  have e := coe_decompose_mul_add_of_right_mem 𝒜 (a := b) (i := l) (algebraMap_mem_zero 𝒜 a)
  rw [add_zero] at e
  rwa [e] at h1

end

section
variable {A : Type*} [CommRing A] (q : Ideal A) [q.IsPrime] {R0 : Type*} [CommRing R0] [Algebra A R0]
  [IsLocalization.AtPrime R0 q]

theorem exists_not_mem_mul_mem_span_of_algebraMap_mem {a y : A} (h : algebraMap A R0 a ∈ Ideal.span {algebraMap A R0 y}) :
    ∃ s ∉ q, s * a ∈ Ideal.span {y} := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h
  obtain ⟨⟨b, u⟩, hbu⟩ := IsLocalization.mk'_surjective q.primeCompl c
  have e : algebraMap A R0 (u * a) = algebraMap A R0 (b * y) := by
    rw [map_mul, map_mul, ← hc, ← hbu, ← IsLocalization.mk'_spec R0 b u]
    ring
  obtain ⟨v, hv⟩ := (IsLocalization.eq_iff_exists q.primeCompl R0).mp e
  refine ⟨v.1 * u.1, fun hm => (Ideal.IsPrime.mem_or_mem ‹_› hm).elim v.2 u.2, ?_⟩
  have : v.1 * u.1 * a = v.1 * b * y := by
    rw [mul_assoc, hv, ← mul_assoc]
  rw [this]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self y)

end

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] {A : Type u} [CommRing A] [Algebra Λ A]
  {M : Type*} [AddCommGroup M] [DecidableEq M] (𝒜 : M → Submodule Λ A) [GradedAlgebra 𝒜]
  (q : Ideal A) [q.IsPrime] (R0 : Type u) [CommRing R0] [Algebra A R0] [IsLocalization.AtPrime R0 q]

theorem exists_homogeneous_not_mem_mul_maximalIdeal_mem_span {y : A} {dy : M} (hy : y ∈ 𝒜 dy)
    (hmax : ∀ a ∈ maximalIdeal Λ, algebraMap A R0 (algebraMap Λ A a) ∈ Ideal.span {algebraMap A R0 y}) :
    ∃ (d1 : M) (h1 : A), h1 ∈ 𝒜 d1 ∧ h1 ∉ q ∧ ∀ a ∈ maximalIdeal Λ, h1 * algebraMap Λ A a ∈ Ideal.span {y} := by
  set K : Ideal A := (maximalIdeal Λ).map (algebraMap Λ A)
  have hKfg : K.FG := Ideal.FG.map (IsNoetherian.noetherian (maximalIdeal Λ)) (algebraMap Λ A)
  have hK : K ≤ (Ideal.span {algebraMap A R0 y}).comap (algebraMap A R0) := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_comap]
    exact hmax a ha
  obtain ⟨s, hsq, hs⟩ := LocalTiltPresentation.exists_forall_mul_mem_of_fg q K (Ideal.span {y}) hKfg (fun e he =>
    exists_not_mem_mul_mem_span_of_algebraMap_mem q (R0 := R0) (hK he))
  have hsJ : s ∈ colonSpanMapIdeal (maximalIdeal Λ) y := fun a ha => hs _ (Ideal.mem_map_of_mem _ ha)
  obtain ⟨d, h, hh, hJ, hq⟩ := exists_homogeneous_mem_not_mem 𝒜 (colonSpanMapIdeal_isHomogeneous 𝒜 _ hy) q hsJ hsq
  exact ⟨d, h, hh, hq, hJ⟩

end

end HomogeneousColonIdeal
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

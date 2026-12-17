import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.IdempotentComponentsModP
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.FiniteType
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
universe u
namespace IdempotentsUnderCoaction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

variable {Λ : Type u} [CommRing Λ] {r N c : ℕ} (f : Fin c → PresentationRing Λ r N) (δ : PresentationRing Λ r N) (p : ℕ) (ε : LocalizedQuotientRing f δ)

theorem idempotentComponentMk_eq_zero_iff (s : LocalizedQuotientRing f δ) :
    idempotentComponentMk f δ p ε s = 0 ↔ s ∈ Ideal.span {((p : ℕ) : LocalizedQuotientRing f δ), 1 - ε} :=
  Ideal.Quotient.eq_zero_iff_mem

theorem idempotentComponentMk_surjective : Function.Surjective (idempotentComponentMk f δ p ε) := Ideal.Quotient.mk_surjective

theorem idempotentComponentMk_self : idempotentComponentMk f δ p ε ε = 1 := by
  have h : idempotentComponentMk f δ p ε (1 - ε) = 0 :=
    (idempotentComponentMk_eq_zero_iff f δ p ε _).2 (Ideal.subset_span (by simp))
  let q := idempotentComponentMk f δ p ε
  have he : q (1 - ε) = q 1 - q ε := map_sub q 1 ε
  rw [h, map_one] at he
  exact (sub_eq_zero.mp he.symm).symm

theorem idempotentComponentMk_eq_zero_iff_mul_mem (hε : ε ^ 2 - ε ∈ Ideal.span {((p : ℕ) : LocalizedQuotientRing f δ)}) (s : LocalizedQuotientRing f δ) :
    idempotentComponentMk f δ p ε s = 0 ↔ ε * s ∈ Ideal.span {((p : ℕ) : LocalizedQuotientRing f δ)} := by
  rw [idempotentComponentMk_eq_zero_iff, Ideal.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩
    have h1 : ε * (a * (p : LocalizedQuotientRing f δ) + b * (1 - ε)) =
        (ε * a) * (p : LocalizedQuotientRing f δ) + (-b) * (ε ^ 2 - ε) := by ring
    rw [h1]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)) (Ideal.mul_mem_left _ _ hε)
  · intro h
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 h
    exact ⟨a, s, by rw [ha]; ring⟩

theorem finiteType_localizedQuotientRing : Algebra.FiniteType Λ (LocalizedQuotientRing f δ) := by
  have h1 : Algebra.FiniteType Λ (PresentationRing Λ r N ⧸ Ideal.span (Set.range f)) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ Λ _) (Ideal.Quotient.mkₐ_surjective Λ _)
  have h2 : Algebra.FiniteType (PresentationRing Λ r N ⧸ Ideal.span (Set.range f)) (LocalizedQuotientRing f δ) :=
    haveI := IsLocalization.Away.finitePresentation (S := LocalizedQuotientRing f δ) (Ideal.Quotient.mk (Ideal.span (Set.range f)) δ)
    inferInstance
  exact Algebra.FiniteType.trans h1 h2

end IdempotentsUnderCoaction

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc

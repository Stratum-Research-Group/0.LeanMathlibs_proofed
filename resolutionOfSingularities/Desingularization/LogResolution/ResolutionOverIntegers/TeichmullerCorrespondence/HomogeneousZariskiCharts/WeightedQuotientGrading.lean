import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading
open MvPolynomial
universe u
variable {Λ : Type u} [CommRing Λ] {ι : Type} {n : ℕ} (w : ι → (Fin n → ℤ)) (I : Ideal (MvPolynomial ι Λ))

noncomputable def weightedQuotientPiece (l : Fin n → ℤ) : Submodule Λ (MvPolynomial ι Λ ⧸ I) :=
  (weightedHomogeneousSubmodule Λ w l).map (Ideal.Quotient.mkₐ Λ I).toLinearMap

theorem mk_mem_weightedQuotientPiece {x : MvPolynomial ι Λ} {l : Fin n → ℤ} (h : IsWeightedHomogeneous w x l) :
    Ideal.Quotient.mk I x ∈ weightedQuotientPiece w I l :=
  ⟨x, h, rfl⟩

theorem one_mem_weightedQuotientPiece : (1 : MvPolynomial ι Λ ⧸ I) ∈ weightedQuotientPiece w I 0 :=
  ⟨1, isWeightedHomogeneous_one Λ w, by simp⟩

theorem mul_mem_weightedQuotientPiece {a b : MvPolynomial ι Λ ⧸ I} {l m : Fin n → ℤ} (ha : a ∈ weightedQuotientPiece w I l) (hb : b ∈ weightedQuotientPiece w I m) :
    a * b ∈ weightedQuotientPiece w I (l + m) := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  exact ⟨x * y, IsWeightedHomogeneous.mul hx hy, by simp⟩

theorem mem_iSup_weightedQuotientPiece (a : MvPolynomial ι Λ ⧸ I) : a ∈ ⨆ l, weightedQuotientPiece w I l := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction x using MvPolynomial.induction_on' with
  | monomial d r => exact Submodule.mem_iSup_of_mem _ (mk_mem_weightedQuotientPiece w I (isWeightedHomogeneous_monomial w d r rfl))
  | add p q hp hq => rw [map_add]; exact add_mem hp hq

theorem isHomogeneous_quotient_of_span_weightedHomogeneous (hG : ∃ G : Set (MvPolynomial ι Λ), I = Ideal.span G ∧
      ∀ x ∈ G, ∃ e, IsWeightedHomogeneous w x e) :
    letI := weightedGradedAlgebra Λ w
    I.IsHomogeneous (weightedHomogeneousSubmodule Λ w) := by
  classical
  let _ := weightedGradedAlgebra Λ w
  obtain ⟨G, rfl, hG⟩ := hG
  exact Ideal.homogeneous_span _ G (fun x hx => by
    obtain ⟨e, he⟩ := hG x hx
    exact ⟨e, he⟩)

theorem eq_zero_of_sum_weightedQuotientPiece_eq_zero (hG : ∃ G : Set (MvPolynomial ι Λ), I = Ideal.span G ∧
      ∀ x ∈ G, ∃ e, IsWeightedHomogeneous w x e)
    (s : Finset (Fin n → ℤ)) (M : Fin n → ℤ) (c : (Fin n → ℤ) → MvPolynomial ι Λ ⧸ I)
    (hc : ∀ l ∈ s, c l ∈ weightedQuotientPiece w I (l + M)) (h0 : ∑ l ∈ s, c l = 0) : ∀ l ∈ s, c l = 0 := by
  classical
  have hc' : ∀ l ∈ s, ∃ f : MvPolynomial ι Λ, IsWeightedHomogeneous w f (l + M) ∧
      Ideal.Quotient.mk I f = c l := fun l hl => by
    obtain ⟨f, hf, hfc⟩ := hc l hl
    exact ⟨f, hf, hfc⟩
  choose! f hf hfc using hc'
  have hsum : ∑ l ∈ s, f l ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum, ← h0]
    exact Finset.sum_congr rfl hfc
  intro l₀ hl₀
  have hcomp := weightedHomogeneousComponent_mem_of_mem Λ w (isHomogeneous_quotient_of_span_weightedHomogeneous w I hG) hsum (l₀ + M)
  rw [map_sum, Finset.sum_eq_single l₀ (fun l hl hne => (hf l hl).weightedHomogeneousComponent_ne _
      (fun h => hne (add_right_cancel h).symm)) (fun h => absurd hl₀ h),
    (hf l₀ hl₀).weightedHomogeneousComponent_same] at hcomp
  rw [← hfc l₀ hl₀, Ideal.Quotient.eq_zero_iff_mem]
  exact hcomp

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionGrading

import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentRetraction
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
open AddMonoidAlgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] {l : ℕ} {κ : Type*} [Field κ]

structure IsGradedEvaluation (Ra : Subalgebra k K') (G : TorusGrading k K' l) (ρ : K' → (Fin l → κˣ) → κ) : Prop where
  add : ∀ a ∈ Ra, ∀ b ∈ Ra, ∀ t, ρ (a + b) t = ρ a t + ρ b t
  mul : ∀ a ∈ Ra, ∀ b ∈ Ra, ∀ t, ρ (a * b) t = ρ a t * ρ b t
  one : ∀ t, ρ 1 t = 1
  hom : ∀ dd : Fin l → ℤ, ∀ a ∈ Ra, a ∈ G.pc dd → ∀ t,
    ρ a t = ρ a 1 * (unitMonomial t (Finsupp.equivFunOnFinite.symm dd) : κ)
  inv : G.IsHomogeneous Ra

variable {Ra : Subalgebra k K'} {G : TorusGrading k K' l} {ρ : K' → (Fin l → κˣ) → κ} (H : IsGradedEvaluation Ra G ρ)
include H

theorem IsGradedEvaluation.map_zero (t : Fin l → κˣ) : ρ 0 t = 0 := by
  have h := H.add 0 Ra.zero_mem 0 Ra.zero_mem t
  rw [add_zero] at h
  calc ρ 0 t = ρ 0 t + ρ 0 t - ρ 0 t := by ring
    _ = 0 := by rw [← h, sub_self]

theorem IsGradedEvaluation.map_neg {a : K'} (ha : a ∈ Ra) (t : Fin l → κˣ) : ρ (-a) t = -ρ a t := by
  have h := H.add a ha (-a) (Ra.neg_mem ha) t
  rw [add_neg_cancel, H.map_zero] at h
  linear_combination -h

omit H in
variable (Ra ρ) in
def gradedCoefficients (H : IsGradedEvaluation Ra G ρ) : GradedCoeffGroups κ l where
  A d := {μ | ∃ a ∈ Ra, ∀ t, ρ a t = μ * (unitMonomial t d : κ)}
  zero d := ⟨0, Ra.zero_mem, fun t => by rw [H.map_zero, zero_mul]⟩
  add d x y := by
    rintro ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    exact ⟨a + b, Ra.add_mem ha hb, fun t => by rw [H.add a ha b hb, hx, hy]; ring⟩
  neg d x := by
    rintro ⟨a, ha, hx⟩
    exact ⟨-a, Ra.neg_mem ha, fun t => by rw [H.map_neg ha, hx]; ring⟩
  mul d e x y := by
    rintro ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    exact ⟨a * b, Ra.mul_mem ha hb, fun t => by rw [H.mul a ha b hb, hx, hy, unitMonomial_add, Units.val_mul]; ring⟩
  one := ⟨1, Ra.one_mem, fun t => by rw [H.one, unitMonomial_zero, Units.val_one, one_mul]⟩

theorem exists_eq_eval_of_coeffsMem_gradedCoefficients {P : LaurentPolynomialRing κ l} (hP : CoeffsMem (gradedCoefficients Ra ρ H) P) : ∃ a ∈ Ra, ∀ t, evalTorusPoint t P = ρ a t := by
  have h : ∀ s : Finset (Fin l →₀ ℤ), ∃ a ∈ Ra, ∀ t, ∑ d ∈ s, evalTorusPoint t (single d (P.coeff d)) = ρ a t := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨0, Ra.zero_mem, fun t => by rw [Finset.sum_empty, H.map_zero]⟩
    | insert d s hd ih =>
      obtain ⟨a, ha, hat⟩ := ih
      obtain ⟨b, hb, hbt⟩ := hP d
      refine ⟨b + a, Ra.add_mem hb ha, fun t => ?_⟩
      rw [Finset.sum_insert hd, hat, H.add b hb a ha, hbt, evalTorusPoint_single]
  obtain ⟨a, ha, hat⟩ := h P.coeff.support
  refine ⟨a, ha, fun t => ?_⟩
  rw [← hat, ← map_sum]
  congr 1
  exact (sum_coeff_single P).symm

theorem exists_coeffsMem_gradedCoefficients_eval_eq {a : K'} (ha : a ∈ Ra) : ∃ P : LaurentPolynomialRing κ l, CoeffsMem (gradedCoefficients Ra ρ H) P ∧ ∀ t, evalTorusPoint t P = ρ a t := by
  have hx := H.inv ha
  have key : ∀ x ∈ ⨆ dd, G.pc dd ⊓ Subalgebra.toSubmodule Ra,
      x ∈ Ra ∧ ∃ P : LaurentPolynomialRing κ l, CoeffsMem (gradedCoefficients Ra ρ H) P ∧ ∀ t, evalTorusPoint t P = ρ x t := by
    intro x hx'
    induction hx' using Submodule.iSup_induction' with
    | mem dd x hx =>
      refine ⟨hx.2, single (Finsupp.equivFunOnFinite.symm dd) (ρ x 1), coeffsMem_single _ ⟨x, hx.2, H.hom dd x hx.2 hx.1⟩,
        fun t => ?_⟩
      rw [evalTorusPoint_single, H.hom dd x hx.2 hx.1 t]
    | zero => exact ⟨Ra.zero_mem, 0, coeffsMem_zero _, fun t => by rw [map_zero, H.map_zero]⟩
    | add x y hx hy ihx ihy =>
      obtain ⟨hxR, P, hP, hPt⟩ := ihx
      obtain ⟨hyR, Q, hQ, hQt⟩ := ihy
      exact ⟨Ra.add_mem hxR hyR, P + Q, coeffsMem_add _ hP hQ, fun t => by rw [map_add, hPt, hQt, H.add x hxR y hyR]⟩
  exact (key a hx).2

theorem exists_eval_eq_monomial_of_forall_exists_ne_zero [IsAlgClosed κ] (f : K') (hcov : ∀ t, ∃ b ∈ Ra, f * b ∈ Ra ∧ ρ b t ≠ 0) :
    ∃ s ∈ Ra, f * s ∈ Ra ∧ ∃ d μ, μ ≠ 0 ∧ ∀ t, ρ s t = μ * (unitMonomial t d : κ) := by
  let C := gradedCoefficients Ra ρ H
  let 𝔞 : Set (LaurentPolynomialRing κ l) := {P | CoeffsMem C P ∧ ∃ s ∈ Ra, f * s ∈ Ra ∧ ∀ t, evalTorusPoint t P = ρ s t}
  obtain ⟨d, μ, hμ, -, s, hs, hfs, hst⟩ := exists_single_mem_of_forall_exists_evalTorusPoint_ne_zero (C := C) 𝔞 (fun a ha => ha.1)
    ⟨coeffsMem_zero C, 0, Ra.zero_mem, by rw [mul_zero]; exact Ra.zero_mem, fun t => by rw [map_zero, H.map_zero]⟩
    (by
      rintro a b ⟨ha, s, hs, hfs, hst⟩ ⟨hb, s', hs', hfs', hst'⟩
      exact ⟨coeffsMem_add C ha hb, s + s', Ra.add_mem hs hs', by rw [mul_add]; exact Ra.add_mem hfs hfs',
        fun t => by rw [map_add, hst, hst', H.add s hs s' hs']⟩)
    (by
      rintro P a hP ⟨ha, s, hs, hfs, hst⟩
      obtain ⟨s₀, hs₀, hs₀t⟩ := exists_eq_eval_of_coeffsMem_gradedCoefficients H hP
      refine ⟨coeffsMem_mul C hP ha, s₀ * s, Ra.mul_mem hs₀ hs, ?_, fun t => ?_⟩
      · rw [mul_left_comm]; exact Ra.mul_mem hs₀ hfs
      · rw [map_mul, hs₀t, hst, H.mul s₀ hs₀ s hs])
    (fun t => by
      obtain ⟨b, hb, hfb, hbt⟩ := hcov t
      obtain ⟨P, hP, hPt⟩ := exists_coeffsMem_gradedCoefficients_eval_eq H hb
      exact ⟨P, ⟨hP, b, hb, hfb, hPt⟩, by rw [hPt]; exact hbt⟩)
  exact ⟨s, hs, hfs, d, μ, hμ, fun t => by rw [← hst, evalTorusPoint_single]⟩

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin

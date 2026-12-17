import Desingularization.CompleteValuedFields.TranslateTotalDegree

namespace Desingularization.NonarchimedeanAnalysis.AdditiveCurves
open Polynomial

variable {κ : Type*} [Field κ]

def IsAdditiveRelation {n : ℕ} (A : AddSubgroup (Fin n → κ)) (χ : Fin n → κ[X]) : Prop :=
  (∀ i, IsAdditive (χ i)) ∧ χ ≠ 0 ∧ ∀ x ∈ A, ∑ i, (χ i).eval (x i) = 0

lemma eq_sum_single_of_map_add {n : ℕ} (F : (Fin n → κ) → κ) (hF : ∀ x y, F (x + y) = F x + F y)
    (x : Fin n → κ) : F x = ∑ i, F (Pi.single i (x i)) := by
  let G : (Fin n → κ) →+ κ := AddMonoidHom.mk' F hF
  have h1 : F x = G x := rfl
  rw [h1]
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]; rfl

theorem exists_isAdditiveRelation_of_eval_eq_zero [Infinite κ] {n : ℕ} (A : AddSubgroup (Fin n → κ))
    (f : MvPolynomial (Fin n) κ) (hf0 : f ≠ 0) (hfA : ∀ x ∈ A, MvPolynomial.eval x f = 0) :
    ∃ χ, IsAdditiveRelation A χ := by
  classical
  have hex : ∃ d, ∃ g : MvPolynomial (Fin n) κ, g ≠ 0 ∧ (∀ x ∈ A, MvPolynomial.eval x g = 0) ∧
      g.totalDegree = d := ⟨_, f, hf0, hfA, rfl⟩
  obtain ⟨g, hg0, hgA, hgd⟩ := Nat.find_spec hex
  set d := Nat.find hex
  have hmin : ∀ h : MvPolynomial (Fin n) κ, (∀ x ∈ A, MvPolynomial.eval x h = 0) →
      h.totalDegree < d → h = 0 := by
    intro h hA hd
    by_contra h0
    exact Nat.find_min hex hd ⟨h, h0, hA, rfl⟩
  have hd1 : 1 ≤ d := by
    by_contra hlt
    have h0 : g.totalDegree = 0 := by omega
    have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
    have h2 := hgA 0 A.zero_mem
    rw [hc] at h2 hg0; simp at h2
    exact hg0 (by rw [h2]; simp)
  have hsd : ∀ b, (translate b g - g).totalDegree < d := fun b => by
    have := totalDegree_translate_sub_le b g; omega
  have step1 : ∀ b ∈ A, ∀ a, MvPolynomial.eval (a + b) g = MvPolynomial.eval a g := by
    intro b hb a
    have h := hmin (translate b g - g) (fun x hx => by
      simp only [map_sub, eval_translate, hgA x hx, hgA _ (A.add_mem hx hb), sub_zero]) (hsd b)
    have h2 := congrArg (MvPolynomial.eval a) h
    simp only [map_sub, eval_translate, map_zero, sub_eq_zero] at h2
    exact h2
  have step2 : ∀ a y, MvPolynomial.eval (y + a) g =
      MvPolynomial.eval y g + MvPolynomial.eval a g := by
    intro a y
    have hdeg : (translate a g - g - MvPolynomial.C (MvPolynomial.eval a g)).totalDegree < d :=
      lt_of_le_of_lt (MvPolynomial.totalDegree_sub_C_le _ _) (hsd a)
    have h := hmin _ (fun x hx => by
      simp only [map_sub, eval_translate, MvPolynomial.eval_C, hgA x hx, add_comm x a, step1 x hx a]
      ring) hdeg
    have h2 := congrArg (MvPolynomial.eval y) h
    simp only [map_sub, eval_translate, MvPolynomial.eval_C, map_zero] at h2
    linear_combination h2
  set F : (Fin n → κ) → κ := fun x => MvPolynomial.eval x g with hFdef
  have hF : ∀ x y, F (x + y) = F x + F y := fun x y => step2 y x
  set χ : Fin n → κ[X] := fun i => MvPolynomial.aeval (fun j => if j = i then X else 0) g
  have hχ : ∀ i t, (χ i).eval t = F (Pi.single i t) := by
    intro i t
    simp only [χ, eval_aeval_polynomial, hFdef]
    have he : (fun j => eval t (if j = i then (X : κ[X]) else 0)) = Pi.single i t := by
      ext j
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simp [hj]
    rw [he]
  refine ⟨χ, fun i a b => ?_, ?_, ?_⟩
  · rw [hχ, hχ, hχ, Pi.single_add, hF]
  · intro h
    apply hg0
    apply MvPolynomial.funext
    intro x
    have hx := eq_sum_single_of_map_add F hF x
    simp only [hFdef] at hx
    rw [hx]
    simp only [map_zero]
    apply Finset.sum_eq_zero
    intro i _
    have := hχ i (x i)
    rw [show χ i = 0 from congrFun h i] at this
    simp only [Polynomial.eval_zero] at this
    exact this.symm
  · intro x hx
    simp only [hχ]
    rw [← eq_sum_single_of_map_add F hF x]
    exact hgA x hx

end Desingularization.NonarchimedeanAnalysis.AdditiveCurves

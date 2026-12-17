import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.Dehomogenization
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GradedFiniteGeneration

lemma exists_finset_span {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [IsNoetherian R M]
    (Gs : Set M) : ∃ G0 : Finset M, ↑G0 ⊆ Gs ∧ Gs ⊆ Submodule.span R (G0 : Set M) := by
  classical
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian (Submodule.span R Gs)
  have : ∀ x ∈ T, ∃ U : Finset M, ↑U ⊆ Gs ∧ x ∈ Submodule.span R (U : Set M) := fun x hx =>
    Submodule.mem_span_finite_of_mem_span (by rw [← hT]; exact Submodule.subset_span hx)
  choose! U hUs hxU using this
  refine ⟨T.biUnion U, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_biUnion] at hx
    obtain ⟨y, hy, hx⟩ := hx
    exact hUs y hy hx
  · intro x hx
    have hx' : x ∈ Submodule.span R (T : Set M) := by rw [hT]; exact Submodule.subset_span hx
    refine Submodule.span_le.mpr ?_ hx'
    intro y hy
    refine Submodule.span_mono ?_ (hxU y hy)
    intro z hz
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨y, hy, hz⟩

variable {κ : Type u} [Field κ]

theorem fg_of_graded {e : ℕ} {F : Type*} [Field F] [Algebra (MvPolynomial (Fin e) κ) F]
    [IsFractionRing (MvPolynomial (Fin e) κ) F] {N : ℕ}
    (Λ : ℕ → (Fin N → F) → Prop) (Δ : MvPolynomial (Fin e) κ) (hΔ : Δ ≠ 0) (C : ℕ)
    (hb : ∀ m y, Λ m y → ∀ a, ∃ q : MvPolynomial (Fin e) κ,
      algebraMap _ F q = algebraMap _ F Δ * y a ∧ q.totalDegree ≤ m + C) :
    ∃ (t : ℕ) (lam : Fin t → Fin N → MvPolynomial (Fin e) κ) (lev : Fin t → ℕ),
      (∀ i, Λ (lev i) (fun a => algebraMap _ F (lam i a) / algebraMap _ F Δ)) ∧
      (∀ i a, (lam i a).totalDegree ≤ lev i + C) ∧
      ∀ m y, Λ m y → ∃ f : Fin t → MvPolynomial (Fin e) κ,
        (∀ i, f i ≠ 0 → (f i).totalDegree + lev i ≤ m) ∧
        ∀ a, y a = ∑ i, algebraMap _ F (f i) * (algebraMap _ F (lam i a) / algebraMap _ F Δ) := by
  classical
  set A := algebraMap (MvPolynomial (Fin e) κ) F with hA
  have hΔF : A Δ ≠ 0 := by
    rw [Ne, ← map_zero A]
    exact fun h => hΔ (IsFractionRing.injective (MvPolynomial (Fin e) κ) F h)
  let Gs : Set (Fin N → MvPolynomial (Option (Fin e)) κ) := {Q | ∃ n y, C ≤ n ∧ Λ (n - C) y ∧
    ∀ a, (Q a).IsHomogeneous n ∧ A (dehomogenize e (Q a)) = A Δ * y a}
  obtain ⟨G0, hG0s, hspan⟩ := exists_finset_span (R := MvPolynomial (Option (Fin e)) κ) Gs
  have hmem : ∀ g : G0, ∃ n y, C ≤ n ∧ Λ (n - C) y ∧
      ∀ a, (g.1 a).IsHomogeneous n ∧ A (dehomogenize e (g.1 a)) = A Δ * y a := fun g => hG0s g.2
  choose nn yy hC hΛ hQ using hmem
  let ee := Fintype.equivFin G0
  refine ⟨Fintype.card G0, fun i a => dehomogenize e ((ee.symm i).1 a), fun i => nn (ee.symm i) - C,
    ?_, ?_, ?_⟩
  · intro i
    have : (fun a => A (dehomogenize e ((ee.symm i).1 a)) / A Δ) = yy (ee.symm i) := by
      funext a; rw [(hQ (ee.symm i) a).2, mul_div_cancel_left₀ _ hΔF]
    rw [this]; exact hΛ _
  · intro i a
    refine (degree_dehomogenize_le e _).trans ?_
    refine ((hQ (ee.symm i) a).1.totalDegree_le).trans ?_
    show nn (ee.symm i) ≤ nn (ee.symm i) - C + C
    have := hC (ee.symm i); omega
  · intro m y hy
    choose q hq hqd using hb m y hy
    have hex : ∀ a, ∃ Q : MvPolynomial (Option (Fin e)) κ, Q.IsHomogeneous (m + C) ∧
        dehomogenize e Q = q a := fun a => exists_homogeneous e (q a) (m + C) (hqd a)
    choose Q hQh hQd using hex
    have hQMemGs : (Q : Fin N → MvPolynomial (Option (Fin e)) κ) ∈ Gs :=
      ⟨m + C, y, by omega, by rwa [Nat.add_sub_cancel], fun a => ⟨hQh a, by rw [hQd a, hq a]⟩⟩
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp (hspan hQMemGs)
    set f : Fin (Fintype.card G0) → MvPolynomial (Fin e) κ := fun i =>
      if nn (ee.symm i) ≤ m + C then
        dehomogenize e (homogeneousComponent (m + C - nn (ee.symm i)) (c (ee.symm i).1)) else 0 with hf
    refine ⟨f, ?_, ?_⟩
    · intro i hi
      simp only [hf] at hi ⊢
      split_ifs at hi ⊢ with h
      · have h1 := (degree_dehomogenize_le e _).trans
          (homogeneousComponent_isHomogeneous (m + C - nn (ee.symm i)) (c (ee.symm i).1)).totalDegree_le
        have := hC (ee.symm i); omega
      · exact absurd rfl hi
    · intro a
      have key : Q a = ∑ g : G0, (if nn g ≤ m + C then
          homogeneousComponent (m + C - nn g) (c g.1) * g.1 a else 0) := by
        rw [← homogeneousComponent_eq_self (hQh a), ← hc, Finset.sum_apply, map_sum,
          ← Finset.sum_coe_sort G0]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, homogeneousComponent_mul _ _ _ _ (hQ g a).1]
      have h2 : A Δ * y a = ∑ i, A (f i) * A (dehomogenize e ((ee.symm i).1 a)) := by
        rw [← hq a, ← hQd a, key, map_sum, map_sum, ← Equiv.sum_comp ee.symm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hf]
        split_ifs with h
        · rw [map_mul, map_mul]
        · simp
      calc y a = (A Δ * y a) / A Δ := by field_simp
        _ = _ := by
          rw [h2, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_div_assoc]

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GradedFiniteGeneration

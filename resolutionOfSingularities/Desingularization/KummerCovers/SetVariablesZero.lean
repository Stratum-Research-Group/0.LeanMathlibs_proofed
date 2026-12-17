import Desingularization.KummerCovers.KummerCoverEtale

open MvPolynomial

universe u

namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

variable {O : Type u} [CommRing O] {ι : Type*}

noncomputable def killVars (S : Set ι) [DecidablePred (· ∈ S)] : MvPolynomial ι O →ₐ[O] MvPolynomial ι O :=
  aeval fun j => if j ∈ S then 0 else X j

theorem sub_killVars_mem_span_X (S : Set ι) [DecidablePred (· ∈ S)] (p : MvPolynomial ι O) :
    p - killVars S p ∈ Ideal.span (X '' S : Set (MvPolynomial ι O)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [killVars]
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]; exact Ideal.add_mem _ hp hq
  | mul_X p j hp =>
    rw [map_mul]
    have hX : X j - killVars S (X j : MvPolynomial ι O) ∈ Ideal.span (X '' S : Set (MvPolynomial ι O)) := by
      by_cases hj : j ∈ S
      · simp only [killVars, aeval_X, hj, if_true, sub_zero]; exact Ideal.subset_span ⟨j, hj, rfl⟩
      · simp [killVars, hj]
    have : p * X j - killVars S p * killVars S (X j) =
        (p - killVars S p) * X j + killVars S p * (X j - killVars S (X j)) := by ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ hX)

theorem killVars_X_of_notMem (S : Set ι) [DecidablePred (· ∈ S)] {j : ι} (hj : j ∉ S) :
    killVars S (X j : MvPolynomial ι O) = X j := by
  simp [killVars, hj]

theorem killVars_mem_adjoin (S : Set ι) [DecidablePred (· ∈ S)] (p : MvPolynomial ι O) :
    killVars S p ∈ Algebra.adjoin O (X '' Sᶜ : Set (MvPolynomial ι O)) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [killVars, aeval_C]; exact Subalgebra.algebraMap_mem _ a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    by_cases hj : j ∈ S
    · simp [killVars, hj]
    · rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.killVars_X_of_notMem S hj]; exact Algebra.subset_adjoin ⟨j, hj, rfl⟩

theorem ker_le_span_vars [IsLocalRing O] {ϖ : O} (hϖ : IsLocalRing.maximalIdeal O = Ideal.span {ϖ})
    (S : Set ι) [DecidablePred (· ∈ S)] (rel : MvPolynomial ι O) (hrel : C ϖ - rel ∈ Ideal.span (X '' S))
    {K : Type*} [CommRing K] (ρ : MvPolynomial ι O →+* K) (hS : ∀ j ∈ S, ρ (X j) = 0)
    (hind : ∀ p : MvPolynomial ι O, ↑p.vars ⊆ Sᶜ → ρ p = 0 → ∀ c, p.coeff c ∈ IsLocalRing.maximalIdeal O) :
    RingHom.ker ρ ≤ Ideal.span (X '' S) ⊔ Ideal.span {rel} := by
  have hker : Ideal.span (X '' S : Set (MvPolynomial ι O)) ≤ RingHom.ker ρ := by
    rw [Ideal.span_le]; rintro _ ⟨j, hj, rfl⟩; exact hS j hj
  intro p hp
  have h1 := Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.sub_killVars_mem_span_X (O := O) S p
  have h2 : ρ (killVars S p) = 0 := by
    have := hker h1
    rw [RingHom.mem_ker, map_sub, RingHom.mem_ker.1 hp, zero_sub, neg_eq_zero] at this
    exact this
  have hvars : ↑(killVars S p).vars ⊆ Sᶜ := by
    have := killVars_mem_adjoin (O := O) S p
    rw [← MvPolynomial.supported_eq_adjoin_X, MvPolynomial.mem_supported] at this
    exact this
  have hcoeff := hind _ hvars h2
  have hmem : killVars S p ∈ Ideal.span {C ϖ} := by
    have : killVars S p ∈ Ideal.map (C : O →+* MvPolynomial ι O) (Ideal.span {ϖ}) := by
      rw [MvPolynomial.mem_map_C_iff]; intro c; rw [← hϖ]; exact hcoeff c
    rwa [Ideal.map_span, Set.image_singleton] at this
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 hmem
  have hp' : p = (p - killVars S p) + q * (C ϖ - rel) + q * rel := by rw [← hq]; ring
  rw [hp']
  refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mem_sup_left h1)
    (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ hrel))) (Ideal.mem_sup_right (Ideal.mul_mem_left _ _
      (Ideal.subset_span rfl)))

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

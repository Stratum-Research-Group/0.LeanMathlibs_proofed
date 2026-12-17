import Desingularization.SemistableReduction.LogChartAlgebra.RatLinearExtension
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.WeightedVertices

variable {r : ℕ}

abbrev closureUnionTranslate (Q : AddSubmonoid (Fin r → ℤ)) (Γ : Set (Fin r → ℤ)) (j : Fin r → ℤ) :
    AddSubmonoid (Fin r → ℤ) :=
  AddSubmonoid.closure ((Q : Set (Fin r → ℤ)) ∪ (fun g => g - j) '' Γ)

lemma mem_closureUnionTranslate_of_mem {Q : AddSubmonoid (Fin r → ℤ)} {Γ : Set (Fin r → ℤ)} {j a : Fin r → ℤ} (ha : a ∈ Q) :
    a ∈ closureUnionTranslate Q Γ j := AddSubmonoid.subset_closure (Or.inl ha)

lemma sub_mem_closureUnionTranslate {Q : AddSubmonoid (Fin r → ℤ)} {Γ : Set (Fin r → ℤ)} {j g : Fin r → ℤ} (hg : g ∈ Γ) :
    g - j ∈ closureUnionTranslate Q Γ j := AddSubmonoid.subset_closure (Or.inr ⟨g, hg, rfl⟩)

lemma mem_saturationAddDifferences_of_mem_closureUnionTranslate {Q : AddSubmonoid (Fin r → ℤ)} {Γ : Set (Fin r → ℤ)} {j a : Fin r → ℤ}
    (ha : a ∈ closureUnionTranslate Q Γ j) : a ∈ saturationAddDifferences Q Γ j := ⟨1, one_pos, by simpa using ha⟩

lemma ratHom_nonneg_of_mem_saturationAddDifferences {Q : AddSubmonoid (Fin r → ℤ)} {Γ : Set (Fin r → ℤ)} {j : Fin r → ℤ}
    (u : (Fin r → ℤ) →+ ℚ) (hQ : ∀ a ∈ Q, 0 ≤ u a) (hΓ : ∀ g ∈ Γ, 0 ≤ u (g - j)) {x : Fin r → ℤ}
    (hx : x ∈ saturationAddDifferences Q Γ j) : 0 ≤ u x := by
  obtain ⟨n, hn, hx⟩ := hx
  have key : ∀ y ∈ closureUnionTranslate Q Γ j, 0 ≤ u y := by
    intro y hy
    induction hy using AddSubmonoid.closure_induction with
    | mem y hy =>
      rcases hy with hy | ⟨g, hg, rfl⟩
      · exact hQ y hy
      · exact hΓ g hg
    | zero => simp
    | add y z _ _ h1 h2 => rw [map_add]; exact add_nonneg h1 h2
  have h := key _ hx
  rw [map_nsmul, nsmul_eq_mul] at h
  have hn' : (0:ℚ) < n := by exact_mod_cast hn
  exact (mul_nonneg_iff_of_pos_left hn').mp h

lemma intHom_nonneg_of_mem_saturationAddDifferences {Q : AddSubmonoid (Fin r → ℤ)} {Γ : Set (Fin r → ℤ)} {j : Fin r → ℤ}
    (u : (Fin r → ℤ) →+ ℤ) (hQ : ∀ a ∈ Q, 0 ≤ u a) (hΓ : ∀ g ∈ Γ, 0 ≤ u (g - j)) {x : Fin r → ℤ}
    (hx : x ∈ saturationAddDifferences Q Γ j) : 0 ≤ u x := by
  have := ratHom_nonneg_of_mem_saturationAddDifferences ((Int.castAddHom ℚ).comp u) (fun a ha => by simpa using hQ a ha)
    (fun g hg => by simpa using hΓ g hg) hx
  simpa using this

lemma exists_add_nsmul_mem_of_mem_closureUnionTranslate {Q : AddSubmonoid (Fin r → ℤ)} {Γ : Set (Fin r → ℤ)} {j : Fin r → ℤ} (hΓQ : Γ ⊆ Q)
    {x : Fin r → ℤ} (hx : x ∈ closureUnionTranslate Q Γ j) : ∃ m : ℕ, x + m • j ∈ Q := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy =>
    rcases hy with hy | ⟨g, hg, rfl⟩
    · exact ⟨0, by simpa using hy⟩
    · exact ⟨1, by simpa using hΓQ hg⟩
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ h1 h2 =>
    obtain ⟨m1, hm1⟩ := h1
    obtain ⟨m2, hm2⟩ := h2
    refine ⟨m1 + m2, ?_⟩
    have : y + z + (m1 + m2) • j = (y + m1 • j) + (z + m2 • j) := by rw [add_smul]; abel
    rw [this]
    exact add_mem hm1 hm2

lemma exists_nsmul_add_nsmul_mem_of_mem_saturationAddDifferences {Q : AddSubmonoid (Fin r → ℤ)} {Γ : Set (Fin r → ℤ)} {j : Fin r → ℤ} (hΓQ : Γ ⊆ Q)
    {x : Fin r → ℤ} (hx : x ∈ saturationAddDifferences Q Γ j) : ∃ n : ℕ, 0 < n ∧ ∃ m : ℕ, n • x + m • j ∈ Q := by
  obtain ⟨n, hn, hx⟩ := hx
  exact ⟨n, hn, exists_add_nsmul_mem_of_mem_closureUnionTranslate hΓQ hx⟩

lemma nsmul_mem_of_isFace {M F : Set (Fin r → ℤ)} (hF : IsFace M F) {a : Fin r → ℤ} (ha : a ∈ F) (n : ℕ) :
    n • a ∈ F := by
  induction n with
  | zero => simpa using hF.2.1
  | succ n ih => rw [succ_nsmul]; exact hF.2.2.1 _ ih _ ha

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.WeightedVertices

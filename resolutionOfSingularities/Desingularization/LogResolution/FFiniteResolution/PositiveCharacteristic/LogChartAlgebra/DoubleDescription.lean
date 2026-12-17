import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.PolyhedralConeDuality
open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.DoubleDescription

abbrev NonnegRat := {c : ℚ // 0 ≤ c}

abbrev RatVector (r : ℕ) := Fin r → ℚ
abbrev LinearFunctional (r : ℕ) := (Fin r → ℚ) →ₗ[ℚ] ℚ

theorem sum_sum_smul_sub_smul_eq {ι κ M : Type*} [AddCommGroup M] [Module ℚ M] (A : Finset ι) (B : Finset κ)
    (a α : ι → ℚ) (b β : κ → ℚ) (u : ι → M) (w : κ → M) :
    ∑ p ∈ A, ∑ q ∈ B, (a p * b q) • (α p • w q - β q • u p)
      = (∑ p ∈ A, a p * α p) • ∑ q ∈ B, b q • w q - (∑ q ∈ B, b q * β q) • ∑ p ∈ A, a p • u p := by
  simp only [smul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [smul_smul, smul_smul]; congr 1; ring
  · rw [Finset.sum_comm, Finset.sum_smul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [smul_smul, smul_smul]; congr 1; ring

noncomputable def coordinateGenerators (r : ℕ) : Finset (RatVector r) := by
  classical exact (Finset.univ.image fun l : Fin r => (Pi.single l 1 : RatVector r)) ∪
    (Finset.univ.image fun l : Fin r => -(Pi.single l 1 : RatVector r))

theorem mem_span_coordinateGenerators (r : ℕ) (x : RatVector r) : x ∈ Submodule.span NonnegRat (coordinateGenerators r : Set (RatVector r)) := by
  classical
  have hx : x = ∑ l, x l • (Pi.single l 1 : RatVector r) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hx]
  refine Submodule.sum_mem _ fun l _ => ?_
  rcases le_total 0 (x l) with h | h
  · have hm : (Pi.single l 1 : RatVector r) ∈ (coordinateGenerators r : Set (RatVector r)) := by simp [coordinateGenerators]
    have := Submodule.smul_mem _ (⟨x l, h⟩ : NonnegRat) (Submodule.subset_span hm)
    simpa using this
  · have hm : -(Pi.single l 1 : RatVector r) ∈ (coordinateGenerators r : Set (RatVector r)) := by simp [coordinateGenerators]
    have := Submodule.smul_mem _ (⟨-x l, by linarith⟩ : NonnegRat) (Submodule.subset_span hm)
    simpa using this

theorem eq_zero_of_nonneg_coordinateGenerators (r : ℕ) (w : LinearFunctional r) (hw : ∀ g ∈ coordinateGenerators r, 0 ≤ w g) : w = 0 := by
  classical
  have h1 : ∀ l, w (Pi.single l 1) = 0 := by
    intro l
    have a := hw _ (by simp [coordinateGenerators] : (Pi.single l 1 : RatVector r) ∈ coordinateGenerators r)
    have b := hw _ (by simp [coordinateGenerators] : -(Pi.single l 1 : RatVector r) ∈ coordinateGenerators r)
    rw [map_neg] at b; linarith
  ext l
  simpa using h1 l

variable {r : ℕ}

theorem smul_mem_span_of_nonneg {s : Set (RatVector r)} {v : RatVector r} (hv : v ∈ s) {t : ℚ} (ht : 0 ≤ t) :
    t • v ∈ Submodule.span NonnegRat s :=
  Submodule.smul_mem _ (⟨t, ht⟩ : NonnegRat) (Submodule.subset_span hv)

def pairCombination (φ : LinearFunctional r) (pq : RatVector r × RatVector r) : RatVector r := φ pq.1 • pq.2 - φ pq.2 • pq.1

theorem pairCombination_apply (φ ψ : LinearFunctional r) (p q : RatVector r) : ψ (pairCombination φ (p, q)) = φ p * ψ q - φ q * ψ p := by
  simp [pairCombination, smul_eq_mul]

noncomputable def doubleDescriptionStep (φ : LinearFunctional r) (G : Finset (RatVector r)) : Finset (RatVector r) := by
  classical exact G.filter (fun g => 0 ≤ φ g) ∪
    ((G.filter fun g => 0 ≤ φ g) ×ˢ (G.filter fun g => ¬ 0 ≤ φ g)).image (pairCombination φ)

theorem mem_doubleDescriptionStep_of_mem_of_nonneg (φ : LinearFunctional r) {G : Finset (RatVector r)} {p : RatVector r} (hp : p ∈ G) (h : 0 ≤ φ p) :
    p ∈ doubleDescriptionStep φ G := by
  classical simp [doubleDescriptionStep, hp, h]

theorem pairCombination_mem_doubleDescriptionStep (φ : LinearFunctional r) {G : Finset (RatVector r)} {p q : RatVector r} (hp : p ∈ G) (h : 0 ≤ φ p)
    (hq : q ∈ G) (h' : ¬ 0 ≤ φ q) : pairCombination φ (p, q) ∈ doubleDescriptionStep φ G := by
  classical
  simp only [doubleDescriptionStep, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_filter]
  exact Or.inr ⟨(p, q), ⟨⟨hp, h⟩, ⟨hq, h'⟩⟩, rfl⟩

theorem of_mem_doubleDescriptionStep (φ : LinearFunctional r) {G : Finset (RatVector r)} {g : RatVector r} (hg : g ∈ doubleDescriptionStep φ G) :
    (g ∈ G ∧ 0 ≤ φ g) ∨ ∃ p ∈ G, ∃ q ∈ G, 0 ≤ φ p ∧ ¬ 0 ≤ φ q ∧ g = pairCombination φ (p, q) := by
  classical
  simp only [doubleDescriptionStep, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_filter] at hg
  rcases hg with h | ⟨⟨p, q⟩, ⟨⟨hp, h1⟩, ⟨hq, h2⟩⟩, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨p, hp, q, hq, h1, h2, rfl⟩

theorem nonneg_of_mem_doubleDescriptionStep (φ : LinearFunctional r) (L : List (LinearFunctional r)) (G : Finset (RatVector r))
    (h : ∀ g ∈ G, ∀ ψ ∈ L, 0 ≤ ψ g) : ∀ g ∈ doubleDescriptionStep φ G, ∀ ψ ∈ φ :: L, 0 ≤ ψ g := by
  intro g hg ψ hψ
  rcases of_mem_doubleDescriptionStep φ hg with ⟨hgG, hφ⟩ | ⟨p, hp, q, hq, h1, h2, rfl⟩
  · rcases List.mem_cons.mp hψ with rfl | hψ
    · exact hφ
    · exact h g hgG ψ hψ
  · rw [pairCombination_apply]
    have h2' : φ q < 0 := not_le.mp h2
    rcases List.mem_cons.mp hψ with rfl | hψ
    · linarith [mul_comm (ψ p) (ψ q)]
    · nlinarith [h q hq ψ hψ, h p hp ψ hψ]

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.DoubleDescription

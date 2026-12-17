import Desingularization.CommutativeAlgebra.FarkasWeylDefs
open scoped BigOperators

namespace Desingularization.CommutativeAlgebraAndCones.RationalCones.DoubleDescription

abbrev NonnegRat := {c : ℚ // 0 ≤ c}

abbrev RatVec (r : ℕ) := Fin r → ℚ
abbrev RatFunctional (r : ℕ) := (Fin r → ℚ) →ₗ[ℚ] ℚ

theorem sum_sum_smul_sub_smul {ι κ M : Type*} [AddCommGroup M] [Module ℚ M] (A : Finset ι) (B : Finset κ)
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

noncomputable def signedBasis (r : ℕ) : Finset (RatVec r) := by
  classical exact (Finset.univ.image fun l : Fin r => (Pi.single l 1 : RatVec r)) ∪
    (Finset.univ.image fun l : Fin r => -(Pi.single l 1 : RatVec r))

theorem mem_span_signedBasis (r : ℕ) (x : RatVec r) : x ∈ Submodule.span NonnegRat (signedBasis r : Set (RatVec r)) := by
  classical
  have hx : x = ∑ l, x l • (Pi.single l 1 : RatVec r) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hx]
  refine Submodule.sum_mem _ fun l _ => ?_
  rcases le_total 0 (x l) with h | h
  · have hm : (Pi.single l 1 : RatVec r) ∈ (signedBasis r : Set (RatVec r)) := by simp [signedBasis]
    have := Submodule.smul_mem _ (⟨x l, h⟩ : NonnegRat) (Submodule.subset_span hm)
    simpa using this
  · have hm : -(Pi.single l 1 : RatVec r) ∈ (signedBasis r : Set (RatVec r)) := by simp [signedBasis]
    have := Submodule.smul_mem _ (⟨-x l, by linarith⟩ : NonnegRat) (Submodule.subset_span hm)
    simpa using this

theorem eq_zero_of_nonneg_signedBasis (r : ℕ) (w : RatFunctional r) (hw : ∀ g ∈ signedBasis r, 0 ≤ w g) : w = 0 := by
  classical
  have h1 : ∀ l, w (Pi.single l 1) = 0 := by
    intro l
    have a := hw _ (by simp [signedBasis] : (Pi.single l 1 : RatVec r) ∈ signedBasis r)
    have b := hw _ (by simp [signedBasis] : -(Pi.single l 1 : RatVec r) ∈ signedBasis r)
    rw [map_neg] at b; linarith
  ext l
  simpa using h1 l

variable {r : ℕ}

theorem smul_mem_span_nonnegRat {s : Set (RatVec r)} {v : RatVec r} (hv : v ∈ s) {t : ℚ} (ht : 0 ≤ t) :
    t • v ∈ Submodule.span NonnegRat s :=
  Submodule.smul_mem _ (⟨t, ht⟩ : NonnegRat) (Submodule.subset_span hv)

def eliminationComb (φ : RatFunctional r) (pq : RatVec r × RatVec r) : RatVec r := φ pq.1 • pq.2 - φ pq.2 • pq.1

theorem eliminationComb_apply (φ ψ : RatFunctional r) (p q : RatVec r) : ψ (eliminationComb φ (p, q)) = φ p * ψ q - φ q * ψ p := by
  simp [eliminationComb, smul_eq_mul]

noncomputable def doubleDescriptionStep (φ : RatFunctional r) (G : Finset (RatVec r)) : Finset (RatVec r) := by
  classical exact G.filter (fun g => 0 ≤ φ g) ∪
    ((G.filter fun g => 0 ≤ φ g) ×ˢ (G.filter fun g => ¬ 0 ≤ φ g)).image (eliminationComb φ)

theorem mem_doubleDescriptionStep_of_mem_of_nonneg (φ : RatFunctional r) {G : Finset (RatVec r)} {p : RatVec r} (hp : p ∈ G) (h : 0 ≤ φ p) :
    p ∈ doubleDescriptionStep φ G := by
  classical simp [doubleDescriptionStep, hp, h]

theorem eliminationComb_mem_doubleDescriptionStep (φ : RatFunctional r) {G : Finset (RatVec r)} {p q : RatVec r} (hp : p ∈ G) (h : 0 ≤ φ p)
    (hq : q ∈ G) (h' : ¬ 0 ≤ φ q) : eliminationComb φ (p, q) ∈ doubleDescriptionStep φ G := by
  classical
  simp only [doubleDescriptionStep, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_filter]
  exact Or.inr ⟨(p, q), ⟨⟨hp, h⟩, ⟨hq, h'⟩⟩, rfl⟩

theorem of_mem_doubleDescriptionStep (φ : RatFunctional r) {G : Finset (RatVec r)} {g : RatVec r} (hg : g ∈ doubleDescriptionStep φ G) :
    (g ∈ G ∧ 0 ≤ φ g) ∨ ∃ p ∈ G, ∃ q ∈ G, 0 ≤ φ p ∧ ¬ 0 ≤ φ q ∧ g = eliminationComb φ (p, q) := by
  classical
  simp only [doubleDescriptionStep, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_filter] at hg
  rcases hg with h | ⟨⟨p, q⟩, ⟨⟨hp, h1⟩, ⟨hq, h2⟩⟩, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨p, hp, q, hq, h1, h2, rfl⟩

theorem nonneg_of_mem_doubleDescriptionStep (φ : RatFunctional r) (L : List (RatFunctional r)) (G : Finset (RatVec r))
    (h : ∀ g ∈ G, ∀ ψ ∈ L, 0 ≤ ψ g) : ∀ g ∈ doubleDescriptionStep φ G, ∀ ψ ∈ φ :: L, 0 ≤ ψ g := by
  intro g hg ψ hψ
  rcases of_mem_doubleDescriptionStep φ hg with ⟨hgG, hφ⟩ | ⟨p, hp, q, hq, h1, h2, rfl⟩
  · rcases List.mem_cons.mp hψ with rfl | hψ
    · exact hφ
    · exact h g hgG ψ hψ
  · rw [eliminationComb_apply]
    have h2' : φ q < 0 := not_le.mp h2
    rcases List.mem_cons.mp hψ with rfl | hψ
    · linarith [mul_comm (ψ p) (ψ q)]
    · nlinarith [h q hq ψ hψ, h p hp ψ hψ]

end Desingularization.CommutativeAlgebraAndCones.RationalCones.DoubleDescription

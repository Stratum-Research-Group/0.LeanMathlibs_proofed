import Desingularization.LogResolution.FFiniteResolution.PBasis.PCombinations
namespace Desingularization.LogResolution.PBasisDegree.PDegree

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Finset

variable (p : ℕ) [hp : Fact p.Prime]

omit hp in
theorem pMonomial_comp {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → R) (I : ι → Fin p) : pMonomial p (φ ∘ t) I = φ (pMonomial p t I) := by
  simp [pMonomial, map_prod, map_pow]

theorem isPBasis_comp_of_injective_of_div_surjective {R E : Type*} [CommRing R] [CharP R p] [Field E] [CharP E p] {ι : Type} [Fintype ι]
    [DecidableEq ι] (t : ι → R) (h : IsPBasis p t) (φ : R →+* E) (hinj : Function.Injective φ)
    (hsurj : ∀ z : E, ∃ a b, φ b ≠ 0 ∧ z = φ a / φ b) : IsPBasis p (φ ∘ t) := by
  rw [isPBasis_iff] at h ⊢
  obtain ⟨hspan, hind⟩ := h
  have himg : ∀ w : R, φ w ∈ pCombinations p (φ ∘ t) := by
    intro w
    obtain ⟨c, rfl⟩ := hspan w
    refine ⟨fun I => φ (c I), ?_⟩
    simp [map_sum, map_mul, map_pow, pMonomial_comp]
  refine ⟨fun z => ?_, fun a ha I => ?_⟩
  · obtain ⟨a, b, hb, rfl⟩ := hsurj z
    have : φ a / φ b = φ (a * b ^ (p - 1)) * ((φ b)⁻¹) ^ p := by
      have hpp : φ b ^ p = φ b ^ (p - 1) * φ b := by
        rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
      rw [map_mul, map_pow, inv_pow, hpp]
      field_simp
    rw [this]
    exact mul_mem_pCombinations p _ (himg _) (pow_mem_pCombinations p _ _)
  · choose g k hk hgk using hsurj
    set D : R := ∏ J, k (a J) with hD
    have hDne : φ D ≠ 0 := by
      rw [hD, map_prod]; exact Finset.prod_ne_zero_iff.2 fun J _ => hk (a J)
    let c : (ι → Fin p) → R := fun J => g (a J) * ∏ L ∈ univ.erase J, k (a L)
    have hc : ∀ J, φ (c J) = a J * φ D := by
      intro J
      simp only [c, hD, map_mul, map_prod]
      rw [← Finset.mul_prod_erase univ (fun L => φ (k (a L))) (mem_univ J)]
      have e2 : a J * φ (k (a J)) = φ (g (a J)) := (eq_div_iff (hk (a J))).1 (hgk (a J))
      rw [← e2]; ring
    have hsum : ∑ J, pMonomial p t J * c J ^ p = 0 := by
      apply hinj
      rw [map_zero, map_sum]
      simp only [map_mul, map_pow, hc, mul_pow, ← pMonomial_comp]
      have : ∑ J, pMonomial p (φ ∘ t) J * (a J ^ p * φ D ^ p) = (∑ J, pMonomial p (φ ∘ t) J * a J ^ p) * φ D ^ p := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun J _ => by ring
      rw [this, ha, zero_mul]
    have h0 := hind c hsum I
    have := hc I
    rw [h0, map_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_right hDne

theorem isPBasis_comp_equiv {R : Type*} [CommRing R] [CharP R p] {ι ι' : Type} [Fintype ι] [DecidableEq ι]
    [Fintype ι'] [DecidableEq ι'] (t : ι → R) (σ : ι' ≃ ι) (h : IsPBasis p t) : IsPBasis p (t ∘ σ) := by
  rw [isPBasis_iff] at h ⊢
  obtain ⟨hspan, hind⟩ := h
  let ε : (ι' → Fin p) ≃ (ι → Fin p) := σ.arrowCongr (Equiv.refl _)
  have hm : ∀ J, pMonomial p (t ∘ σ) J = pMonomial p t (ε J) := by
    intro J
    show ∏ x, t (σ x) ^ (J x : ℕ) = ∏ i, t i ^ ((ε J) i : ℕ)
    exact Fintype.prod_equiv σ _ _ (fun x => by simp [ε])
  refine ⟨fun f => ?_, fun a ha J => ?_⟩
  · obtain ⟨b, rfl⟩ := hspan f
    refine ⟨fun J => b (ε J), ?_⟩
    simp only [hm]
    exact (Fintype.sum_equiv ε _ _ (fun J => rfl)).symm
  · have := hind (fun I => a (ε.symm I)) (by
      rw [← ha]; simp only [hm]
      exact (Fintype.sum_equiv ε.symm _ _ (fun I => by simp)).trans rfl) (ε J)
    simpa using this

end Desingularization.LogResolution.PBasisDegree.PDegree

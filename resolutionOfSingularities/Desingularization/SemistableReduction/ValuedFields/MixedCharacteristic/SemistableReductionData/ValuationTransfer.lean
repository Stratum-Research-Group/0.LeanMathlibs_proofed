import Mathlib
open KaehlerDifferential Finsupp
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTransfer

theorem transfer_of_valuation_eq {R S T X : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommRing T] [AddCommGroup X] [Module T X]
    (ψ : S → T) (g : T → X) (N : AddSubgroup X) (O : Set T) (hψO : ∀ s, ψ s ∈ O) (hN : ∀ c ∈ O, ∀ x ∈ N, c • x ∈ N)
    (h_add : ∀ x y, g (ψ x) + g (ψ y) - g (ψ (x + y)) ∈ N)
    (h_mul : ∀ x y, ψ x • g (ψ y) + ψ y • g (ψ x) - g (ψ (x * y)) ∈ N)
    (h_alg : ∀ r, g (ψ (algebraMap R S r)) ∈ N)
    (h_cmul : ∀ c c' x, ψ (c * c') • g (ψ x) - ψ c • ψ c' • g (ψ x) ∈ N)
    (h_cadd : ∀ c c' x, ψ (c + c') • g (ψ x) - (ψ c • g (ψ x) + ψ c' • g (ψ x)) ∈ N)
    (s c : S) (h : c • D R S s = 0) : ψ c • g (ψ s) ∈ N := by
  let q := QuotientAddGroup.mk' N
  have hq : ∀ x, q x = 0 ↔ x ∈ N := fun x => QuotientAddGroup.eq_zero_iff x
  have hq' : ∀ x y, x - y ∈ N → q x = q y := fun x y hxy => by
    rw [← sub_eq_zero, ← map_sub]; exact (hq _).2 hxy
  let θ : S → S →+ X ⧸ N := fun z => AddMonoidHom.mk' (fun c => q (ψ c • g (ψ z))) (fun c c' => by
    rw [← map_add]; exact hq' _ _ (h_cadd c c' z))
  let Θ : (S →₀ S) →+ X ⧸ N := Finsupp.liftAddHom θ
  have hΘ : ∀ z c, Θ (single z c) = q (ψ c • g (ψ z)) := fun z c => by
    simp only [Θ, Finsupp.liftAddHom_apply_single]; rfl
  have key : ∀ ξ ∈ kerTotal R S, ∀ c : S, Θ (c • ξ) = 0 := by
    intro ξ hξ
    induction hξ using Submodule.span_induction with
    | zero => intro c; simp
    | add x y _ _ hx hy => intro c; rw [smul_add, map_add, hx, hy, add_zero]
    | smul a x _ hx => intro c; rw [smul_smul]; exact hx _
    | mem x hx =>
      intro c
      rcases hx with (⟨⟨x, y⟩, rfl⟩ | ⟨⟨x, y⟩, rfl⟩) | ⟨r, rfl⟩
      · simp only [smul_sub, smul_add, smul_single, smul_eq_mul, mul_one, map_sub, map_add, hΘ]
        rw [← map_add, ← map_sub, hq, ← smul_add, ← smul_sub]
        exact hN _ (hψO c) _ (h_add x y)
      · simp only [smul_sub, smul_add, smul_single, smul_eq_mul, mul_one, map_sub, map_add, hΘ]
        rw [hq' _ _ (h_cmul c x y), hq' _ _ (h_cmul c y x), ← map_add, ← map_sub, hq, ← smul_add, ← smul_sub]
        exact hN _ (hψO c) _ (h_mul x y)
      · simp only [smul_single, smul_eq_mul, mul_one, hΘ]
        rw [hq]
        exact hN _ (hψO c) _ (h_alg r)
  have hmem : single s c ∈ kerTotal R S := by
    rw [← kerTotal_eq, LinearMap.mem_ker, Finsupp.linearCombination_single]; exact h
  have := key _ hmem 1
  rw [one_smul, hΘ, hq] at this
  exact this

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTransfer

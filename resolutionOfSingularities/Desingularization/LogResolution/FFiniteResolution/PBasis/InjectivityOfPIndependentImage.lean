import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

universe u

theorem injectiveOfPIndependentImage {p : ℕ} [hp : Fact p.Prime] : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.InjectiveOfPIndependentImage.{u} p := by
  intro S F _ _ _ _ _ _ ι _ _ t ψ ht hind
  set K : Ideal S := RingHom.ker ψ with hK
  have hKtop : K ≠ ⊤ := by
    intro h
    have : (1 : S) ∈ K := h ▸ Submodule.mem_top
    simp [hK, RingHom.mem_ker] at this
  have hKle : K ≤ K * K := by
    intro a ha
    obtain ⟨c, hc, -⟩ := ht a
    have h0 : ∑ I, pMonomial p (ψ ∘ t) I * (ψ (c I)) ^ p = 0 := by
      have : ψ a = 0 := ha
      rw [hc, map_sum] at this
      simpa [pMonomial, map_prod, map_mul, map_pow] using this
    have hcK : ∀ I, c I ∈ K := fun I => hind (fun J => ψ (c J)) h0 I
    rw [hc]
    refine Ideal.sum_mem _ (fun I _ => Ideal.mul_mem_left _ _ ?_)
    have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.one_le).symm
    rw [hp1, pow_succ]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_of_mem _ (hcK I) _
      (by have := hp.out.two_le; omega)) (hcK I)
  have hbot : K = ⊥ := by
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot K K (IsNoetherian.noetherian K) ?_ ?_
    · simpa [smul_eq_mul] using hKle
    · rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
      exact IsLocalRing.le_maximalIdeal hKtop
  rw [injective_iff_map_eq_zero]
  intro a ha
  have : a ∈ K := ha
  rw [hbot] at this
  simpa using this

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

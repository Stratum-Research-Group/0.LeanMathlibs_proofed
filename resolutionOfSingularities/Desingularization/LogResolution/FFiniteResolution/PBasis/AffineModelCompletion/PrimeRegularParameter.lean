import Desingularization.RegularLocalRing.RegularLocalRingIsDomain

open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.CompletionRegularity

universe u

theorem prime_of_span_eq_maximalIdeal {S : Type u} [CommRing S] [IsRegularLocalRing S] {m : ℕ} (Z : Fin m → S)
    (hspan : Ideal.span (Set.range Z) = IsLocalRing.maximalIdeal S) (hdim : ringKrullDim S = m)
    (k : Fin m) : Prime (Z k) := by
  classical
  set M := maximalIdeal S with hM
  have hZM : ∀ l, Z l ∈ M := fun l => hspan ▸ Ideal.subset_span ⟨l, rfl⟩
  have hsf : M.spanFinrank = m := by
    have h1 := IsRegularLocalRing.spanFinrank_maximalIdeal (R := S)
    rw [hdim] at h1
    exact_mod_cast h1
  have hnot : Z k ∉ M ^ 2 := by
    intro hk
    set T : Finset S := (Finset.univ.erase k).image Z with hT
    have hTle : Ideal.span (T : Set S) ≤ M := by
      rw [Ideal.span_le]
      intro x hx
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
      exact hZM l
    have hle : M ≤ Ideal.span (T : Set S) ⊔ M • M := by
      rw [← hspan, Ideal.span_le]
      rintro _ ⟨l, rfl⟩
      by_cases hl : l = k
      · subst hl
        refine Submodule.mem_sup_right ?_
        rw [hspan, smul_eq_mul, ← pow_two]
        exact hk
      · refine Submodule.mem_sup_left (Ideal.subset_span ?_)
        exact Finset.mem_image.2 ⟨l, Finset.mem_erase.2 ⟨hl, Finset.mem_univ _⟩, rfl⟩
    have hMle : M ≤ Ideal.span (T : Set S) :=
      Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian M)
        (maximalIdeal_le_jacobson _) hle
    have heq : M = Ideal.span (T : Set S) := le_antisymm hMle hTle
    have hc : M.spanFinrank ≤ T.card := by
      rw [heq]; exact Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.spanFinrank_span_finset_le T
    have hTc : T.card ≤ m - 1 := by
      refine le_trans Finset.card_image_le ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (fun h0 => by subst h0; exact k.elim0)
    omega
  have hne : Z k ≠ 0 := by
    intro h0; apply hnot; rw [h0]; exact Ideal.zero_mem _
  have hreg := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isRegularLocalRing_quotient_span_singleton (hZM k) hnot
  have hdom : IsDomain (S ⧸ Ideal.span ({Z k} : Set S)) :=
    Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain _
  have hprime : (Ideal.span ({Z k} : Set S)).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).1 hdom
  exact (Ideal.span_singleton_prime hne).1 hprime

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.CompletionRegularity

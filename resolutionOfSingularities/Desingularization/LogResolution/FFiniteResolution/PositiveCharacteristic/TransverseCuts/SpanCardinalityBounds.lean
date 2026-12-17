import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.RegularLocalRingQuotient
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties
open IsLocalRing
universe u

theorem exists_natCast_eq_of_nonneg_of_le {d : WithBot ℕ∞} {N : ℕ} (h0 : 0 ≤ d) (h : d ≤ N) : ∃ m : ℕ, d = m := by
  induction d using WithBot.recBotCoe with
  | bot => simp at h0
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      exfalso
      have h' : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((N : ℕ∞) : WithBot ℕ∞) := h
      have := WithBot.coe_le_coe.1 h'
      simp at this
    | coe m => exact ⟨m, rfl⟩

section
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {n : ℕ} {z : Fin n → R}

theorem mem_maximalIdeal_of_span_range_eq (hspan : Ideal.span (Set.range z) = maximalIdeal R) (j : Fin n) : z j ∈ maximalIdeal R :=
  hspan ▸ Ideal.subset_span ⟨j, rfl⟩

theorem ncard_image_finset_le (z : Fin n → R) (S : Finset (Fin n)) : (z '' (S : Set (Fin n))).ncard ≤ S.card := by
  calc (z '' (S : Set (Fin n))).ncard ≤ (S : Set (Fin n)).ncard := Set.ncard_image_le S.finite_toSet
    _ = S.card := Set.ncard_coe_finset S

theorem notMem_span_image_of_notMem (hspan : Ideal.span (Set.range z) = maximalIdeal R) (hdim : ringKrullDim R = n)
    (S : Finset (Fin n)) (j : Fin n) (hj : j ∉ S) : z j ∉ Ideal.span (z '' (S : Set (Fin n))) := by
  classical
  intro h
  set E : Set R := z '' ((Finset.univ.erase j : Finset (Fin n)) : Set (Fin n)) with hE
  have hle : maximalIdeal R ≤ Ideal.span E := by
    rw [← hspan, Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    by_cases hl : l = j
    · subst hl
      refine Ideal.span_mono ?_ h
      apply Set.image_mono
      intro x hx
      simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff, true_and]
      rintro rfl; exact hj hx
    · exact Ideal.subset_span ⟨l, by simp [hl], rfl⟩
  have heq : maximalIdeal R = Ideal.span E :=
    le_antisymm hle (by rw [Ideal.span_le]; rintro _ ⟨l, -, rfl⟩; exact mem_maximalIdeal_of_span_range_eq hspan l)
  have h1 := ringKrullDim_le_spanFinrank_maximalIdeal (R := R)
  rw [heq, hdim] at h1
  have h2 : (Ideal.span E).spanFinrank ≤ E.ncard := Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite E)
  have h3 : E.ncard ≤ n - 1 := by
    have := ncard_image_finset_le z (Finset.univ.erase j)
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin] at this
    exact this
  have h4 : n ≤ (Ideal.span E).spanFinrank := by exact_mod_cast h1
  have := j.2
  omega

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.RegularParameterProperties

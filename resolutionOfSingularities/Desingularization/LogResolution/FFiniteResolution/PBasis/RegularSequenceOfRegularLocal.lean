import Desingularization.LogResolution.FFiniteResolution.PBasis.WeaklyRegularSequence
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
open IsLocalRing MvPolynomial

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.WeaklyRegularSequence

section
variable {S : Type*} [CommRing S] [IsRegularLocalRing S] {d : ℕ} (u : Fin d → S)
  (hu : Ideal.span (Set.range u) = maximalIdeal S) (hdim : ringKrullDim S = d)
include hu

theorem span_image_le_maximalIdeal (s : Finset (Fin d)) : Ideal.span (u '' ↑s) ≤ maximalIdeal S := by
  rw [← hu]
  exact Ideal.span_mono (Set.image_subset_range _ _)

include hdim in
theorem isDomain_quotient_span_image_and_not_mem (s : Finset (Fin d)) :
    IsDomain (S ⧸ Ideal.span (u '' ↑s)) ∧ ∀ k ∉ s, u k ∉ Ideal.span (u '' ↑s) := by
  classical
  set K := Ideal.span (u '' ↑s) with hKdef
  have hKm := span_image_le_maximalIdeal u hu s
  have hne : K ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal S).ne_top hKm
  have := Ideal.Quotient.nontrivial_iff.2 hne
  let _ : IsLocalRing (S ⧸ K) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hsK : K.spanFinrank ≤ s.card := by
    have := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.spanFinrank_span_finset_le (s.image u)
    rw [Finset.coe_image] at this
    exact this.trans Finset.card_image_le
  have hdimle : ringKrullDim S ≤ ringKrullDim (S ⧸ K) + K.spanFinrank :=
    ringKrullDim_le_ringKrullDim_quotient_add_spanFinrank K
      (le_trans hKm (IsLocalRing.ringJacobson_eq_maximalIdeal S).ge)
  have hsf : ∀ t : Finset (Fin d), (∀ i ∉ t, u i ∈ K) →
      (maximalIdeal (S ⧸ K)).spanFinrank ≤ t.card := by
    intro t ht
    have hm : maximalIdeal (S ⧸ K) =
        Ideal.span ((t.image (Ideal.Quotient.mk K ∘ u) : Finset _) : Set (S ⧸ K)) := by
      rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk K) Ideal.Quotient.mk_surjective, ← hu,
        Ideal.map_span]
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        by_cases hi : i ∈ t
        · apply Ideal.subset_span
          rw [Finset.coe_image]
          exact ⟨i, hi, rfl⟩
        · rw [Ideal.Quotient.eq_zero_iff_mem.2 (ht i hi)]
          exact zero_mem _
      · apply Ideal.span_mono
        intro z hz
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Function.comp_apply] at hz
        obtain ⟨i, -, rfl⟩ := hz
        exact ⟨u i, ⟨i, rfl⟩, rfl⟩
    rw [hm]
    exact (Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.spanFinrank_span_finset_le _).trans
      Finset.card_image_le
  have hdT : ringKrullDim (S ⧸ K) ≤ (maximalIdeal (S ⧸ K)).spanFinrank :=
    ringKrullDim_le_spanFinrank_maximalIdeal (S ⧸ K)
  set sf := (maximalIdeal (S ⧸ K)).spanFinrank with hsfdef
  obtain ⟨m, hmT⟩ : ∃ m : ℕ, ringKrullDim (S ⧸ K) = ((m : ℕ) : WithBot ℕ∞) := by
    induction h : ringKrullDim (S ⧸ K) using WithBot.recBotCoe with
    | bot =>
      exfalso
      rw [h, hdim, WithBot.bot_add, le_bot_iff] at hdimle
      exact WithBot.natCast_ne_bot d hdimle
    | coe e =>
      induction e using ENat.recTopCoe with
      | top =>
        exfalso
        rw [h] at hdT
        have h2' : (⊤ : ℕ∞) ≤ (sf : ℕ∞) := by exact_mod_cast hdT
        simp at h2'
      | coe m => exact ⟨m, by norm_cast⟩
  rw [hmT, hdim] at hdimle
  rw [hmT] at hdT
  have h1 : d ≤ m + K.spanFinrank := by exact_mod_cast hdimle
  have h2 : m ≤ sf := by exact_mod_cast hdT
  have hcomp : sf ≤ d - s.card := by
    have := hsf sᶜ (fun i hi => Ideal.subset_span ⟨i, by simpa using hi, rfl⟩)
    rwa [Finset.card_compl, Fintype.card_fin] at this
  have hscard : s.card ≤ d := by simpa using Finset.card_le_univ s
  refine ⟨?_, ?_⟩
  · have : IsRegularLocalRing (S ⧸ K) := IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _
      (by rw [hmT]; exact_mod_cast (by omega : sf ≤ m))
    exact Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain (S ⧸ K)
  · intro k hk hkK
    have hkc : k ∈ sᶜ := Finset.mem_compl.2 hk
    have := hsf (sᶜ.erase k) (fun i hi => by
      by_cases hik : i = k
      · exact hik ▸ hkK
      · exact Ideal.subset_span ⟨i, by simpa [hik] using hi, rfl⟩)
    rw [Finset.card_erase_of_mem hkc, Finset.card_compl, Fintype.card_fin] at this
    have : 1 ≤ d - s.card := by
      have := Finset.card_pos.2 ⟨k, hkc⟩
      rw [Finset.card_compl, Fintype.card_fin] at this
      omega
    omega

include hdim in
theorem isWeaklyRegularSequence_of_isRegular : IsWeaklyRegularSequence u := by
  classical
  intro k y hy
  set s : Finset (Fin d) := Finset.univ.filter (· < k)
  have hs : u '' {i | i < k} = u '' ↑s := by
    congr 1
    ext i
    simp [s]
  rw [hs] at hy ⊢
  obtain ⟨hdom, hnot⟩ := isDomain_quotient_span_image_and_not_mem u hu hdim s
  have hk : k ∉ s := by simp [s]
  have h0 : Ideal.Quotient.mk (Ideal.span (u '' ↑s)) (u k) *
      Ideal.Quotient.mk (Ideal.span (u '' ↑s)) y = 0 := by
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact hy
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd (Ideal.Quotient.eq_zero_iff_mem.1 h) (hnot k hk)
  · exact Ideal.Quotient.eq_zero_iff_mem.1 h

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.WeaklyRegularSequence

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

universe u

theorem regularLocalFormCoeffMemMaximalIdeal : RegularLocalFormCoeffMemMaximalIdeal.{u} := by
  intro S _ _ d u hu hdim j G hG hev α
  have hrs := WeaklyRegularSequence.isWeaklyRegularSequence_of_isRegular u hu hdim
  have h := WeaklyRegularSequence.mem_map_C_of_isHomogeneous_of_eval_mem_span_pow_succ d u hrs j G hG (by rw [hu]; exact hev)
  rw [mem_map_C_iff, hu] at h
  exact h α

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

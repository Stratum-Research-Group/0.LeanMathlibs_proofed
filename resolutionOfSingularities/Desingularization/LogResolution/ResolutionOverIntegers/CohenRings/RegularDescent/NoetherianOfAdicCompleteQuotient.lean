import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.RelativeFrobenius
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Noetherian.Defs

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace CompletedCoordinateChart

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement

theorem mem_span_of_forall_eq_sum_add_mul {S : Type*} [CommRing S] (q : S) (hc : IsAdicComplete (Ideal.span {q}) S) (Y : Finset S)
    (T : Set S) (hstep : ∀ x ∈ T, ∃ c : S → S, ∃ x' ∈ T, x = ∑ g ∈ Y, c g * g + q * x') :
    ∀ x ∈ T, x ∈ Ideal.span (↑Y : Set S) := by
  intro x0 hx0
  choose! c x' hx'T hx' using hstep
  have hseqT : ∀ j, x'^[j] x0 ∈ T := by
    intro j
    induction j with
    | zero => simpa using hx0
    | succ j ih => rw [Function.iterate_succ_apply']; exact hx'T _ ih
  let A : S → ℕ → S := fun g K => ∑ j ∈ Finset.range K, q ^ j * c (x'^[j] x0) g
  have hA : ∀ g K, A g (K + 1) = A g K + q ^ K * c (x'^[K] x0) g := fun g K => Finset.sum_range_succ _ _
  have hid : ∀ K, x0 = ∑ g ∈ Y, A g K * g + q ^ K * x'^[K] x0 := by
    intro K
    induction K with
    | zero => simp [A]
    | succ K ih =>
      rw [Function.iterate_succ_apply']
      set z := x'^[K] x0 with hz
      have h1 : z = ∑ g ∈ Y, c z g * g + q * x' z := hx' z (hseqT K)
      calc x0 = ∑ g ∈ Y, A g K * g + q ^ K * z := ih
        _ = ∑ g ∈ Y, A g K * g + q ^ K * (∑ g ∈ Y, c z g * g + q * x' z) := by rw [← h1]
        _ = ∑ g ∈ Y, A g (K + 1) * g + q ^ (K + 1) * x' z := by
          simp only [hA, add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum, pow_succ, mul_assoc]
          ring
  have hcauchy : ∀ g, ∀ {m n : ℕ}, m ≤ n →
      A g m ≡ A g n [SMOD (Ideal.span {q} ^ m • ⊤ : Submodule S S)] := by
    intro g m n hmn
    rw [smodEq_pow_smul_top_iff_sub_mem]
    have hs := Finset.sum_range_add_sum_Ico (fun j => q ^ j * c (x'^[j] x0) g) hmn
    have e : A g m - A g n = -∑ j ∈ Finset.Ico m n, q ^ j * c (x'^[j] x0) g := by
      simp only [A]; rw [← hs]; ring
    rw [e, neg_mem_iff]
    refine Ideal.sum_mem _ fun j hj => ?_
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact Dvd.dvd.mul_right (pow_dvd_pow q (Finset.mem_Ico.1 hj).1) _
  have hL : ∀ g, ∃ L : S, ∀ n, A g n ≡ L [SMOD (Ideal.span {q} ^ n • ⊤ : Submodule S S)] :=
    fun g => hc.toIsPrecomplete.prec (hcauchy g)
  choose L hL using hL
  have h0 : x0 - ∑ g ∈ Y, L g * g = 0 := by
    refine hc.toIsHausdorff.haus _ fun n => ?_
    rw [smodEq_pow_smul_top_iff_sub_mem, sub_zero]
    have e : x0 - ∑ g ∈ Y, L g * g = ∑ g ∈ Y, (A g n - L g) * g + q ^ n * x'^[n] x0 := by
      conv_lhs => rw [hid n]
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.sum_mem _ fun g _ => Ideal.mul_mem_right _ _ ?_) ?_
    · have := hL g n
      rwa [smodEq_pow_smul_top_iff_sub_mem] at this
    · rw [Ideal.span_singleton_pow]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  rw [sub_eq_zero.1 h0]
  exact Ideal.sum_mem _ fun g hg => Ideal.mul_mem_left _ _ (Ideal.subset_span hg)

theorem isNoetherianRing_of_isAdicComplete_of_quotient {S' : Type*} [CommRing S'] (q : S') (hc : IsAdicComplete (Ideal.span {q}) S')
    (hN : IsNoetherianRing (S' ⧸ Ideal.span {q})) : IsNoetherianRing S' := by
  classical
  refine ⟨fun J => ?_⟩
  let K : ℕ → Ideal S' := fun n => J.colon {q ^ n}
  have hK : ∀ n y, y ∈ K n ↔ y * q ^ n ∈ J := fun n y => by
    simp only [K, Submodule.mem_colon_singleton, smul_eq_mul]
  have hKmono : Monotone K := by
    intro m n hmn y hy
    rw [hK] at hy ⊢
    have : y * q ^ n = y * q ^ m * q ^ (n - m) := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hmn]
    rw [this]; exact Ideal.mul_mem_right _ J hy
  let M : ℕ →o Ideal (S' ⧸ Ideal.span {q}) :=
    ⟨fun n => (K n).map (Ideal.Quotient.mk _), fun m n h => Ideal.map_mono (hKmono h)⟩
  obtain ⟨N, hN'⟩ := monotone_stabilizes_iff_noetherian.mpr hN M
  have hY : ∀ n, ∃ Y : Finset S', (↑Y : Set S') ⊆ K n ∧
      (Ideal.span (↑Y : Set S')).map (Ideal.Quotient.mk (Ideal.span {q})) = M n := by
    intro n
    obtain ⟨F, hF⟩ := IsNoetherian.noetherian (M n)
    have : ∀ f ∈ F, ∃ y ∈ K n, Ideal.Quotient.mk (Ideal.span {q}) y = f := by
      intro f hf
      have hfM : f ∈ M n := by rw [← hF]; exact Submodule.subset_span hf
      exact (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hfM
    choose! l hl1 hl2 using this
    refine ⟨F.image l, ?_, ?_⟩
    · intro y hy
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hy
      obtain ⟨f, hf, rfl⟩ := hy
      exact hl1 f hf
    · rw [Ideal.map_span, ← hF]
      show Ideal.span _ = Submodule.span _ _
      congr 1
      ext f
      simp only [Finset.coe_image, Set.image_image, Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨f', hf', rfl⟩; rw [hl2 f' hf']; exact hf'
      · intro hf; exact ⟨f, hf, hl2 f hf⟩
  choose Y hYK hYM using hY
  have hdec : ∀ n n', M n ≤ M n' → n' ≤ n → ∀ x ∈ K n, ∃ c : S' → S', ∃ x', x' ∈ K (n + 1) ∧
      x = ∑ g ∈ Y n', c g * g + q * x' := by
    intro n n' hM hn x hx
    have hmk : Ideal.Quotient.mk (Ideal.span {q}) x ∈ (Ideal.span (↑(Y n') : Set S')).map (Ideal.Quotient.mk _) := by
      rw [hYM n']; exact hM (Ideal.mem_map_of_mem _ hx)
    obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hmk
    obtain ⟨c, -, hc⟩ := (Submodule.mem_span_finset).1 hy
    have hxy : x - y ∈ Ideal.span {q} := Ideal.Quotient.eq.1 hyx.symm
    obtain ⟨x', hx'⟩ := Ideal.mem_span_singleton'.1 hxy
    have hyK : y ∈ K n := hKmono hn ((Ideal.span_le.2 (hYK n')) hy)
    refine ⟨c, x', ?_, ?_⟩
    · rw [hK] at hx hyK ⊢
      have e : x' * q ^ (n + 1) = x * q ^ n - y * q ^ n := by
        linear_combination (q ^ n) * hx'
      rw [e]; exact J.sub_mem hx hyK
    · have hc' : ∑ g ∈ Y n', c g * g = y := by simpa [smul_eq_mul] using hc
      rw [hc']
      linear_combination -hx'
  have htail := mem_span_of_forall_eq_sum_add_mul q hc (Y N) {x | ∃ k, N ≤ k ∧ x ∈ K k} (by
    rintro x ⟨k, hk, hx⟩
    obtain ⟨c, x', hx', h⟩ := hdec k N (le_of_eq (hN' k hk).symm) hk x hx
    exact ⟨c, x', ⟨k + 1, by omega, hx'⟩, h⟩)
  let G : Finset S' := (Finset.range (N + 1)).biUnion (fun j => (Y j).image (fun y => q ^ j * y))
  have hGmem : ∀ j ≤ N, ∀ g ∈ Y j, q ^ j * g ∈ Ideal.span (↑G : Set S') := by
    intro j hj g hg
    refine Ideal.subset_span ?_
    simp only [G, Finset.coe_biUnion, Finset.coe_image, Finset.coe_range, Set.mem_iUnion, Set.mem_image,
      Set.mem_Iio, Finset.mem_coe]
    exact ⟨j, by omega, g, hg, rfl⟩
  have hsumG : ∀ j ≤ N, ∀ c : S' → S', q ^ j * ∑ g ∈ Y j, c g * g ∈ Ideal.span (↑G : Set S') := by
    intro j hj c
    rw [Finset.mul_sum]
    refine Ideal.sum_mem _ fun g hg => ?_
    rw [mul_left_comm]
    exact Ideal.mul_mem_left _ _ (hGmem j hj g hg)
  have hdown : ∀ i, i ≤ N → ∀ x ∈ K (N - i), q ^ (N - i) * x ∈ Ideal.span (↑G : Set S') := by
    intro i
    induction i with
    | zero =>
      intro _ x hx
      have hx' := htail x ⟨N, le_refl _, by simpa using hx⟩
      obtain ⟨c, -, hc⟩ := (Submodule.mem_span_finset).1 hx'
      have hc' : ∑ g ∈ Y N, c g * g = x := by simpa [smul_eq_mul] using hc
      rw [Nat.sub_zero, ← hc']
      exact hsumG N le_rfl c
    | succ i ih =>
      intro hi x hx
      obtain ⟨c, x', hx', h⟩ := hdec (N - (i + 1)) (N - (i + 1)) le_rfl le_rfl x hx
      have e1 : N - (i + 1) + 1 = N - i := by omega
      rw [e1] at hx'
      have e2 : q ^ (N - (i + 1)) * x =
          q ^ (N - (i + 1)) * ∑ g ∈ Y (N - (i + 1)), c g * g + q ^ (N - i) * x' := by
        rw [h, ← e1, pow_succ]; ring
      rw [e2]
      exact Ideal.add_mem _ (hsumG _ (by omega) c) (ih (by omega) x' hx')
  have hGJ : Ideal.span (↑G : Set S') ≤ J := by
    rw [Ideal.span_le]
    intro z hz
    simp only [G, Finset.coe_biUnion, Finset.coe_image, Finset.coe_range, Set.mem_iUnion, Set.mem_image,
      Set.mem_Iio, Finset.mem_coe] at hz
    obtain ⟨j, _, g, hg, rfl⟩ := hz
    have := (hK j g).1 (hYK j hg)
    rwa [mul_comm] at this
  refine ⟨G, le_antisymm hGJ fun x hx => ?_⟩
  have := hdown N le_rfl x (by rw [Nat.sub_self, hK, pow_zero, mul_one]; exact hx)
  simpa using this

end CompletedCoordinateChart
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

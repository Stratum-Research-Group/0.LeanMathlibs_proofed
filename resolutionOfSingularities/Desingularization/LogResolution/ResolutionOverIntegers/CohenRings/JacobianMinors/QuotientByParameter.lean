import Desingularization.LogResolution.FunctionFieldModels.RegularIsNormal
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.NormalizedBlowupCharts.RegularLocalRingQuotient
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.ChartRegularity
open IsLocalRing
universe u

theorem quotient_span_singleton_isRegularLocalRing {Q : Type u} [CommRing Q] [IsRegularLocalRing Q] {ι : Type*} [DecidableEq ι] (z : ι → Q)
    (W : Finset ι) (hm : maximalIdeal Q = Ideal.span (z '' W)) (hc : (maximalIdeal Q).spanFinrank = W.card)
    {i : ι} (hi : i ∈ W) :
    z i ∈ maximalIdeal Q ∧ z i ∉ maximalIdeal Q ^ 2 ∧ ∃ _ : IsRegularLocalRing (Q ⧸ Ideal.span {z i}),
      maximalIdeal (Q ⧸ Ideal.span {z i}) = Ideal.span ((Ideal.Quotient.mk _ ∘ z) '' (W.erase i)) ∧
      (maximalIdeal (Q ⧸ Ideal.span {z i})).spanFinrank = (W.erase i).card := by
  have hWi : (z '' (W : Set ι)) = insert (z i) (z '' ((W.erase i : Finset ι) : Set ι)) := by
    rw [← Set.image_insert_eq, Finset.coe_erase, Set.insert_sdiff_singleton, Set.insert_eq_of_mem (by simpa using hi)]
  have hzm : z i ∈ maximalIdeal Q := by rw [hm]; exact Ideal.subset_span ⟨i, by simpa using hi, rfl⟩
  have hsq : z i ∉ maximalIdeal Q ^ 2 := by
    intro hx2
    set L : Ideal Q := Ideal.span (z '' ((W.erase i : Finset ι) : Set ι))
    have he : maximalIdeal Q = L ⊔ Ideal.span {z i} := by rw [hm, hWi, Ideal.span_insert, sup_comm]
    have hle : maximalIdeal Q ≤ L := by
      refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal Q) (IsNoetherian.noetherian _)
        (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]) ?_
      conv_lhs => rw [he]
      refine sup_le_sup_left ?_ _
      rw [Ideal.span_le, Set.singleton_subset_iff, smul_eq_mul, ← pow_two]; exact hx2
    have hLm : L ≤ maximalIdeal Q := by rw [he]; exact le_sup_left
    have heq : maximalIdeal Q = L := le_antisymm hle hLm
    have h1 : (maximalIdeal Q).spanFinrank ≤ (W.erase i).card := by
      rw [heq]
      refine le_trans (Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)) ?_
      exact le_trans (Set.ncard_image_le (Finset.finite_toSet _)) (by rw [Set.ncard_coe_finset])
    rw [hc, Finset.card_erase_of_mem hi] at h1
    have : 0 < W.card := Finset.card_pos.2 ⟨i, hi⟩
    omega
  have hreg : IsRegularLocalRing (Q ⧸ Ideal.span {z i}) :=
    Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isRegularLocalRing_quotient_span_singleton hzm hsq
  have hmq : maximalIdeal (Q ⧸ Ideal.span {z i}) = Ideal.span ((Ideal.Quotient.mk _ ∘ z) '' (W.erase i)) := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.NodeChartRegularity.maximalIdeal_quotient_eq_map, hm, Ideal.map_span, hWi, Set.image_insert_eq, Ideal.Quotient.mk_singleton_self,
      Ideal.span_insert, Set.image_comp]
    simp
  refine ⟨hzm, hsq, hreg, hmq, ?_⟩
  have h2 := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.spanFinrank_quotient_eq_and_ringKrullDim_add_one Q hzm hsq
  have h3 : ((maximalIdeal Q).spanFinrank : WithBot ℕ∞) = ringKrullDim Q :=
    (isRegularLocalRing_iff Q).1 inferInstance
  have h4 : (((maximalIdeal (Q ⧸ Ideal.span {z i})).spanFinrank : ℕ) : WithBot ℕ∞) + 1 = ((W.card : ℕ) : WithBot ℕ∞) := by
    rw [h2.1, h2.2, ← h3, hc]
  have h5 : (maximalIdeal (Q ⧸ Ideal.span {z i})).spanFinrank + 1 = W.card := by exact_mod_cast h4
  rw [Finset.card_erase_of_mem hi]; omega

theorem mem_span_of_mul_mem_of_maximalIdeal_eq_span {ι : Type*} [DecidableEq ι] : ∀ (n : ℕ) (Q : Type u) [CommRing Q] [IsRegularLocalRing Q] (z : ι → Q)
    (W : Finset ι), maximalIdeal Q = Ideal.span (z '' W) → (maximalIdeal Q).spanFinrank = W.card →
    ∀ W' : Finset ι, W' ⊆ W → W'.card = n → ∀ k ∈ W, k ∉ W' → ∀ c : Q,
      z k * c ∈ Ideal.span (z '' W') → c ∈ Ideal.span (z '' W') := by
  intro n
  induction n with
  | zero =>
    intro Q _ _ z W hm hc W' hW' hn k hk hkW' c hkc
    rw [Finset.card_eq_zero] at hn; subst hn
    simp only [Finset.coe_empty, Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at hkc ⊢
    obtain ⟨-, hsq, -⟩ := quotient_span_singleton_isRegularLocalRing z W hm hc hk
    have hz0 : z k ≠ 0 := fun h => hsq (by rw [h]; exact zero_mem _)
    have := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain Q
    exact (mul_eq_zero.1 hkc).resolve_left hz0
  | succ n ih =>
    intro Q _ _ z W hm hc W' hW' hn k hk hkW' c hkc
    obtain ⟨i, hi⟩ : W'.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨-, -, hreg, hmq, hcq⟩ := quotient_span_singleton_isRegularLocalRing z W hm hc (hW' hi)
    have hW'' : (z '' (W' : Set ι)) = insert (z i) (z '' ((W'.erase i : Finset ι) : Set ι)) := by
      rw [← Set.image_insert_eq, Finset.coe_erase, Set.insert_sdiff_singleton, Set.insert_eq_of_mem (by simpa using hi)]
    have key : ∀ d : Q, d ∈ Ideal.span (z '' W') ↔ Ideal.Quotient.mk (Ideal.span {z i}) d ∈
        Ideal.span ((Ideal.Quotient.mk (Ideal.span {z i}) ∘ z) '' (W'.erase i)) := by
      intro d
      rw [Set.image_comp, ← Ideal.map_span, ← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, hW'', Ideal.span_insert, sup_comm]
    have hki : k ≠ i := fun h => hkW' (h ▸ hi)
    have h := ih (Q ⧸ Ideal.span {z i}) (Ideal.Quotient.mk _ ∘ z) (W.erase i) hmq hcq (W'.erase i)
      (Finset.erase_subset_erase _ hW') (by rw [Finset.card_erase_of_mem hi, hn]; rfl) k
      (Finset.mem_erase.2 ⟨hki, hk⟩) (fun h => hkW' (Finset.mem_of_mem_erase h)) (Ideal.Quotient.mk _ c)
      (by rw [Function.comp_apply, ← map_mul, ← key]; exact hkc)
    exact (key c).2 h

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.ChartRegularity

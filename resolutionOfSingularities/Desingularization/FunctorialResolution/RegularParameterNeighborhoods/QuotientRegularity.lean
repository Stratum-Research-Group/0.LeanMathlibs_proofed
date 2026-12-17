import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Mathlib
namespace Desingularization.FunctorialResolution.RegularParameterNeighborhoods.QuotientRegularity
open IsLocalRing

section

theorem _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.exists_nat_eq_of_le_of_le_add {a : WithBot ℕ∞} {r m n : ℕ} (h1 : a ≤ (r : WithBot ℕ∞))
    (h2 : (m : WithBot ℕ∞) ≤ a + n) : ∃ d : ℕ, a = d ∧ m ≤ d + n ∧ d ≤ r := by
  induction a using WithBot.recBotCoe with
  | bot => simp at h2
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      exfalso
      have h3 : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((r : ℕ∞) : WithBot ℕ∞) := by exact_mod_cast h1
      have h4 := WithBot.coe_le_coe.mp h3
      simp at h4
    | coe d =>
      refine ⟨d, rfl, ?_, ?_⟩
      · exact_mod_cast h2
      · exact_mod_cast h1

section

variable {L : Type*} [CommRing L] [IsLocalRing L] [IsNoetherianRing L] {m : ℕ} (w : Fin m → L)

theorem _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.parameter_mem_maximalIdeal (hgen : Ideal.span (Set.range w) = maximalIdeal L) (i : Fin m) : w i ∈ maximalIdeal L :=
  hgen ▸ Ideal.subset_span ⟨i, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.isRegularLocalRing_quotient_span_parameters (hgen : Ideal.span (Set.range w) = maximalIdeal L) (hdim : ringKrullDim L = m)
    (T : Finset (Fin m)) : IsRegularLocalRing (L ⧸ Ideal.span (w '' T)) ∧
      ringKrullDim (L ⧸ Ideal.span (w '' T)) = ((m - T.card : ℕ) : WithBot ℕ∞) := by
  classical
  set I := Ideal.span (w '' ↑T) with hIdef
  have hI : I ≤ maximalIdeal L := Ideal.span_le.mpr (by rintro _ ⟨i, -, rfl⟩; exact _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.parameter_mem_maximalIdeal w hgen i)
  have hIt : I ≠ ⊤ := fun h => (maximalIdeal.isMaximal L).ne_top (top_le_iff.mp (h ▸ hI))
  have : Nontrivial (L ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hIt
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hmax : maximalIdeal (L ⧸ I) = Ideal.span ((Ideal.Quotient.mk I ∘ w) '' ↑(Finset.univ \ T)) := by
    have h1 : (maximalIdeal L).map (Ideal.Quotient.mk I) = maximalIdeal (L ⧸ I) := by
      ext x
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      simp [sup_eq_left.mpr hI]
    rw [← h1, ← hgen, Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      by_cases hi : i ∈ T
      · have : Ideal.Quotient.mk I (w i) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, hi, rfl⟩)
        rw [this]
        exact zero_mem _
      · exact Ideal.subset_span ⟨i, by simp [hi], rfl⟩
    · apply Ideal.span_mono
      rintro _ ⟨i, -, rfl⟩
      exact ⟨w i, ⟨i, rfl⟩, rfl⟩
  have hTm : T.card ≤ m := by simpa using Finset.card_le_univ T
  have hr : (maximalIdeal (L ⧸ I)).spanFinrank ≤ m - T.card := by
    rw [hmax, ← Finset.coe_image]
    refine (_root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.spanFinrank_span_finset_le _).trans ?_
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, Fintype.card_fin]
  have hd : ringKrullDim L ≤ ringKrullDim (L ⧸ I) + (Finset.image w T).card := by
    have := ringKrullDim_le_ringKrullDim_quotient_add_card (R := L) (Finset.image w T)
      (by rw [ringJacobson_eq_maximalIdeal, Finset.coe_image]; rintro _ ⟨i, -, rfl⟩; exact _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.parameter_mem_maximalIdeal w hgen i)
    rw [Finset.coe_image] at this
    exact this
  have hd' : (m : WithBot ℕ∞) ≤ ringKrullDim (L ⧸ I) + T.card := by
    rw [← hdim]
    refine hd.trans ?_
    gcongr
    exact_mod_cast Finset.card_image_le
  obtain ⟨d, hdd, hmd, hdr⟩ := _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.exists_nat_eq_of_le_of_le_add (ringKrullDim_le_spanFinrank_maximalIdeal (L ⧸ I)) hd'
  have hde : d = m - T.card := by omega
  refine ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ ?_, by rw [hdd, hde]⟩
  rw [hdd]
  exact_mod_cast (show (maximalIdeal (L ⧸ I)).spanFinrank ≤ d by omega)

theorem _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.parameter_not_mem_span_others (hgen : Ideal.span (Set.range w) = maximalIdeal L) (hdim : ringKrullDim L = m)
    (T : Finset (Fin m)) (a : Fin m) (ha : a ∉ T) : w a ∉ Ideal.span (w '' T) := by
  classical
  intro hmem
  have hle : Ideal.span (Set.range w) ≤ Ideal.span (w '' ↑(Finset.univ.erase a)) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    by_cases hi : i = a
    · subst hi
      refine Ideal.span_mono (Set.image_mono ?_) hmem
      intro t ht
      simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and]
      rintro rfl
      exact ha ht
    · exact Ideal.subset_span ⟨i, by simp [hi], rfl⟩
  rw [hgen] at hle
  have h1 := ringKrullDim_le_spanFinrank_maximalIdeal L
  have h2 : (maximalIdeal L).spanFinrank ≤ m - 1 := by
    have : maximalIdeal L = Ideal.span (w '' ↑(Finset.univ.erase a)) :=
      le_antisymm hle (Ideal.span_le.mpr (by rintro _ ⟨i, -, rfl⟩; exact _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.parameter_mem_maximalIdeal w hgen i))
    rw [this, ← Finset.coe_image]
    refine (_root_.Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.spanFinrank_span_finset_le _).trans ?_
    refine Finset.card_image_le.trans ?_
    simp [Finset.card_erase_of_mem]
  rw [hdim] at h1
  have h3 : m ≤ (maximalIdeal L).spanFinrank := by exact_mod_cast h1
  have : 0 < m := Fin.pos a
  omega

end

theorem _root_.Desingularization.FunctorialResolution.RegularParameterNeighborhoods.ringKrullDim_quotient_add_card_le {L : Type*} [CommRing L] {m : ℕ} (w : Fin m → L) (T : Finset (Fin m))
    (hprime : ∀ T' ⊆ T, (Ideal.span (w '' T')).IsPrime)
    (hnot : ∀ T' ⊆ T, ∀ a ∈ T, a ∉ T' → w a ∉ Ideal.span (w '' T')) :
    ringKrullDim (L ⧸ Ideal.span (w '' T)) + T.card ≤ ringKrullDim L := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Set.image_empty, Ideal.span_empty, Finset.card_empty, Nat.cast_zero, add_zero,
      ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot L)]
  | insert a T ha ih =>
    have ih' := ih (fun T' h => hprime T' (h.trans (Finset.subset_insert _ _)))
      (fun T' h b hb hbT' => hnot T' (h.trans (Finset.subset_insert _ _)) b (Finset.mem_insert_of_mem hb) hbT')
    set I := Ideal.span (w '' ↑T) with hIdef
    have : I.IsPrime := hprime T (Finset.subset_insert _ _)
    have hx : Ideal.Quotient.mk I (w a) ∈ nonZeroDivisors (L ⧸ I) := by
      refine mem_nonZeroDivisors_of_ne_zero ?_
      rw [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
      exact hnot T (Finset.subset_insert _ _) a (Finset.mem_insert_self _ _) ha
    have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hx
    have heq : Ideal.span (w '' ↑(insert a T)) = I ⊔ Ideal.span {w a} := by
      rw [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, sup_comm]
    have e : (L ⧸ I) ⧸ Ideal.span {Ideal.Quotient.mk I (w a)} ≃+* L ⧸ Ideal.span (w '' ↑(insert a T)) := by
      have : Ideal.span {Ideal.Quotient.mk I (w a)} = (Ideal.span {w a}).map (Ideal.Quotient.mk I) := by
        rw [Ideal.map_span, Set.image_singleton]
      rw [this, heq]
      exact DoubleQuot.quotQuotEquivQuotSup I (Ideal.span {w a})
    rw [← ringKrullDim_eq_of_ringEquiv e, Finset.card_insert_of_notMem ha]
    calc ringKrullDim ((L ⧸ I) ⧸ Ideal.span {Ideal.Quotient.mk I (w a)}) + ((T.card + 1 : ℕ) : WithBot ℕ∞)
        = (ringKrullDim ((L ⧸ I) ⧸ Ideal.span {Ideal.Quotient.mk I (w a)}) + 1) + T.card := by
          push_cast
          rw [add_assoc, add_comm (T.card : WithBot ℕ∞) 1]
      _ ≤ ringKrullDim (L ⧸ I) + T.card := by gcongr
      _ ≤ ringKrullDim L := ih'

end

end Desingularization.FunctorialResolution.RegularParameterNeighborhoods.QuotientRegularity

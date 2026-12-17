import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.WeightSubspace
open Module Submodule

namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LinearIndependenceModulo

noncomputable section
variable {E : Type*} {Rg : Type*} [Field E] [CommRing Rg] [Algebra E Rg] (p : ℕ) [Fact p.Prime]
  [CharP Rg p] {N : ℕ} (z : Fin N → Rg) (U : Submodule E Rg) (hUF : ∀ x ∈ U, x ^ p ∈ U)

theorem linearIndependent_mod_mono {ι : Type*} (W : Submodule E Rg) {s t : Finset ι} (hst : s ⊆ t) (x : ι → Rg)
    (h : LinearIndependentModuloSubmodule W t x) : LinearIndependentModuloSubmodule W s x := by
  classical
  intro c hc i hi
  have := h (fun j => if j ∈ s then c j else 0) ?_ i (hst hi)
  · simpa [hi] using this
  · rw [← Finset.sum_subset hst (fun j _ hj => by simp [hj])]
    convert hc using 1
    exact Finset.sum_congr rfl fun j hj => by simp [hj]

def valuationFunction (q : generators p z U hUF × ℕ) : Rg := normalizedWeight p z U hUF q.1.1 q.1.2 ^ p ^ q.2

theorem vector_eq_levelElement (q : generators p z U hUF × ℕ) : valuationFunction p z U hUF q = coordinateLinear p z U hUF (q.1.1 + q.2) q.1 := by
  simp [valuationFunction, coordinateLinear]

theorem vector_mem (q : generators p z U hUF × ℕ) : valuationFunction p z U hUF q ∈ upperSubspace p z U (q.1.1 + q.2 + 1) := by
  rw [vector_eq_levelElement]; exact levelElement_mem p z U hUF _ _ (by omega)

theorem linearIndependent_vectors {n : ℕ} (hn : ∀ e, n ≤ e → diagonal (E := E) p z e = diagonal (E := E) p z n)
    (hU0 : U ⊓ linearForms p z (n + 1) = ⊥) : LinearIndependent E (valuationFunction p z U hUF) := by
  classical
  rw [linearIndependent_iff']
  suffices H : ∀ L (s : Finset (generators p z U hUF × ℕ)) (g : generators p z U hUF × ℕ → E),
      (∀ i ∈ s, i.1.1 + i.2 ≤ L) → ∑ i ∈ s, g i • valuationFunction p z U hUF i = 0 → ∀ i ∈ s, g i = 0 by
    intro s g hg i hi
    exact H (s.sup fun i => i.1.1 + i.2) s g (fun i hi => Finset.le_sup (f := fun i => i.1.1 + i.2) hi) hg i hi
  intro L
  induction L with
  | zero =>
    intro s g hs _ i hi
    have h0 := hs i hi
    have := count_eq_zero p z U hUF hU0 (n := n) (e := i.1.1) (by omega)
    have := i.1.2.2
    omega
  | succ L ih =>
    intro s g hs hg
    set st := s.filter fun i => i.1.1 + i.2 = L + 1 with hst
    set sr := s.filter fun i => ¬ (i.1.1 + i.2 = L + 1) with hsr
    have hsum : ∑ i ∈ st, g i • valuationFunction p z U hUF i + ∑ i ∈ sr, g i • valuationFunction p z U hUF i = 0 := by
      rw [hst, hsr, Finset.sum_filter_add_sum_filter_not]; exact hg
    have hrest : ∑ i ∈ sr, g i • valuationFunction p z U hUF i ∈ linearForms (E := E) p z (L + 1) := by
      refine sum_mem fun i hi => smul_mem _ _ ?_
      obtain ⟨his, hne⟩ := Finset.mem_filter.1 hi
      have h1 := (mem_inf.1 (vector_mem p z U hUF i)).2
      exact level_monotone p z (by have := hs i his; omega) h1
    have htop : ∑ i ∈ st, g i • valuationFunction p z U hUF i ∈ linearForms (E := E) p z (L + 1) := by
      have : ∑ i ∈ st, g i • valuationFunction p z U hUF i = -∑ i ∈ sr, g i • valuationFunction p z U hUF i := by
        rw [eq_neg_iff_add_eq_zero]; exact hsum
      rw [this]; exact neg_mem hrest
    let f : generators p z U hUF → generators p z U hUF × ℕ := fun gg => (gg, L + 1 - gg.1)
    have hfinj : Function.Injective f := fun a b h => (Prod.mk.inj h).1
    have hst_sub : st ⊆ (st.image Prod.fst).image f := by
      intro i hi
      obtain ⟨his, hl⟩ := Finset.mem_filter.1 hi
      refine Finset.mem_image.2 ⟨i.1, Finset.mem_image_of_mem _ hi, ?_⟩
      exact Prod.ext rfl (show L + 1 - i.1.1 = i.2 by omega)
    have himg_sub : st.image Prod.fst ⊆ slice p z U hUF (L + 1) := by
      intro gg hgg
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hgg
      exact (mem_levelSet p z U hUF).2 (by have := (Finset.mem_filter.1 hi).2; omega)
    have hlev := linearIndependent_mod_mono _ himg_sub _ (linearIndependent_level p z U hUF hn hU0 (L + 1))
    have htop0 : ∀ i ∈ st, g i = 0 := by
      have hI : LinearIndependentModuloSubmodule (linearForms (E := E) p z (L + 1)) ((st.image Prod.fst).image f) (valuationFunction p z U hUF) := by
        intro c hc i hi
        obtain ⟨gg, hgg, rfl⟩ := Finset.mem_image.1 hi
        apply hlev (fun gg => c (f gg)) _ gg hgg
        rw [Finset.sum_image (fun a _ b _ h => hfinj h)] at hc
        have e : ∑ gg ∈ st.image Prod.fst, c (f gg) • coordinateLinear p z U hUF (L + 1) gg =
            ∑ gg ∈ st.image Prod.fst, c (f gg) • valuationFunction p z U hUF (f gg) := by
          refine Finset.sum_congr rfl fun gg hgg' => ?_
          have : gg.1 ≤ L + 1 := (mem_levelSet p z U hUF).1 (himg_sub hgg')
          rw [vector_eq_levelElement]
          show _ = c (f gg) • coordinateLinear p z U hUF (gg.1 + (L + 1 - gg.1)) gg
          rw [show gg.1 + (L + 1 - gg.1) = L + 1 by omega]
        rw [e]; exact hc
      have := linearIndependent_mod_mono _ hst_sub _ hI
      exact this g htop
    have hrest0 : ∑ i ∈ sr, g i • valuationFunction p z U hUF i = 0 := by
      have h0 : ∑ i ∈ st, g i • valuationFunction p z U hUF i = 0 :=
        Finset.sum_eq_zero (fun i hi => by rw [htop0 i hi, zero_smul])
      rw [h0, zero_add] at hsum; exact hsum
    have hsr0 := ih sr g (fun i hi => by
      obtain ⟨his, hne⟩ := Finset.mem_filter.1 hi; have := hs i his; omega) hrest0
    intro i hi
    by_cases h : i.1.1 + i.2 = L + 1
    · exact htop0 i (Finset.mem_filter.2 ⟨hi, h⟩)
    · exact hsr0 i (Finset.mem_filter.2 ⟨hi, h⟩)

theorem upperSubspace_le_span (e : ℕ) : upperSubspace p z U e ≤ span E (Set.range (valuationFunction p z U hUF)) := by
  induction e with
  | zero => rw [upperSubspace, level_zero, inf_bot_eq]; exact bot_le
  | succ e ih =>
    refine (witness_spec p z U hUF e).2.2.trans (sup_le (sup_le ih ?_) (span_le.2 ?_))
    · refine (frobeniusSpan_mono p ih).trans ?_
      rw [frobeniusSpan_span, span_le]
      rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
      refine subset_span ⟨(q.1, q.2 + 1), ?_⟩
      simp only [valuationFunction]
      rw [← pow_mul, ← pow_succ]
    · rintro _ ⟨k, rfl⟩
      exact subset_span ⟨(⟨e, k⟩, 0), by simp [valuationFunction]⟩

theorem subspace_le_span (hUL : ∀ x ∈ U, ∃ e, x ∈ linearForms (E := E) p z e) :
    U ≤ span E (Set.range (valuationFunction p z U hUF)) := by
  intro x hx
  obtain ⟨e, he⟩ := hUL x hx
  exact upperSubspace_le_span p z U hUF e (mem_inf.2 ⟨hx, he⟩)

theorem card_levelSet_le {n : ℕ} (hn : ∀ e, n ≤ e → diagonal (E := E) p z e = diagonal (E := E) p z n)
    (hU0 : U ⊓ linearForms p z (n + 1) = ⊥) (L : ℕ) :
    ∑ e ∈ Finset.range (L + 1), count p z U hUF e ≤ diagonal (E := E) p z 0 := by
  have h := card_le_of_linearIndependent_mod (linearForms (E := E) p z L) (linearForms p z (L + 1)) (level_monotone p z (by omega))
    (slice p z U hUF L) (coordinateLinear p z U hUF L) (linearIndependent_level p z U hUF hn hU0 L)
    (fun g hg => (mem_inf.1 (levelElement_mem p z U hUF L g ((mem_levelSet p z U hUF).1 hg))).2)
  have hc : (slice p z U hUF L).card = ∑ e ∈ Finset.range (L + 1), count p z U hUF e := by
    simp [slice, Finset.card_sigma]
  have ha : diagonal (E := E) p z L ≤ diagonal (E := E) p z 0 := antitone_nat_of_succ_le (degree_antitone (E := E) p z) (Nat.zero_le L)
  unfold diagonal at ha ⊢
  omega

theorem eventually_eq_zero_of_sum_bounded (f : ℕ → ℕ) (B : ℕ) (h : ∀ L, ∑ e ∈ Finset.range L, f e ≤ B) :
    ∃ E0, ∀ e, E0 ≤ e → f e = 0 := by
  by_contra hc
  push Not at hc
  have key : ∀ k, ∃ L, k ≤ ∑ e ∈ Finset.range L, f e := by
    intro k
    induction k with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨L, hL⟩ := ih
      obtain ⟨e, he, hfe⟩ := hc L
      refine ⟨e + 1, ?_⟩
      rw [Finset.sum_range_succ]
      have : ∑ i ∈ Finset.range L, f i ≤ ∑ i ∈ Finset.range e, f i :=
        Finset.sum_le_sum_of_subset (Finset.range_mono he)
      omega
  obtain ⟨L, hL⟩ := key (B + 1)
  have := h L
  omega

include hUF in
theorem exists_adapted_basis {n : ℕ} (hn : ∀ e, n ≤ e → diagonal (E := E) p z e = diagonal (E := E) p z n)
    (hU0 : U ⊓ linearForms p z (n + 1) = ⊥) (hUL : ∀ x ∈ U, ∃ e, x ∈ linearForms (E := E) p z e) :
    ∃ (m : ℕ) (χ : Fin m → Rg), (∀ l, χ l ∈ U) ∧
      LinearIndependent E (fun q : Fin m × ℕ => χ q.1 ^ p ^ q.2) ∧
      U ≤ span E (Set.range fun q : Fin m × ℕ => χ q.1 ^ p ^ q.2) := by
  obtain ⟨E0, hE0⟩ := eventually_eq_zero_of_sum_bounded (count p z U hUF) (diagonal (E := E) p z 0) (fun L => by
    rcases L with _ | L
    · simp
    · exact card_levelSet_le p z U hUF hn hU0 L)
  let c : Fin E0 → ℕ := fun i => count p z U hUF i
  let eqv : (Σ i : Fin E0, Fin (c i)) ≃ Fin (∑ i, c i) := finSigmaFinEquiv
  let ψ : (Σ i : Fin E0, Fin (c i)) → generators p z U hUF := fun x => ⟨x.1.1, x.2⟩
  have hψ : Function.Injective ψ := by
    rintro ⟨i, k⟩ ⟨j, k'⟩ h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
    have hij : i = j := Fin.ext h1
    subst hij
    rw [heq_iff_eq] at h2
    have h3 : k = k' := h2
    rw [h3]
  refine ⟨∑ i, c i, fun l => normalizedWeight p z U hUF (eqv.symm l).1 (eqv.symm l).2, fun l => ?_, ?_, ?_⟩
  · exact (mem_inf.1 ((witness_spec p z U hUF _).1 _)).1
  · let φ : Fin (∑ i, c i) × ℕ → generators p z U hUF × ℕ := fun q => (ψ (eqv.symm q.1), q.2)
    have hφ : Function.Injective φ := by
      rintro ⟨a, j⟩ ⟨b, j'⟩ h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext (eqv.symm.injective (hψ h1)) h2
    exact (linearIndependent_vectors p z U hUF hn hU0).comp φ hφ
  · refine (subspace_le_span p z U hUF hUL).trans (span_mono ?_)
    rintro _ ⟨⟨⟨e, k⟩, j⟩, rfl⟩
    have he : e < E0 := by
      by_contra h
      have := hE0 e (by omega)
      have := k.2
      omega
    refine ⟨(eqv ⟨⟨e, he⟩, k⟩, j), ?_⟩
    show normalizedWeight p z U hUF _ _ ^ p ^ j = _
    rw [Equiv.symm_apply_apply]
    rfl

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LinearIndependenceModulo

import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.MultiplicativeFiltration
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ElementaryMatrixFiltration

variable (p : ℕ) [Fact p.Prime] {κ A : Type u} [Field κ] [CharP κ p] [CommRing A] [Algebra κ A]
  [FiniteDimensional κ A] (L : ℕ → Submodule κ A) (K : ℕ)

noncomputable def completion (k : ℕ) : Submodule κ A := (Submodule.exists_isCompl (L (k + 2))).choose

lemma complement_spec (k : ℕ) : IsCompl (L (k + 2)) (completion L k) :=
  (Submodule.exists_isCompl (L (k + 2))).choose_spec

noncomputable def weightSpace (k : ℕ) : Submodule κ A := L (k + 1) ⊓ completion L k

noncomputable def boundedWeight (k : ℕ) : Module.Basis (Fin (Module.finrank κ (weightSpace L k))) κ (weightSpace L k) :=
  Module.finBasis κ _

abbrev indexSet := Σ k : Fin K, Fin (Module.finrank κ (weightSpace L k))

noncomputable def elementaryMatrix (i : indexSet L K) : A := (boundedWeight L i.1 i.2 : A)

noncomputable def elementaryMatrices (t : indexSet L K → κ) : A := ∏ i, expTruncated p (κ := κ) (t i • elementaryMatrix L K i)

variable {p L K}

lemma exp_mem (i : indexSet L K) : elementaryMatrix L K i ∈ L (i.1 + 1) := (boundedWeight L i.1 i.2).2.1

lemma disjoint_subgroups (k : ℕ) (w : A) (hw : w ∈ weightSpace L k) (h2 : w ∈ L (k + 2)) : w = 0 := by
  have := (complement_spec L k).disjoint
  rw [Submodule.disjoint_def] at this
  exact this w h2 hw.2

lemma expEquiv_add (hL : Filtration p L K) (t t' : indexSet L K → κ) :
    elementaryMatrices p L K (t + t') = elementaryMatrices p L K t * elementaryMatrices p L K t' := by
  unfold elementaryMatrices
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [truncatedExp_add p _ (hL.pz _ (hL.le (by omega) (exp_mem i)))]
  rfl

lemma expEquiv_zero : elementaryMatrices p L K (0 : indexSet L K → κ) = 1 := by
  unfold elementaryMatrices; simp [truncatedExp_zero]

lemma expEquiv_neg (hL : Filtration p L K) (t : indexSet L K → κ) : elementaryMatrices p L K (-t) * elementaryMatrices p L K t = 1 := by
  rw [← expEquiv_add hL, neg_add_cancel, expEquiv_zero]

lemma expEquiv_mem (hL : Filtration p L K) (k : Fin K) (t : indexSet L K → κ)
    (ht : ∀ i : indexSet L K, (i.1 : ℕ) < k → t i = 0) :
    elementaryMatrices p L K t - 1 - ((∑ j, t ⟨k, j⟩ • boundedWeight L k j : weightSpace L k) : A) ∈ L (k + 2) := by
  classical
  have hsum : ((∑ j, t ⟨k, j⟩ • boundedWeight L k j : weightSpace L k) : A) =
      ∑ i : indexSet L K, (if i.1 = k then t i • elementaryMatrix L K i else 0) := by
    rw [Fintype.sum_sigma, Submodule.coe_sum]
    rw [Finset.sum_eq_single k]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [elementaryMatrix]
    · intro b _ hb
      exact Finset.sum_eq_zero fun j _ => by simp [hb]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [hsum]
  unfold elementaryMatrices
  refine hL.prod_congr (k : ℕ) Finset.univ _ _ ?_ ?_
  · intro i _
    split_ifs with h
    · subst h; exact Submodule.smul_mem _ _ (exp_mem i)
    · exact Submodule.zero_mem _
  · intro i _
    split_ifs with h
    · have hm : t i • elementaryMatrix L K i ∈ L ((i.1 : ℕ) + 1) := Submodule.smul_mem _ _ (exp_mem i)
      have := hL.truncatedExp_sub (κ := κ) hm
      rw [h] at this
      exact hL.le (by omega) this
    · rcases lt_or_gt_of_ne h with h' | h'
      · rw [ht i h', zero_smul, truncatedExp_zero]; simp
      · have hm : t i • elementaryMatrix L K i ∈ L ((i.1 : ℕ) + 1) := Submodule.smul_mem _ _ (exp_mem i)
        have := hL.truncatedExp_sub_one (κ := κ) hm
        rw [sub_zero]
        exact hL.le (by have : (k : ℕ) < i.1 := h'; omega) this

section
variable {p : ℕ} [Fact p.Prime] {κ A : Type u} [Field κ] [CharP κ p] [CommRing A] [Algebra κ A]
  [FiniteDimensional κ A] {L : ℕ → Submodule κ A} {K : ℕ}

lemma expEquiv_eq_one (hL : Filtration p L K) (t : indexSet L K → κ) (h : elementaryMatrices p L K t = 1) : t = 0 := by
  classical
  have key : ∀ n, n ≤ K → ∀ i : indexSet L K, (i.1 : ℕ) < n → t i = 0 := by
    intro n
    induction n with
    | zero => intro _ i hi; omega
    | succ n ih =>
      intro hn i hi
      have ih' := ih (by omega)
      obtain ⟨k, hkn⟩ : ∃ k : Fin K, (k : ℕ) = n := ⟨⟨n, by omega⟩, rfl⟩
      subst hkn
      have hc := expEquiv_mem hL k t ih'
      rw [h, sub_self, zero_sub] at hc
      have h0 := disjoint_subgroups (L := L) (k : ℕ) ((∑ j, t ⟨k, j⟩ • boundedWeight L k j : weightSpace L k) : A)
        (Submodule.coe_mem _)
        (by have := Submodule.neg_mem _ hc; rwa [neg_neg] at this)
      have h1 : (∑ j, t ⟨k, j⟩ • boundedWeight L k j : weightSpace L k) = 0 := Submodule.coe_eq_zero.mp h0
      have h2 := Fintype.linearIndependent_iff.mp (boundedWeight L k).linearIndependent _ h1
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact ih' i hi
      · obtain ⟨k', j⟩ := i
        have : k' = k := Fin.ext hi
        subst this
        exact h2 j
  funext i
  exact key K le_rfl i i.1.2

lemma expEquiv_injective (hL : Filtration p L K) : Function.Injective (elementaryMatrices p L K) := by
  intro t t' h
  have : elementaryMatrices p L K (t - t') = 1 := by
    rw [sub_eq_add_neg, expEquiv_add hL, h, ← expEquiv_add hL, add_neg_cancel, expEquiv_zero]
  exact sub_eq_zero.mp (expEquiv_eq_one hL _ this)

lemma exists_decomposition (k : ℕ) (x : A) (hx : x ∈ L (k + 1)) (hL : Filtration p L K) :
    ∃ w : weightSpace L k, x - w ∈ L (k + 2) := by
  have htop : x ∈ L (k + 2) ⊔ completion L k := by rw [(complement_spec L k).sup_eq_top]; trivial
  obtain ⟨y, hy, c, hc, rfl⟩ := Submodule.mem_sup.mp htop
  have hcL : c ∈ L (k + 1) := by
    have := Submodule.sub_mem _ hx (hL.le (by omega) hy); simpa using this
  exact ⟨⟨c, hcL, hc⟩, by simpa using hy⟩

lemma expEquiv_surjective (hL : Filtration p L K) : ∀ x ∈ L 1, ∃ t, elementaryMatrices p L K t = 1 + x := by
  classical
  let dec : ∀ k : ℕ, A → weightSpace L k := fun k x =>
    if h : ∃ w : weightSpace L k, x - w ∈ L (k + 2) then h.choose else 0
  have hdec : ∀ k x, x ∈ L (k + 1) → x - dec k x ∈ L (k + 2) := by
    intro k x hx
    have h := exists_decomposition k x hx hL
    simp only [dec, dif_pos h]; exact h.choose_spec
  have key : ∀ d k, K ≤ k + d → ∀ x ∈ L (k + 1), ∃ t, elementaryMatrices p L K t = 1 + x := by
    intro d
    induction d with
    | zero =>
      intro k hk x hx
      have : x ∈ L K := hL.le (by omega) hx
      rw [hL.bot] at this
      refine ⟨0, ?_⟩
      rw [expEquiv_zero, (Submodule.mem_bot κ).mp this, add_zero]
    | succ d ih =>
      intro k hk x hx
      by_cases hkK : K ≤ k
      · exact ih k (by omega) x hx
      · let kk : Fin K := ⟨k, by omega⟩
        let t₀ : indexSet L K → κ := fun i =>
          if i.1 = kk then (boundedWeight L i.1).repr (dec i.1 x) i.2 else 0
        have ht₀ : ∀ i : indexSet L K, (i.1 : ℕ) < kk → t₀ i = 0 := fun i hi => by
          simp only [t₀]; rw [if_neg (fun h => by rw [h] at hi; exact lt_irrefl _ hi)]
        have hneg : ∀ i : indexSet L K, (i.1 : ℕ) < kk → (-t₀) i = 0 := fun i hi => by
          simp [ht₀ i hi]
        have hw : ((∑ j, t₀ ⟨kk, j⟩ • boundedWeight L kk j : weightSpace L kk) : A) = dec k x := by
          simp only [t₀, if_pos rfl]; rw [(boundedWeight L kk).sum_repr]
        have hw' : ((∑ j, (-t₀) ⟨kk, j⟩ • boundedWeight L kk j : weightSpace L kk) : A) = - dec k x := by
          simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, Submodule.coe_neg]; rw [hw]
        have c1 := expEquiv_mem hL kk (-t₀) hneg
        rw [hw'] at c1
        have hwL : (dec k x : A) ∈ L (k + 1) := (dec k x).2.1
        set r := elementaryMatrices p L K (-t₀) - 1 - -(dec k x : A)
        have hx' : (1 + x) * elementaryMatrices p L K (-t₀) - 1 ∈ L (k + 1 + 1) := by
          have e : (1 + x) * elementaryMatrices p L K (-t₀) - 1 =
              (x - dec k x) + r + -(x * dec k x) + x * r := by
            simp only [r]; ring
          rw [e]
          refine Submodule.add_mem _
            (Submodule.add_mem _ (Submodule.add_mem _ (hdec k x hx) c1) ?_) ?_
          · exact Submodule.neg_mem _ (hL.le (by omega) (hL.mul _ _ _ _ hx hwL))
          · exact hL.le (by omega) (hL.mul _ _ _ _ hx c1)
        obtain ⟨t', ht'⟩ := ih (k + 1) (by omega) _ hx'
        refine ⟨t' + t₀, ?_⟩
        rw [expEquiv_add hL, ht', add_sub_cancel, mul_assoc, expEquiv_neg hL, mul_one]
  intro x hx
  exact key K 0 (by omega) x hx

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ElementaryMatrixFiltration

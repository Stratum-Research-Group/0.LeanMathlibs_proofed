import Desingularization.LogResolution.AdditivePolynomials.NilpotentFiltration
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis

variable (p : ℕ) [Fact p.Prime] {κ A : Type u} [Field κ] [CharP κ p] [CommRing A] [Algebra κ A]
  [FiniteDimensional κ A] (L : ℕ → Submodule κ A) (K : ℕ)

noncomputable def complLevel (k : ℕ) : Submodule κ A := (Submodule.exists_isCompl (L (k + 2))).choose

lemma isCompl_complLevel (k : ℕ) : IsCompl (L (k + 2)) (complLevel L k) := (Submodule.exists_isCompl (L (k + 2))).choose_spec

noncomputable def gradedPiece (k : ℕ) : Submodule κ A := L (k + 1) ⊓ complLevel L k

noncomputable def gradedPieceBasis (k : ℕ) : Module.Basis (Fin (Module.finrank κ (gradedPiece L k))) κ (gradedPiece L k) :=
  Module.finBasis κ _

abbrev GradedBasisIndex := Σ k : Fin K, Fin (Module.finrank κ (gradedPiece L k))

noncomputable def gradedBasisElem (i : GradedBasisIndex L K) : A := (gradedPieceBasis L i.1 i.2 : A)

noncomputable def prodExpBasis (t : GradedBasisIndex L K → κ) : A := ∏ i, truncatedExp p (κ := κ) (t i • gradedBasisElem L K i)

variable {p L K}

lemma gradedBasisElem_mem (i : GradedBasisIndex L K) : gradedBasisElem L K i ∈ L (i.1 + 1) := (gradedPieceBasis L i.1 i.2).2.1

lemma eq_zero_of_mem_gradedPiece_of_mem_succ_succ (k : ℕ) (w : A) (hw : w ∈ gradedPiece L k) (h2 : w ∈ L (k + 2)) : w = 0 := by
  have := (isCompl_complLevel L k).disjoint
  rw [Submodule.disjoint_def] at this
  exact this w h2 hw.2

lemma prodExpBasis_add (hL : IsNilpotentFiltration p L K) (t t' : GradedBasisIndex L K → κ) : prodExpBasis p L K (t + t') = prodExpBasis p L K t * prodExpBasis p L K t' := by
  unfold prodExpBasis
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [truncatedExp_smul_mul_smul p _ (hL.pz _ (hL.le_of_le (by omega) (gradedBasisElem_mem i)))]
  rfl

lemma prodExpBasis_zero : prodExpBasis p L K (0 : GradedBasisIndex L K → κ) = 1 := by
  unfold prodExpBasis; simp [truncatedExp_zero]

lemma prodExpBasis_neg_mul (hL : IsNilpotentFiltration p L K) (t : GradedBasisIndex L K → κ) : prodExpBasis p L K (-t) * prodExpBasis p L K t = 1 := by
  rw [← prodExpBasis_add hL, neg_add_cancel, prodExpBasis_zero]

lemma prodExpBasis_sub_one_sub_gradedPiece_mem (hL : IsNilpotentFiltration p L K) (k : Fin K) (t : GradedBasisIndex L K → κ)
    (ht : ∀ i : GradedBasisIndex L K, (i.1 : ℕ) < k → t i = 0) :
    prodExpBasis p L K t - 1 - ((∑ j, t ⟨k, j⟩ • gradedPieceBasis L k j : gradedPiece L k) : A) ∈ L (k + 2) := by
  classical
  have hsum : ((∑ j, t ⟨k, j⟩ • gradedPieceBasis L k j : gradedPiece L k) : A) =
      ∑ i : GradedBasisIndex L K, (if i.1 = k then t i • gradedBasisElem L K i else 0) := by
    rw [Fintype.sum_sigma, Submodule.coe_sum]
    rw [Finset.sum_eq_single k]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [gradedBasisElem]
    · intro b _ hb
      exact Finset.sum_eq_zero fun j _ => by simp [hb]
    · intro h; exact absurd (Finset.mem_univ k) h
  rw [hsum]
  unfold prodExpBasis
  refine hL.prod_sub_one_sub_sum_mem (k : ℕ) Finset.univ _ _ ?_ ?_
  · intro i _
    split_ifs with h
    · subst h; exact Submodule.smul_mem _ _ (gradedBasisElem_mem i)
    · exact Submodule.zero_mem _
  · intro i _
    split_ifs with h
    · have hm : t i • gradedBasisElem L K i ∈ L ((i.1 : ℕ) + 1) := Submodule.smul_mem _ _ (gradedBasisElem_mem i)
      have := hL.truncatedExp_sub_one_sub_mem (κ := κ) hm
      rw [h] at this
      exact hL.le_of_le (by omega) this
    · rcases lt_or_gt_of_ne h with h' | h'
      · rw [ht i h', zero_smul, truncatedExp_zero]; simp
      · have hm : t i • gradedBasisElem L K i ∈ L ((i.1 : ℕ) + 1) := Submodule.smul_mem _ _ (gradedBasisElem_mem i)
        have := hL.truncatedExp_sub_one_mem (κ := κ) hm
        rw [sub_zero]
        exact hL.le_of_le (by have : (k : ℕ) < i.1 := h'; omega) this


section
variable {p : ℕ} [Fact p.Prime] {κ A : Type u} [Field κ] [CharP κ p] [CommRing A] [Algebra κ A]
  [FiniteDimensional κ A] {L : ℕ → Submodule κ A} {K : ℕ}

lemma eq_zero_of_prodExpBasis_eq_one (hL : IsNilpotentFiltration p L K) (t : GradedBasisIndex L K → κ) (h : prodExpBasis p L K t = 1) : t = 0 := by
  classical
  have key : ∀ n, n ≤ K → ∀ i : GradedBasisIndex L K, (i.1 : ℕ) < n → t i = 0 := by
    intro n
    induction n with
    | zero => intro _ i hi; omega
    | succ n ih =>
      intro hn i hi
      have ih' := ih (by omega)
      obtain ⟨k, hkn⟩ : ∃ k : Fin K, (k : ℕ) = n := ⟨⟨n, by omega⟩, rfl⟩
      subst hkn
      have hc := prodExpBasis_sub_one_sub_gradedPiece_mem hL k t ih'
      rw [h, sub_self, zero_sub] at hc
      have h0 := eq_zero_of_mem_gradedPiece_of_mem_succ_succ (L := L) (k : ℕ) ((∑ j, t ⟨k, j⟩ • gradedPieceBasis L k j : gradedPiece L k) : A) (Submodule.coe_mem _)
        (by have := Submodule.neg_mem _ hc; rwa [neg_neg] at this)
      have h1 : (∑ j, t ⟨k, j⟩ • gradedPieceBasis L k j : gradedPiece L k) = 0 := Submodule.coe_eq_zero.mp h0
      have h2 := Fintype.linearIndependent_iff.mp (gradedPieceBasis L k).linearIndependent _ h1
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact ih' i hi
      · obtain ⟨k', j⟩ := i
        have : k' = k := Fin.ext hi
        subst this
        exact h2 j
  funext i
  exact key K le_rfl i i.1.2

lemma prodExpBasis_injective (hL : IsNilpotentFiltration p L K) : Function.Injective (prodExpBasis p L K) := by
  intro t t' h
  have : prodExpBasis p L K (t - t') = 1 := by
    rw [sub_eq_add_neg, prodExpBasis_add hL, h, ← prodExpBasis_add hL, add_neg_cancel, prodExpBasis_zero]
  exact sub_eq_zero.mp (eq_zero_of_prodExpBasis_eq_one hL _ this)

lemma exists_gradedPiece_sub_mem (k : ℕ) (x : A) (hx : x ∈ L (k + 1)) (hL : IsNilpotentFiltration p L K) :
    ∃ w : gradedPiece L k, x - w ∈ L (k + 2) := by
  have htop : x ∈ L (k + 2) ⊔ complLevel L k := by rw [(isCompl_complLevel L k).sup_eq_top]; trivial
  obtain ⟨y, hy, c, hc, rfl⟩ := Submodule.mem_sup.mp htop
  have hcL : c ∈ L (k + 1) := by
    have := Submodule.sub_mem _ hx (hL.le_of_le (by omega) hy); simpa using this
  exact ⟨⟨c, hcL, hc⟩, by simpa using hy⟩

lemma exists_prodExpBasis_eq_one_add (hL : IsNilpotentFiltration p L K) : ∀ x ∈ L 1, ∃ t, prodExpBasis p L K t = 1 + x := by
  classical
  let dec : ∀ k : ℕ, A → gradedPiece L k := fun k x => if h : ∃ w : gradedPiece L k, x - w ∈ L (k + 2) then h.choose else 0
  have hdec : ∀ k x, x ∈ L (k + 1) → x - dec k x ∈ L (k + 2) := by
    intro k x hx
    have h := exists_gradedPiece_sub_mem k x hx hL
    simp only [dec, dif_pos h]; exact h.choose_spec
  have key : ∀ d k, K ≤ k + d → ∀ x ∈ L (k + 1), ∃ t, prodExpBasis p L K t = 1 + x := by
    intro d
    induction d with
    | zero =>
      intro k hk x hx
      have : x ∈ L K := hL.le_of_le (by omega) hx
      rw [hL.bot] at this
      refine ⟨0, ?_⟩
      rw [prodExpBasis_zero, (Submodule.mem_bot κ).mp this, add_zero]
    | succ d ih =>
      intro k hk x hx
      by_cases hkK : K ≤ k
      · exact ih k (by omega) x hx
      · let kk : Fin K := ⟨k, by omega⟩
        let t₀ : GradedBasisIndex L K → κ := fun i => if i.1 = kk then (gradedPieceBasis L i.1).repr (dec i.1 x) i.2 else 0
        have ht₀ : ∀ i : GradedBasisIndex L K, (i.1 : ℕ) < kk → t₀ i = 0 := fun i hi => by
          simp only [t₀]; rw [if_neg (fun h => by rw [h] at hi; exact lt_irrefl _ hi)]
        have hneg : ∀ i : GradedBasisIndex L K, (i.1 : ℕ) < kk → (-t₀) i = 0 := fun i hi => by
          simp [ht₀ i hi]
        have hw : ((∑ j, t₀ ⟨kk, j⟩ • gradedPieceBasis L kk j : gradedPiece L kk) : A) = dec k x := by
          simp only [t₀, if_pos rfl]; rw [(gradedPieceBasis L kk).sum_repr]
        have hw' : ((∑ j, (-t₀) ⟨kk, j⟩ • gradedPieceBasis L kk j : gradedPiece L kk) : A) = - dec k x := by
          simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, Submodule.coe_neg]; rw [hw]
        have c1 := prodExpBasis_sub_one_sub_gradedPiece_mem hL kk (-t₀) hneg
        rw [hw'] at c1
        have hwL : (dec k x : A) ∈ L (k + 1) := (dec k x).2.1
        set r := prodExpBasis p L K (-t₀) - 1 - -(dec k x : A)
        have hx' : (1 + x) * prodExpBasis p L K (-t₀) - 1 ∈ L (k + 1 + 1) := by
          have e : (1 + x) * prodExpBasis p L K (-t₀) - 1 = (x - dec k x) + r + -(x * dec k x) + x * r := by
            simp only [r]; ring
          rw [e]
          refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (hdec k x hx) c1) ?_) ?_
          · exact Submodule.neg_mem _ (hL.le_of_le (by omega) (hL.mul _ _ _ _ hx hwL))
          · exact hL.le_of_le (by omega) (hL.mul _ _ _ _ hx c1)
        obtain ⟨t', ht'⟩ := ih (k + 1) (by omega) _ hx'
        refine ⟨t' + t₀, ?_⟩
        rw [prodExpBasis_add hL, ht', add_sub_cancel, mul_assoc, prodExpBasis_neg_mul hL, mul_one]
  intro x hx
  exact key K 0 (by omega) x hx

end

end Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis

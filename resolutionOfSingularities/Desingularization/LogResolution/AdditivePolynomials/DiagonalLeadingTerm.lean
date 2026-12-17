import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.AdditivePolynomials.WeightEchelonBasisExistence
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.DiagonalLeadingTerm
open Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames

variable {M : ℕ} {R : Type u} [CommRing R]

lemma totalDegree_le_iff_forall_degree_le {P : MvPolynomial (Fin M) R} {N : ℕ} :
    P.totalDegree ≤ N ↔ ∀ s ∈ P.support, s.degree ≤ N := by
  unfold totalDegree; rw [Finset.sup_le_iff]; rfl

def lowWeightMonomials (N w : ℕ) : Set (Fin M →₀ ℕ) := {s | s.degree ≤ N ∧ monomialWeight N s < w}

lemma weightLt_iff_mem_restrictSupport {N w : ℕ} {G : MvPolynomial (Fin M) R} :
    WeightLt N w G ↔ G ∈ restrictSupport R (lowWeightMonomials N w) := by
  rw [mem_restrictSupport_iff, WeightLt, totalDegree_le_iff_forall_degree_le]
  constructor
  · rintro ⟨h1, h2⟩ s hs; exact ⟨h1 s hs, h2 s hs⟩
  · intro h; exact ⟨fun s hs => (h hs).1, fun s hs => (h hs).2⟩

lemma monomialWeight_add (N : ℕ) (a b : Fin M →₀ ℕ) : monomialWeight N (a + b) = monomialWeight N a + monomialWeight N b := by
  unfold monomialWeight; exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

lemma monomialWeight_single (N : ℕ) (a : Fin M) (k : ℕ) : monomialWeight N (Finsupp.single a k) = k * (N+1)^(a:ℕ) := by
  unfold monomialWeight; exact Finsupp.sum_single_index (zero_mul _)

noncomputable def diagPowProd (g : Matrix (Fin M) (Fin M) R) (β : Fin M →₀ ℕ) : R := ∏ a, g a a ^ β a

lemma diagPowProd_add (g : Matrix (Fin M) (Fin M) R) (β β' : Fin M →₀ ℕ) :
    diagPowProd g (β + β') = diagPowProd g β * diagPowProd g β' := by
  simp [diagPowProd, pow_add, Finset.prod_mul_distrib]

lemma diagPowProd_zero (g : Matrix (Fin M) (Fin M) R) : diagPowProd g 0 = 1 := by simp [diagPowProd]

lemma diagPowProd_single (g : Matrix (Fin M) (Fin M) R) (a : Fin M) (k : ℕ) :
    diagPowProd g (Finsupp.single a k) = g a a ^ k := by
  unfold diagPowProd
  rw [Finset.prod_eq_single a]
  · simp
  · intro c _ hc; simp [Ne.symm hc]
  · simp

def SubstHasDiagonalLeadingTerm (g : Matrix (Fin M) (Fin M) R) (N : ℕ) (β : Fin M →₀ ℕ) (f : MvPolynomial (Fin M) R) : Prop :=
  ∀ γ ∈ (f - C (diagPowProd g β) * monomial β 1).support,
    γ.degree ≤ β.degree ∧ (β.degree ≤ N → monomialWeight N γ < monomialWeight N β)

lemma eq_of_mem_support_C_mul_monomial (β : Fin M →₀ ℕ) (c : R) :
    ∀ γ ∈ (C c * monomial β (1 : R)).support, γ = β := by
  intro γ hγ
  rw [C_mul_monomial, mul_one] at hγ
  exact Finset.mem_singleton.mp (support_monomial_subset hγ)

lemma degree_le_and_monomialWeight_le_of_substHasDiagonalLeadingTerm {g : Matrix (Fin M) (Fin M) R} {N : ℕ} {β : Fin M →₀ ℕ} {f : MvPolynomial (Fin M) R}
    (h : SubstHasDiagonalLeadingTerm g N β f) : ∀ γ ∈ f.support, γ.degree ≤ β.degree ∧ (β.degree ≤ N → monomialWeight N γ ≤ monomialWeight N β) := by
  classical
  intro γ hγ
  have hf : f = (f - C (diagPowProd g β) * monomial β 1) + C (diagPowProd g β) * monomial β 1 := by ring
  rw [hf] at hγ
  rcases Finset.mem_union.mp (support_add hγ) with h1 | h1
  · exact ⟨(h γ h1).1, fun hN => ((h γ h1).2 hN).le⟩
  · rw [eq_of_mem_support_C_mul_monomial β _ γ h1]; exact ⟨le_rfl, fun _ => le_rfl⟩

lemma substHasDiagonalLeadingTerm_mul {g : Matrix (Fin M) (Fin M) R} {N : ℕ} {β β' : Fin M →₀ ℕ}
    {f h : MvPolynomial (Fin M) R} (hf : SubstHasDiagonalLeadingTerm g N β f) (hh : SubstHasDiagonalLeadingTerm g N β' h) :
    SubstHasDiagonalLeadingTerm g N (β + β') (f * h) := by
  classical
  intro γ hγ
  have e : f * h - C (diagPowProd g (β + β')) * monomial (β + β') 1 =
      f * (h - C (diagPowProd g β') * monomial β' 1) + (f - C (diagPowProd g β) * monomial β 1) *
        (C (diagPowProd g β') * monomial β' 1) := by
    rw [diagPowProd_add, ← mul_one (1 : R), ← monomial_mul, C_mul]; ring
  rw [e] at hγ
  have hd : (β + β').degree = β.degree + β'.degree := map_add _ _ _
  rw [hd, monomialWeight_add]
  rcases Finset.mem_union.mp (support_add hγ) with h1 | h1
  · obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h1)
    have a1 := degree_le_and_monomialWeight_le_of_substHasDiagonalLeadingTerm hf x hx
    have a2 := hh y hy
    rw [map_add, monomialWeight_add]
    refine ⟨by omega, fun hN => ?_⟩
    have := a1.2 (by omega); have := a2.2 (by omega); omega
  · obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h1)
    have a1 := hf x hx
    rw [eq_of_mem_support_C_mul_monomial β' _ y hy, map_add, monomialWeight_add]
    refine ⟨by omega, fun hN => ?_⟩
    have := a1.2 (by omega); omega

lemma substHasDiagonalLeadingTerm_one (g : Matrix (Fin M) (Fin M) R) (N : ℕ) : SubstHasDiagonalLeadingTerm g N 0 (1 : MvPolynomial (Fin M) R) := by
  intro γ hγ; simp [diagPowProd_zero] at hγ

lemma linearSubst_X_sub_diagonal_eq_sum_lt {g : Matrix (Fin M) (Fin M) R} (hg : IsLowerTriangular g) (a : Fin M) :
    linearSubst g (X a) - C (diagPowProd g (Finsupp.single a 1)) * monomial (Finsupp.single a 1) 1 =
      ∑ l, if l < a then C (g a l) * X l else 0 := by
  classical
  rw [diagPowProd_single, pow_one, ← X, linearSubst, aeval_X]
  have : ∀ l, C (g a l) * (X l : MvPolynomial (Fin M) R) =
      (if l < a then C (g a l) * X l else 0) + (if l = a then C (g a a) * X a else 0) := by
    intro l
    rcases lt_trichotomy l a with h | h | h
    · simp [h, h.ne]
    · subst h; simp
    · simp [not_lt.mpr h.le, h.ne', hg a l h]
  rw [Finset.sum_congr rfl (fun l _ => this l), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

lemma linearSubst_X_hasDiagonalLeadingTerm {g : Matrix (Fin M) (Fin M) R} (hg : IsLowerTriangular g) (N : ℕ) (a : Fin M) :
    SubstHasDiagonalLeadingTerm g N (Finsupp.single a 1) (linearSubst g (X a)) := by
  classical
  intro γ hγ
  rw [linearSubst_X_sub_diagonal_eq_sum_lt hg] at hγ
  obtain ⟨l, -, hl⟩ := Finset.mem_biUnion.mp (support_sum hγ)
  by_cases hla : l < a
  · rw [if_pos hla] at hl
    have := eq_of_mem_support_C_mul_monomial (Finsupp.single l 1) (g a l) γ hl
    subst this
    refine ⟨by simp, fun hN => ?_⟩
    simp only [Finsupp.degree_single] at hN
    rw [monomialWeight_single, monomialWeight_single, one_mul, one_mul]
    exact Nat.pow_lt_pow_right (by omega) hla
  · rw [if_neg hla] at hl; simp at hl

lemma linearSubst_X_pow_hasDiagonalLeadingTerm {g : Matrix (Fin M) (Fin M) R} (hg : IsLowerTriangular g) (N : ℕ) (a : Fin M) (k : ℕ) :
    SubstHasDiagonalLeadingTerm g N (Finsupp.single a k) (linearSubst g (X a) ^ k) := by
  induction k with
  | zero => simpa using substHasDiagonalLeadingTerm_one g N
  | succ k ih =>
    rw [pow_succ, show Finsupp.single a (k+1) = Finsupp.single a k + Finsupp.single a 1 by
      rw [Finsupp.single_add]]
    exact substHasDiagonalLeadingTerm_mul ih (linearSubst_X_hasDiagonalLeadingTerm hg N a)

lemma linearSubst_monomial_hasDiagonalLeadingTerm {g : Matrix (Fin M) (Fin M) R} (hg : IsLowerTriangular g) (N : ℕ) (β : Fin M →₀ ℕ) :
    SubstHasDiagonalLeadingTerm g N β (linearSubst g (monomial β 1)) := by
  induction β using Finsupp.induction with
  | zero => simpa using substHasDiagonalLeadingTerm_one g N
  | single_add a b f _ _ ih =>
    rw [← mul_one (1 : R), ← monomial_mul, map_mul, ← X_pow_eq_monomial, map_pow]
    exact substHasDiagonalLeadingTerm_mul (linearSubst_X_pow_hasDiagonalLeadingTerm hg N a b) ih

lemma exists_mem_support_of_mem_support_linearSubst (g : Matrix (Fin M) (Fin M) R) (G : MvPolynomial (Fin M) R) :
    ∀ γ ∈ (linearSubst g G).support, ∃ β ∈ G.support, γ ∈ (linearSubst g (monomial β 1)).support := by
  classical
  intro γ hγ
  have e : linearSubst g G = ∑ β ∈ G.support, C (coeff β G) * linearSubst g (monomial β 1) := by
    conv_lhs => rw [G.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← mul_one (coeff β G), ← C_mul_monomial, map_mul, mul_one]
    simp [linearSubst]
  rw [mem_support_iff, e, coeff_sum] at hγ
  obtain ⟨β, hβ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
  rw [coeff_C_mul] at hne
  exact ⟨β, hβ, mem_support_iff.mpr (right_ne_zero_of_mul hne)⟩

lemma weightLt_linearSubst {g : Matrix (Fin M) (Fin M) R} (hg : IsLowerTriangular g) {N w : ℕ} {G : MvPolynomial (Fin M) R}
    (h : WeightLt N w G) : WeightLt N w (linearSubst g G) := by
  rw [weightLt_iff_mem_restrictSupport] at h ⊢
  intro γ hγ
  obtain ⟨β, hβ, hγ'⟩ := exists_mem_support_of_mem_support_linearSubst g G γ hγ
  have hb := h hβ
  have := degree_le_and_monomialWeight_le_of_substHasDiagonalLeadingTerm (linearSubst_monomial_hasDiagonalLeadingTerm hg N β) γ hγ'
  exact ⟨this.1.trans hb.1, (this.2 hb.1).trans_lt hb.2⟩

lemma weightLt_map {κ : Type u} [CommRing κ] (φ : κ →+* R) {N w : ℕ} {G : MvPolynomial (Fin M) κ}
    (h : WeightLt N w G) : WeightLt N w (map φ G) := by
  rw [weightLt_iff_mem_restrictSupport] at h ⊢
  exact fun γ hγ => h (support_map_subset φ G hγ)

lemma weightLt_linearSubst_map_sub_leadingTerm {κ : Type u} [CommRing κ] (φ : κ →+* R) {g : Matrix (Fin M) (Fin M) R} (hg : IsLowerTriangular g)
    {N : ℕ} {α : Fin M →₀ ℕ} (hα : α.degree ≤ N) {y : MvPolynomial (Fin M) κ}
    (hy : WeightLt N (monomialWeight N α) (y - monomial α 1)) :
    WeightLt N (monomialWeight N α) (linearSubst g (map φ y) - C (diagPowProd g α) * monomial α 1) := by
  have e0 : map φ y = monomial α 1 + map φ (y - monomial α 1) := by
    rw [map_sub, map_monomial, φ.map_one]; ring
  have e : linearSubst g (map φ y) - C (diagPowProd g α) * monomial α 1 =
      (linearSubst g (monomial α 1) - C (diagPowProd g α) * monomial α 1) + linearSubst g (map φ (y - monomial α 1)) := by
    conv_lhs => rw [e0]
    rw [map_add]; ring
  rw [e, weightLt_iff_mem_restrictSupport]
  refine add_mem ?_ (weightLt_iff_mem_restrictSupport.mp (weightLt_linearSubst hg (weightLt_map φ hy)))
  intro γ hγ
  have := linearSubst_monomial_hasDiagonalLeadingTerm hg N α γ hγ
  exact ⟨this.1.trans hα, this.2 hα⟩

end Desingularization.LogResolution.AnalyticFrames.DiagonalLeadingTerm

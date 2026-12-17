import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.LevelSubgroups.EchelonBasesAndCanonicalSubgroups

open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.DiagonalLeadingTerm
open Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AnalyticFrames

variable {M : ℕ} {R : Type u} [CommRing R]

lemma totalDegree_le_iff_forall_degree_le {P : MvPolynomial (Fin M) R} {N : ℕ} :
    P.totalDegree ≤ N ↔ ∀ s ∈ P.support, s.degree ≤ N := by
  unfold totalDegree; rw [Finset.sup_le_iff]; rfl

def weightLtSet (N w : ℕ) : Set (Fin M →₀ ℕ) := {s | s.degree ≤ N ∧ weight N s < w}

lemma weightLt_iff_mem_restrictSupport {N w : ℕ} {G : MvPolynomial (Fin M) R} :
    WeightLt N w G ↔ G ∈ restrictSupport R (weightLtSet N w) := by
  rw [mem_restrictSupport_iff, WeightLt, totalDegree_le_iff_forall_degree_le]
  constructor
  · rintro ⟨h1, h2⟩ s hs; exact ⟨h1 s hs, h2 s hs⟩
  · intro h; exact ⟨fun s hs => (h hs).1, fun s hs => (h hs).2⟩

lemma weight_add (N : ℕ) (a b : Fin M →₀ ℕ) : weight N (a + b) = weight N a + weight N b := by
  unfold weight; exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

lemma weight_single (N : ℕ) (a : Fin M) (k : ℕ) : weight N (Finsupp.single a k) = k * (N+1)^(a:ℕ) := by
  unfold weight; exact Finsupp.sum_single_index (zero_mul _)

noncomputable def diagProd (g : Matrix (Fin M) (Fin M) R) (β : Fin M →₀ ℕ) : R := ∏ a, g a a ^ β a

lemma diagProd_add (g : Matrix (Fin M) (Fin M) R) (β β' : Fin M →₀ ℕ) :
    diagProd g (β + β') = diagProd g β * diagProd g β' := by
  simp [diagProd, pow_add, Finset.prod_mul_distrib]

lemma diagProd_zero (g : Matrix (Fin M) (Fin M) R) : diagProd g 0 = 1 := by simp [diagProd]

lemma diagProd_single (g : Matrix (Fin M) (Fin M) R) (a : Fin M) (k : ℕ) :
    diagProd g (Finsupp.single a k) = g a a ^ k := by
  unfold diagProd
  rw [Finset.prod_eq_single a]
  · simp
  · intro c _ hc; simp [Ne.symm hc]
  · simp

def HasDiagonalLeadingTerm (g : Matrix (Fin M) (Fin M) R) (N : ℕ) (β : Fin M →₀ ℕ) (f : MvPolynomial (Fin M) R) : Prop :=
  ∀ γ ∈ (f - C (diagProd g β) * monomial β 1).support,
    γ.degree ≤ β.degree ∧ (β.degree ≤ N → weight N γ < weight N β)

lemma eq_of_mem_support_C_mul_monomial (β : Fin M →₀ ℕ) (c : R) :
    ∀ γ ∈ (C c * monomial β (1 : R)).support, γ = β := by
  intro γ hγ
  rw [C_mul_monomial, mul_one] at hγ
  exact Finset.mem_singleton.mp (support_monomial_subset hγ)

lemma degree_le_and_weight_le_of_hasDiagonalLeadingTerm {g : Matrix (Fin M) (Fin M) R} {N : ℕ} {β : Fin M →₀ ℕ} {f : MvPolynomial (Fin M) R}
    (h : HasDiagonalLeadingTerm g N β f) : ∀ γ ∈ f.support, γ.degree ≤ β.degree ∧ (β.degree ≤ N → weight N γ ≤ weight N β) := by
  classical
  intro γ hγ
  have hf : f = (f - C (diagProd g β) * monomial β 1) + C (diagProd g β) * monomial β 1 := by ring
  rw [hf] at hγ
  rcases Finset.mem_union.mp (support_add hγ) with h1 | h1
  · exact ⟨(h γ h1).1, fun hN => ((h γ h1).2 hN).le⟩
  · rw [eq_of_mem_support_C_mul_monomial β _ γ h1]; exact ⟨le_rfl, fun _ => le_rfl⟩

lemma hasDiagonalLeadingTerm_mul {g : Matrix (Fin M) (Fin M) R} {N : ℕ} {β β' : Fin M →₀ ℕ}
    {f h : MvPolynomial (Fin M) R} (hf : HasDiagonalLeadingTerm g N β f) (hh : HasDiagonalLeadingTerm g N β' h) :
    HasDiagonalLeadingTerm g N (β + β') (f * h) := by
  classical
  intro γ hγ
  have e : f * h - C (diagProd g (β + β')) * monomial (β + β') 1 =
      f * (h - C (diagProd g β') * monomial β' 1) + (f - C (diagProd g β) * monomial β 1) *
        (C (diagProd g β') * monomial β' 1) := by
    rw [diagProd_add, ← mul_one (1 : R), ← monomial_mul, C_mul]; ring
  rw [e] at hγ
  have hd : (β + β').degree = β.degree + β'.degree := map_add _ _ _
  rw [hd, weight_add]
  rcases Finset.mem_union.mp (support_add hγ) with h1 | h1
  · obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h1)
    have a1 := degree_le_and_weight_le_of_hasDiagonalLeadingTerm hf x hx
    have a2 := hh y hy
    rw [map_add, weight_add]
    refine ⟨by omega, fun hN => ?_⟩
    have := a1.2 (by omega); have := a2.2 (by omega); omega
  · obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h1)
    have a1 := hf x hx
    rw [eq_of_mem_support_C_mul_monomial β' _ y hy, map_add, weight_add]
    refine ⟨by omega, fun hN => ?_⟩
    have := a1.2 (by omega); omega

lemma hasDiagonalLeadingTerm_one (g : Matrix (Fin M) (Fin M) R) (N : ℕ) : HasDiagonalLeadingTerm g N 0 (1 : MvPolynomial (Fin M) R) := by
  intro γ hγ; simp [diagProd_zero] at hγ

lemma linearSubst_X_sub_C_diagProd_mul_monomial {g : Matrix (Fin M) (Fin M) R} (hg : IsLowerTriangular g) (a : Fin M) :
    linearSubst g (X a) - C (diagProd g (Finsupp.single a 1)) * monomial (Finsupp.single a 1) 1 =
      ∑ l, if l < a then C (g a l) * X l else 0 := by
  classical
  rw [diagProd_single, pow_one, ← X, linearSubst, aeval_X]
  have : ∀ l, C (g a l) * (X l : MvPolynomial (Fin M) R) =
      (if l < a then C (g a l) * X l else 0) + (if l = a then C (g a a) * X a else 0) := by
    intro l
    rcases lt_trichotomy l a with h | h | h
    · simp [h, h.ne]
    · subst h; simp
    · simp [not_lt.mpr h.le, h.ne', hg a l h]
  rw [Finset.sum_congr rfl (fun l _ => this l), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

lemma hasDiagonalLeadingTerm_linearSubst_X {g : Matrix (Fin M) (Fin M) R} (hg : IsLowerTriangular g) (N : ℕ) (a : Fin M) :
    HasDiagonalLeadingTerm g N (Finsupp.single a 1) (linearSubst g (X a)) := by
  classical
  intro γ hγ
  rw [linearSubst_X_sub_C_diagProd_mul_monomial hg] at hγ
  obtain ⟨l, -, hl⟩ := Finset.mem_biUnion.mp (support_sum hγ)
  by_cases hla : l < a
  · rw [if_pos hla] at hl
    have := eq_of_mem_support_C_mul_monomial (Finsupp.single l 1) (g a l) γ hl
    subst this
    refine ⟨by simp, fun hN => ?_⟩
    simp only [Finsupp.degree_single] at hN
    rw [weight_single, weight_single, one_mul, one_mul]
    exact Nat.pow_lt_pow_right (by omega) hla
  · rw [if_neg hla] at hl; simp at hl

lemma hasDiagonalLeadingTerm_linearSubst_X_pow {g : Matrix (Fin M) (Fin M) R} (hg : IsLowerTriangular g) (N : ℕ) (a : Fin M) (k : ℕ) :
    HasDiagonalLeadingTerm g N (Finsupp.single a k) (linearSubst g (X a) ^ k) := by
  induction k with
  | zero => simpa using hasDiagonalLeadingTerm_one g N
  | succ k ih =>
    rw [pow_succ, show Finsupp.single a (k+1) = Finsupp.single a k + Finsupp.single a 1 by
      rw [Finsupp.single_add]]
    exact hasDiagonalLeadingTerm_mul ih (hasDiagonalLeadingTerm_linearSubst_X hg N a)

lemma hasDiagonalLeadingTerm_linearSubst_monomial {g : Matrix (Fin M) (Fin M) R} (hg : IsLowerTriangular g) (N : ℕ) (β : Fin M →₀ ℕ) :
    HasDiagonalLeadingTerm g N β (linearSubst g (monomial β 1)) := by
  induction β using Finsupp.induction with
  | zero => simpa using hasDiagonalLeadingTerm_one g N
  | single_add a b f _ _ ih =>
    rw [← mul_one (1 : R), ← monomial_mul, map_mul, ← X_pow_eq_monomial, map_pow]
    exact hasDiagonalLeadingTerm_mul (hasDiagonalLeadingTerm_linearSubst_X_pow hg N a b) ih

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
  have := degree_le_and_weight_le_of_hasDiagonalLeadingTerm (hasDiagonalLeadingTerm_linearSubst_monomial hg N β) γ hγ'
  exact ⟨this.1.trans hb.1, (this.2 hb.1).trans_lt hb.2⟩

lemma weightLt_map {κ : Type u} [CommRing κ] (φ : κ →+* R) {N w : ℕ} {G : MvPolynomial (Fin M) κ}
    (h : WeightLt N w G) : WeightLt N w (map φ G) := by
  rw [weightLt_iff_mem_restrictSupport] at h ⊢
  exact fun γ hγ => h (support_map_subset φ G hγ)

lemma weightLt_linearSubst_map_sub_C_diagProd_mul_monomial {κ : Type u} [CommRing κ] (φ : κ →+* R) {g : Matrix (Fin M) (Fin M) R} (hg : IsLowerTriangular g)
    {N : ℕ} {α : Fin M →₀ ℕ} (hα : α.degree ≤ N) {y : MvPolynomial (Fin M) κ}
    (hy : WeightLt N (weight N α) (y - monomial α 1)) :
    WeightLt N (weight N α) (linearSubst g (map φ y) - C (diagProd g α) * monomial α 1) := by
  have e0 : map φ y = monomial α 1 + map φ (y - monomial α 1) := by
    rw [map_sub, map_monomial, φ.map_one]; ring
  have e : linearSubst g (map φ y) - C (diagProd g α) * monomial α 1 =
      (linearSubst g (monomial α 1) - C (diagProd g α) * monomial α 1) + linearSubst g (map φ (y - monomial α 1)) := by
    conv_lhs => rw [e0]
    rw [map_add]; ring
  rw [e, weightLt_iff_mem_restrictSupport]
  refine add_mem ?_ (weightLt_iff_mem_restrictSupport.mp (weightLt_linearSubst hg (weightLt_map φ hy)))
  intro γ hγ
  have := hasDiagonalLeadingTerm_linearSubst_monomial hg N α γ hγ
  exact ⟨this.1.trans hα, this.2 hα⟩

end Desingularization.SemistableReduction.AnalyticFrames.DiagonalLeadingTerm

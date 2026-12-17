import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.CoordinateFrame
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LowWeightComposition
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AnalyticFrame

variable {M : ℕ} {R : Type u} [CommRing R]

lemma totalDegree_le_iff {P : MvPolynomial (Fin M) R} {N : ℕ} :
    P.totalDegree ≤ N ↔ ∀ s ∈ P.support, s.degree ≤ N := by
  unfold totalDegree; rw [Finset.sup_le_iff]; rfl

def Swapped (N w : ℕ) : Set (Fin M →₀ ℕ) := {s | s.degree ≤ N ∧ weight N s < w}

lemma weight_lt_iff {N w : ℕ} {G : MvPolynomial (Fin M) R} :
    WeightLt N w G ↔ G ∈ restrictSupport R (Swapped N w) := by
  rw [mem_restrictSupport_iff, WeightLt, totalDegree_le_iff]
  constructor
  · rintro ⟨h1, h2⟩ s hs; exact ⟨h1 s hs, h2 s hs⟩
  · intro h; exact ⟨fun s hs => (h hs).1, fun s hs => (h hs).2⟩

lemma weight_add (N : ℕ) (a b : Fin M →₀ ℕ) : weight N (a + b) = weight N a + weight N b := by
  unfold weight; exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

lemma weight_single (N : ℕ) (a : Fin M) (k : ℕ) : weight N (Finsupp.single a k) = k * (N+1)^(a:ℕ) := by
  unfold weight; exact Finsupp.sum_single_index (zero_mul _)

noncomputable def Degrees (g : Matrix (Fin M) (Fin M) R) (β : Fin M →₀ ℕ) : R := ∏ a, g a a ^ β a

lemma degree_add (g : Matrix (Fin M) (Fin M) R) (β β' : Fin M →₀ ℕ) :
    Degrees g (β + β') = Degrees g β * Degrees g β' := by
  simp [Degrees, pow_add, Finset.prod_mul_distrib]

lemma degree_zero (g : Matrix (Fin M) (Fin M) R) : Degrees g 0 = 1 := by simp [Degrees]

lemma degree_single (g : Matrix (Fin M) (Fin M) R) (a : Fin M) (k : ℕ) :
    Degrees g (Finsupp.single a k) = g a a ^ k := by
  unfold Degrees
  rw [Finset.prod_eq_single a]
  · simp
  · intro c _ hc; simp [Ne.symm hc]
  · simp

def IsAdmissible (g : Matrix (Fin M) (Fin M) R) (N : ℕ) (β : Fin M →₀ ℕ) (f : MvPolynomial (Fin M) R) : Prop :=
  ∀ γ ∈ (f - C (Degrees g β) * monomial β 1).support,
    γ.degree ≤ β.degree ∧ (β.degree ≤ N → weight N γ < weight N β)

lemma support_monomial_subset (β : Fin M →₀ ℕ) (c : R) :
    ∀ γ ∈ (C c * monomial β (1 : R)).support, γ = β := by
  intro γ hγ
  rw [C_mul_monomial, mul_one] at hγ
  exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγ)

lemma lowWeight_le {g : Matrix (Fin M) (Fin M) R} {N : ℕ} {β : Fin M →₀ ℕ} {f : MvPolynomial (Fin M) R}
    (h : IsAdmissible g N β f) : ∀ γ ∈ f.support, γ.degree ≤ β.degree ∧ (β.degree ≤ N → weight N γ ≤ weight N β) := by
  classical
  intro γ hγ
  have hf : f = (f - C (Degrees g β) * monomial β 1) + C (Degrees g β) * monomial β 1 := by ring
  rw [hf] at hγ
  rcases Finset.mem_union.mp (support_add hγ) with h1 | h1
  · exact ⟨(h γ h1).1, fun hN => ((h γ h1).2 hN).le⟩
  · rw [support_monomial_subset β _ γ h1]; exact ⟨le_rfl, fun _ => le_rfl⟩

lemma lowWeight_mul {g : Matrix (Fin M) (Fin M) R} {N : ℕ} {β β' : Fin M →₀ ℕ}
    {f h : MvPolynomial (Fin M) R} (hf : IsAdmissible g N β f) (hh : IsAdmissible g N β' h) :
    IsAdmissible g N (β + β') (f * h) := by
  classical
  intro γ hγ
  have e : f * h - C (Degrees g (β + β')) * monomial (β + β') 1 =
      f * (h - C (Degrees g β') * monomial β' 1) + (f - C (Degrees g β) * monomial β 1) *
        (C (Degrees g β') * monomial β' 1) := by
    rw [degree_add, ← mul_one (1 : R), ← monomial_mul, C_mul]; ring
  rw [e] at hγ
  have hd : (β + β').degree = β.degree + β'.degree := map_add _ _ _
  rw [hd, weight_add]
  rcases Finset.mem_union.mp (support_add hγ) with h1 | h1
  · obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h1)
    have a1 := lowWeight_le hf x hx
    have a2 := hh y hy
    rw [map_add, weight_add]
    refine ⟨by omega, fun hN => ?_⟩
    have := a1.2 (by omega); have := a2.2 (by omega); omega
  · obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h1)
    have a1 := hf x hx
    rw [support_monomial_subset β' _ y hy, map_add, weight_add]
    refine ⟨by omega, fun hN => ?_⟩
    have := a1.2 (by omega); omega

lemma lowWeight_one (g : Matrix (Fin M) (Fin M) R) (N : ℕ) : IsAdmissible g N 0 (1 : MvPolynomial (Fin M) R) := by
  intro γ hγ; simp [degree_zero] at hγ

lemma substitution_X_sub_diagonal_eq_sum {g : Matrix (Fin M) (Fin M) R} (hg : IsTriangular g) (a : Fin M) :
    substitution g (X a) - C (Degrees g (Finsupp.single a 1)) * monomial (Finsupp.single a 1) 1 =
      ∑ l, if l < a then C (g a l) * X l else 0 := by
  classical
  rw [degree_single, pow_one, ← X, substitution, aeval_X]
  have : ∀ l, C (g a l) * (X l : MvPolynomial (Fin M) R) =
      (if l < a then C (g a l) * X l else 0) + (if l = a then C (g a a) * X a else 0) := by
    intro l
    rcases lt_trichotomy l a with h | h | h
    · simp [h, h.ne]
    · subst h; simp
    · simp [not_lt.mpr h.le, h.ne', hg a l h]
  rw [Finset.sum_congr rfl (fun l _ => this l), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

lemma lowWeight_X {g : Matrix (Fin M) (Fin M) R} (hg : IsTriangular g) (N : ℕ) (a : Fin M) :
    IsAdmissible g N (Finsupp.single a 1) (substitution g (X a)) := by
  classical
  intro γ hγ
  rw [substitution_X_sub_diagonal_eq_sum hg] at hγ
  obtain ⟨l, -, hl⟩ := Finset.mem_biUnion.mp (support_sum hγ)
  by_cases hla : l < a
  · rw [if_pos hla] at hl
    have := support_monomial_subset (Finsupp.single l 1) (g a l) γ hl
    subst this
    refine ⟨by simp, fun hN => ?_⟩
    simp only [Finsupp.degree_single] at hN
    rw [weight_single, weight_single, one_mul, one_mul]
    exact Nat.pow_lt_pow_right (by omega) hla
  · rw [if_neg hla] at hl; simp at hl

lemma lowWeight_pow {g : Matrix (Fin M) (Fin M) R} (hg : IsTriangular g) (N : ℕ) (a : Fin M) (k : ℕ) :
    IsAdmissible g N (Finsupp.single a k) (substitution g (X a) ^ k) := by
  induction k with
  | zero => simpa using lowWeight_one g N
  | succ k ih =>
    rw [pow_succ, show Finsupp.single a (k+1) = Finsupp.single a k + Finsupp.single a 1 by
      rw [Finsupp.single_add]]
    exact lowWeight_mul ih (lowWeight_X hg N a)

lemma lowWeight_monomial {g : Matrix (Fin M) (Fin M) R} (hg : IsTriangular g) (N : ℕ) (β : Fin M →₀ ℕ) :
    IsAdmissible g N β (substitution g (monomial β 1)) := by
  induction β using Finsupp.induction with
  | zero => simpa using lowWeight_one g N
  | single_add a b f _ _ ih =>
    rw [← mul_one (1 : R), ← monomial_mul, map_mul, ← X_pow_eq_monomial, map_pow]
    exact lowWeight_mul (lowWeight_pow hg N a b) ih

lemma exists_mem_support_of_mem_support_substitution (g : Matrix (Fin M) (Fin M) R) (G : MvPolynomial (Fin M) R) :
    ∀ γ ∈ (substitution g G).support, ∃ β ∈ G.support, γ ∈ (substitution g (monomial β 1)).support := by
  classical
  intro γ hγ
  have e : substitution g G = ∑ β ∈ G.support, C (coeff β G) * substitution g (monomial β 1) := by
    conv_lhs => rw [G.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← mul_one (coeff β G), ← C_mul_monomial, map_mul, mul_one]
    simp [substitution]
  rw [mem_support_iff, e, coeff_sum] at hγ
  obtain ⟨β, hβ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hγ
  rw [coeff_C_mul] at hne
  exact ⟨β, hβ, mem_support_iff.mpr (right_ne_zero_of_mul hne)⟩

lemma substitution_of_isTriangular {g : Matrix (Fin M) (Fin M) R} (hg : IsTriangular g) {N w : ℕ} {G : MvPolynomial (Fin M) R}
    (h : WeightLt N w G) : WeightLt N w (substitution g G) := by
  rw [weight_lt_iff] at h ⊢
  intro γ hγ
  obtain ⟨β, hβ, hγ'⟩ := exists_mem_support_of_mem_support_substitution g G γ hγ
  have hb := h hβ
  have := lowWeight_le (lowWeight_monomial hg N β) γ hγ'
  exact ⟨this.1.trans hb.1, (this.2 hb.1).trans_lt hb.2⟩

lemma weight_lt_map {κ : Type u} [CommRing κ] (φ : κ →+* R) {N w : ℕ} {G : MvPolynomial (Fin M) κ}
    (h : WeightLt N w G) : WeightLt N w (map φ G) := by
  rw [weight_lt_iff] at h ⊢
  exact fun γ hγ => h (support_map_subset φ G hγ)

lemma weight_lt_leading {κ : Type u} [CommRing κ] (φ : κ →+* R) {g : Matrix (Fin M) (Fin M) R} (hg : IsTriangular g)
    {N : ℕ} {α : Fin M →₀ ℕ} (hα : α.degree ≤ N) {y : MvPolynomial (Fin M) κ}
    (hy : WeightLt N (weight N α) (y - monomial α 1)) :
    WeightLt N (weight N α) (substitution g (map φ y) - C (Degrees g α) * monomial α 1) := by
  have e0 : map φ y = monomial α 1 + map φ (y - monomial α 1) := by
    rw [map_sub, map_monomial, φ.map_one]; ring
  have e : substitution g (map φ y) - C (Degrees g α) * monomial α 1 =
      (substitution g (monomial α 1) - C (Degrees g α) * monomial α 1) + substitution g (map φ (y - monomial α 1)) := by
    conv_lhs => rw [e0]
    rw [map_add]; ring
  rw [e, weight_lt_iff]
  refine add_mem ?_ (weight_lt_iff.mp (substitution_of_isTriangular hg (weight_lt_map φ hy)))
  intro γ hγ
  have := lowWeight_monomial hg N α γ hγ
  exact ⟨this.1.trans hα, this.2 hα⟩

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.LowWeightComposition

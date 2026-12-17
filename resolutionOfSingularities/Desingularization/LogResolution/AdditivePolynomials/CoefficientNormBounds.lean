import Desingularization.LogResolution.AdditivePolynomials.CoefficientwiseCoefficient
universe u
namespace Desingularization.LogResolution.AnalyticFrames.ReducedConstants

open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

section
variable {M : ℕ} {κ : Type u} [Field κ] {N a b : ℕ} {G H : MvPolynomial (Fin M) κ}

lemma weightLt_zero : WeightLt N a (0 : MvPolynomial (Fin M) κ) := ⟨by simp, by simp⟩

lemma weightLt_add (hG : WeightLt N a G) (hH : WeightLt N a H) : WeightLt N a (G + H) :=
  ⟨(totalDegree_add G H).trans (max_le hG.1 hH.1), fun α hα => by
    rcases Finset.mem_union.1 (support_add hα) with h | h
    exacts [hG.2 α h, hH.2 α h]⟩

lemma weightLt_neg (hG : WeightLt N a G) : WeightLt N a (-G) :=
  ⟨by rw [totalDegree_neg]; exact hG.1, fun α hα => hG.2 α (by rwa [support_neg] at hα)⟩

lemma weightLt_C_mul (c : κ) (hG : WeightLt N a G) : WeightLt N a (C c * G) := by
  rw [← smul_eq_C_mul]
  exact ⟨(totalDegree_smul_le c G).trans hG.1, fun α hα => hG.2 α (support_smul hα)⟩

lemma weightLt_mono (h : a ≤ b) (hG : WeightLt N a G) : WeightLt N b G :=
  ⟨hG.1, fun α hα => lt_of_lt_of_le (hG.2 α hα) h⟩

lemma weightLt_monomial {α : Fin M →₀ ℕ} (hd : α.degree ≤ N) (hw : monomialWeight N α < a) :
    WeightLt N a (monomial α (1 : κ)) := by
  classical
  refine ⟨?_, fun α' hα' => ?_⟩
  · rw [totalDegree_monomial _ one_ne_zero]; exact hd
  · rw [Finset.mem_singleton.1 (support_monomial_subset hα')]; exact hw

lemma weightLt_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin M) κ) (h : ∀ i ∈ s, WeightLt N a (f i)) :
    WeightLt N a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (weightLt_zero : WeightLt N a (0 : MvPolynomial (Fin M) κ))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact weightLt_add (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end

lemma eq_zero_of_sum_C_mul_basis_mem {M : ℕ} {κ : Type u} [Field κ] {I : Ideal (MvPolynomial (Fin M) κ)}
    {Cb : Subalgebra κ (MvPolynomial (Fin M) κ)} (F : WeightEchelonBasis I Cb) (c : Fin F.m → κ)
    (h : ∑ i, C (c i) * F.y i ∈ I) : c = 0 := by
  classical
  by_contra hc
  have hne : (Finset.univ.filter fun i => c i ≠ 0).Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
    exact ⟨i, by simpa using hi⟩
  set i₀ := (Finset.univ.filter fun i => c i ≠ 0).max' hne
  have hi₀ : c i₀ ≠ 0 := by
    have := Finset.max'_mem _ hne; simpa using this
  have hgt : ∀ i, i₀ < i → c i = 0 := by
    intro i hi; by_contra h'
    exact absurd (Finset.le_max' _ i (by simpa using h')) (not_le.2 hi)
  set a := monomialWeight F.N (F.α i₀)
  set G : MvPolynomial (Fin M) κ := -((F.y i₀ - monomial (F.α i₀) 1) +
    ∑ i ∈ Finset.univ.filter (· < i₀), C (c i / c i₀) * F.y i)
  have hG : WeightLt F.N a G := by
    refine weightLt_neg (weightLt_add (F.lead i₀) (weightLt_sum _ _ fun i hi => weightLt_C_mul _ ?_))
    have hi : i < i₀ := by simpa using hi
    have hw : monomialWeight F.N (F.α i) < a := F.mono hi
    have : F.y i = monomial (F.α i) 1 + (F.y i - monomial (F.α i) 1) := by ring
    rw [this]
    exact weightLt_add (weightLt_monomial (F.deg i) hw) (weightLt_mono hw.le (F.lead i))
  have hterm : ∀ i, C (c i₀)⁻¹ * (C (c i) * F.y i) =
      (if i < i₀ then C (c i / c i₀) * F.y i else 0) + (if i = i₀ then F.y i₀ else 0) := by
    intro i
    rcases lt_trichotomy i i₀ with hlt | heq | hgt'
    · rw [if_pos hlt, if_neg hlt.ne, add_zero, ← mul_assoc, ← map_mul, div_eq_mul_inv, mul_comm (c i)]
    · subst heq
      rw [if_neg (lt_irrefl _), if_pos rfl, zero_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hi₀,
        map_one, one_mul]
    · rw [if_neg (not_lt.2 hgt'.le), if_neg hgt'.ne', hgt i hgt', map_zero, zero_mul, mul_zero, add_zero]
  have hmem : monomial (F.α i₀) 1 - G = C (c i₀)⁻¹ * ∑ i, C (c i) * F.y i := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ i₀, if_pos (Finset.mem_univ _), ← Finset.sum_filter]
    simp only [G]; ring
  exact F.min i₀ G hG (hmem ▸ I.mul_mem_left _ h)

lemma map_linearSubst {m : ℕ} {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (g : Matrix (Fin m) (Fin m) R) (G : MvPolynomial (Fin m) R) :
    map f (linearSubst g G) = linearSubst (g.map f) (map f G) := by
  induction G using MvPolynomial.induction_on with
  | C r => simp [linearSubst, algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p a hp =>
    rw [map_mul, map_mul, map_mul, hp, map_X]
    simp [linearSubst, map_sum]

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_sum_lt_of_forall_lt {ι : Type*} (s : Finset ι) (t : ι → P) {c : ℝ} (hc : 0 < c) (h : ∀ i ∈ s, ‖t i‖ < c) :
    ‖∑ i ∈ s, t i‖ < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma norm_sum_le_of_forall_le {ι : Type*} (s : Finset ι) (t : ι → P) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i ∈ s, ‖t i‖ ≤ c) :
    ‖∑ i ∈ s, t i‖ ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

def CoeffsNormLtOne (f : PowerSeries P) : Prop := ∀ n, ‖PowerSeries.coeff n f‖ < 1

def CoeffsNormLeOne (f : PowerSeries P) : Prop := ∀ n, ‖PowerSeries.coeff n f‖ ≤ 1

lemma coeffsNormLtOne_add {f g : PowerSeries P} (hf : CoeffsNormLtOne f) (hg : CoeffsNormLtOne g) : CoeffsNormLtOne (f + g) := fun n => by
  rw [map_add]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hf n) (hg n))

lemma coeffsNormLtOne_mul_of_coeffsNormLeOne {f g : PowerSeries P} (hf : CoeffsNormLtOne f) (hg : CoeffsNormLeOne g) : CoeffsNormLtOne (f * g) := fun n => by
  rw [PowerSeries.coeff_mul]
  refine norm_sum_lt_of_forall_lt _ _ one_pos fun x _ => ?_
  rw [norm_mul]
  calc ‖PowerSeries.coeff x.1 f‖ * ‖PowerSeries.coeff x.2 g‖ ≤ ‖PowerSeries.coeff x.1 f‖ * 1 :=
        mul_le_mul_of_nonneg_left (hg _) (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact hf _

end

end Desingularization.LogResolution.AnalyticFrames.ReducedConstants

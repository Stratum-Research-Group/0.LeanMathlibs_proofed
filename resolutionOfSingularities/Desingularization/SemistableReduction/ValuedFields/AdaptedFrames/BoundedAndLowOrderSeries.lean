import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.CoefficientNormalization
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CorrectionMatrix

open MvPolynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

section
variable {M : ℕ} {κ : Type u} [Field κ] {N a b : ℕ} {G H : MvPolynomial (Fin M) κ}

lemma isLowOrder_zero : WeightLt N a (0 : MvPolynomial (Fin M) κ) := ⟨by simp, by simp⟩

lemma isLowOrder_add (hG : WeightLt N a G) (hH : WeightLt N a H) : WeightLt N a (G + H) :=
  ⟨(totalDegree_add G H).trans (max_le hG.1 hH.1), fun α hα => by
    rcases Finset.mem_union.1 (support_add hα) with h | h
    exacts [hG.2 α h, hH.2 α h]⟩

lemma isLowOrder_neg (hG : WeightLt N a G) : WeightLt N a (-G) :=
  ⟨by rw [totalDegree_neg]; exact hG.1, fun α hα => hG.2 α (by rwa [support_neg] at hα)⟩

lemma isLowOrder_C_mul (c : κ) (hG : WeightLt N a G) : WeightLt N a (C c * G) := by
  rw [← smul_eq_C_mul]
  exact ⟨(totalDegree_smul_le c G).trans hG.1, fun α hα => hG.2 α (support_smul hα)⟩

lemma isLowOrder_mono (h : a ≤ b) (hG : WeightLt N a G) : WeightLt N b G :=
  ⟨hG.1, fun α hα => lt_of_lt_of_le (hG.2 α hα) h⟩

lemma isLowOrder_monomial {α : Fin M →₀ ℕ} (hd : α.degree ≤ N) (hw : weight N α < a) :
    WeightLt N a (MvPolynomial.monomial α (1 : κ)) := by
  classical
  refine ⟨?_, fun α' hα' => ?_⟩
  · rw [totalDegree_monomial _ one_ne_zero]; exact hd
  · rw [Finset.mem_singleton.1 (support_monomial_subset hα')]; exact hw

lemma isLowOrder_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin M) κ) (h : ∀ i ∈ s, WeightLt N a (f i)) :
    WeightLt N a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isLowOrder_zero : WeightLt N a (0 : MvPolynomial (Fin M) κ))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact isLowOrder_add (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end

lemma coeffRepresentation_unique {M : ℕ} {κ : Type u} [Field κ] {I : Ideal (MvPolynomial (Fin M) κ)}
    {Cb : Subalgebra κ (MvPolynomial (Fin M) κ)} (F : CoordinateFrame I Cb) (c : Fin F.m → κ)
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
  set a := weight F.N (F.α i₀)
  set G : MvPolynomial (Fin M) κ := -((F.y i₀ - MvPolynomial.monomial (F.α i₀) 1) +
    ∑ i ∈ Finset.univ.filter (· < i₀), C (c i / c i₀) * F.y i)
  have hG : WeightLt F.N a G := by
    refine isLowOrder_neg (isLowOrder_add (F.lead i₀) (isLowOrder_sum _ _ fun i hi => isLowOrder_C_mul _ ?_))
    have hi : i < i₀ := by simpa using hi
    have hw : weight F.N (F.α i) < a := F.mono hi
    have : F.y i = MvPolynomial.monomial (F.α i) 1 + (F.y i - MvPolynomial.monomial (F.α i) 1) := by ring
    rw [this]
    exact isLowOrder_add (isLowOrder_monomial (F.deg i) hw) (isLowOrder_mono hw.le (F.lead i))
  have hterm : ∀ i, C (c i₀)⁻¹ * (C (c i) * F.y i) =
      (if i < i₀ then C (c i / c i₀) * F.y i else 0) + (if i = i₀ then F.y i₀ else 0) := by
    intro i
    rcases lt_trichotomy i i₀ with hlt | heq | hgt'
    · rw [if_pos hlt, if_neg hlt.ne, add_zero, ← mul_assoc, ← map_mul, div_eq_mul_inv, mul_comm (c i)]
    · subst heq
      rw [if_neg (lt_irrefl _), if_pos rfl, zero_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hi₀,
        map_one, one_mul]
    · rw [if_neg (not_lt.2 hgt'.le), if_neg hgt'.ne', hgt i hgt', map_zero, zero_mul, mul_zero, add_zero]
  have hmem : MvPolynomial.monomial (F.α i₀) 1 - G = C (c i₀)⁻¹ * ∑ i, C (c i) * F.y i := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ i₀, if_pos (Finset.mem_univ _), ← Finset.sum_filter]
    simp only [G]; ring
  exact F.min i₀ G hG (hmem ▸ I.mul_mem_left _ h)

lemma map_substitution {m : ℕ} {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (g : Matrix (Fin m) (Fin m) R) (G : MvPolynomial (Fin m) R) :
    map f (substitution g G) = substitution (g.map f) (map f G) := by
  induction G using MvPolynomial.induction_on with
  | C r => simp [substitution, algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p a hp =>
    rw [map_mul, map_mul, map_mul, hp, map_X]
    simp [substitution, map_sum]

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_sum_lt {ι : Type*} (s : Finset ι) (t : ι → P) {c : ℝ} (hc : 0 < c) (h : ∀ i ∈ s, ‖t i‖ < c) :
    ‖∑ i ∈ s, t i‖ < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma norm_sum_le {ι : Type*} (s : Finset ι) (t : ι → P) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i ∈ s, ‖t i‖ ≤ c) :
    ‖∑ i ∈ s, t i‖ ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

def seriesSum (f : PowerSeries P) : Prop := ∀ n, ‖PowerSeries.coeff n f‖ < 1

def supNormBound (f : PowerSeries P) : Prop := ∀ n, ‖PowerSeries.coeff n f‖ ≤ 1

lemma isSmall_add {f g : PowerSeries P} (hf : seriesSum f) (hg : seriesSum g) : seriesSum (f + g) := fun n => by
  rw [map_add]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hf n) (hg n))

lemma isSmall_mul_isBounded {f g : PowerSeries P} (hf : seriesSum f) (hg : supNormBound g) : seriesSum (f * g) := fun n => by
  rw [PowerSeries.coeff_mul]
  refine norm_sum_lt _ _ one_pos fun x _ => ?_
  rw [norm_mul]
  calc ‖PowerSeries.coeff x.1 f‖ * ‖PowerSeries.coeff x.2 g‖ ≤ ‖PowerSeries.coeff x.1 f‖ * 1 :=
        mul_le_mul_of_nonneg_left (hg _) (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact hf _

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CorrectionMatrix

import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularQuotientOfLinearIndependent
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularLocalizationPolynomial
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularLaurentLocalization

open IsLocalRing

theorem sup_span_sq_le {B : Type*} [CommRing B] (M : Ideal B) (y : B) :
    (M ⊔ Ideal.span {y}) ^ 2 ≤ M * (M ⊔ Ideal.span {y}) ⊔ Ideal.span {y ^ 2} := by
  have h1 : (M ⊔ Ideal.span {y}) * (M ⊔ Ideal.span {y}) =
      M * (M ⊔ Ideal.span {y}) ⊔ Ideal.span {y} * (M ⊔ Ideal.span {y}) := Ideal.sup_mul _ _ _
  have h3 : Ideal.span {y} * M ≤ M * (M ⊔ Ideal.span {y}) := by
    rw [mul_comm]
    exact Ideal.mul_mono_right le_sup_right
  have h2 : Ideal.span {y} * (M ⊔ Ideal.span {y}) ≤
      M * (M ⊔ Ideal.span {y}) ⊔ Ideal.span {y ^ 2} := by
    rw [Ideal.mul_sup, Ideal.span_singleton_mul_span_singleton, ← sq]
    exact sup_le_sup h3 le_rfl
  rw [sq, h1]
  exact sup_le le_sup_left h2

theorem mem_mul_sup_span_of_mem_sq {B : Type*} [CommRing B] (M : Ideal B) [hM : M.IsPrime] (y : B)
    {z : B} (hzM : z ∈ M) (hz : z ∈ (M ⊔ Ideal.span {y}) ^ 2) :
    z ∈ M * (M ⊔ Ideal.span {y}) := by
  have hyn : y ∈ M ⊔ Ideal.span {y} := Ideal.mem_sup_right (Ideal.mem_span_singleton_self y)
  obtain ⟨w, hw, t, ht, rfl⟩ := Submodule.mem_sup.mp (sup_span_sq_le M y hz)
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp ht
  refine Ideal.add_mem _ hw ?_
  have hwM : w ∈ M := Ideal.mul_le_left hw
  have hdM : d * y ^ 2 ∈ M := by simpa using M.sub_mem hzM hwM
  by_cases hy : y ∈ M
  · have e : d * y ^ 2 = y * (d * y) := by ring
    rw [e]
    exact Ideal.mul_mem_mul hy (Ideal.mul_mem_left _ d hyn)
  · have hd : d ∈ M :=
      (hM.mem_or_mem hdM).resolve_right (fun h => hy (hM.mem_of_pow_mem 2 h))
    exact Ideal.mul_mem_mul hd (Ideal.pow_mem_of_mem _ hyn 2 two_pos)

theorem mem_sup_span_of_add_mul_mem_sq {B : Type*} [CommRing B] (M : Ideal B) [hM : M.IsPrime] (y : B) (hy : y ∉ M)
    {x c : B} (hx : x ∈ M) (h : x + c * y ∈ (M ⊔ Ideal.span {y}) ^ 2) :
    c ∈ M ⊔ Ideal.span {y} := by
  obtain ⟨w, hw, t, ht, he⟩ := Submodule.mem_sup.mp (sup_span_sq_le M y h)
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp ht
  have hwM : w ∈ M := Ideal.mul_le_left hw
  have h1 : y * (c - d * y) ∈ M := by
    have e : y * (c - d * y) = w - x := by linear_combination -he
    rw [e]
    exact M.sub_mem hwM hx
  have h2 : c - d * y ∈ M := (hM.mem_or_mem h1).resolve_left hy
  have e2 : c = (c - d * y) + d * y := by ring
  rw [e2]
  exact Ideal.add_mem _ (Ideal.mem_sup_left h2)
    (Ideal.mul_mem_left _ d (Ideal.mem_sup_right (Ideal.mem_span_singleton_self y)))

theorem mem_maximalIdeal_of_sum_mul_eq_zero {A : Type*} [CommRing A] [IsLocalRing A] {ι : Type*} [Fintype ι]
    (f : ι → A) (hf : ∀ i, f i ∈ maximalIdeal A)
    (hli : LinearIndependent (ResidueField A) (fun i => (maximalIdeal A).toCotangent ⟨f i, hf i⟩))
    (a : ι → A) (h : ∑ i, f i * a i = 0) : ∀ i, a i ∈ maximalIdeal A := by
  intro i
  have h0 : ∑ j, a j • (⟨f j, hf j⟩ : maximalIdeal A) = 0 := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul, ZeroMemClass.coe_zero]
    rw [← h]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  have hs : ∑ j, residue A (a j) • (maximalIdeal A).toCotangent ⟨f j, hf j⟩ = 0 := by
    have key : ∀ j, residue A (a j) • (maximalIdeal A).toCotangent ⟨f j, hf j⟩ =
        (maximalIdeal A).toCotangent (a j • ⟨f j, hf j⟩) := fun j => by
      rw [map_smul, ← ResidueField.algebraMap_eq, algebraMap_smul]
    simp only [key, ← map_sum, h0, map_zero]
  have hz := Fintype.linearIndependent_iff.mp hli _ hs i
  exact (residue_eq_zero_iff _).mp hz

theorem linearIndependent_toCotangent_of_coeff_mem {B : Type*} [CommRing B] [IsLocalRing B] {ι : Type*} [Fintype ι] (v : ι → B)
    (hv : ∀ i, v i ∈ maximalIdeal B)
    (H : ∀ c : ι → B, ∑ i, c i * v i ∈ maximalIdeal B ^ 2 → ∀ i, c i ∈ maximalIdeal B) :
    LinearIndependent (ResidueField B) (fun i => (maximalIdeal B).toCotangent ⟨v i, hv i⟩) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  choose c hc using fun j => residue_surjective (R := B) (g j)
  have hmem : ∑ j, c j * v j ∈ maximalIdeal B :=
    Ideal.sum_mem _ (fun j _ => Ideal.mul_mem_left _ _ (hv j))
  have hz : (maximalIdeal B).toCotangent ⟨∑ j, c j * v j, hmem⟩ = 0 := by
    have e : (⟨∑ j, c j * v j, hmem⟩ : maximalIdeal B) = ∑ j, c j • ⟨v j, hv j⟩ := by
      apply Subtype.ext
      simp
    rw [e, map_sum, ← hg]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_smul, ← hc j, ← ResidueField.algebraMap_eq, algebraMap_smul]
  have h2 := H c ((Ideal.toCotangent_eq_zero _ _).mp hz) i
  rw [← hc i]
  exact (residue_eq_zero_iff _).mpr h2

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularLaurentLocalization

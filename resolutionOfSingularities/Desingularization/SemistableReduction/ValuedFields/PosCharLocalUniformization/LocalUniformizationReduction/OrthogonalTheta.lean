import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.AffineChartOfCenter
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

def IsOrthogonalTheta {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) {r s : ℕ}
    (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω) : Prop :=
  ∃ m : ℕ, 0 < m ∧ (∀ c : Fin m → Ω, (∀ i, c i ∈ InitialDivisor C x W) →
      w (∑ i, c i * θ ^ (i : ℕ)) = Finset.univ.sup fun i => w (c i)) ∧
    ∃ P : Polynomial (MvPolynomial (Fin s) (valuationRing C w)), P.natDegree = m ∧
      w (MvPolynomial.aeval W P.leadingCoeff) = 1 ∧ (P.map (MvPolynomial.aeval W).toRingHom).eval θ = 0

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω} {r s : ℕ}
  {x x' : Fin r → Ω} {W : Fin s → Ω} {θ : Ω} {π : C}

theorem aeval_mem_adjoin (q : MvPolynomial (Fin s) (valuationRing C w)) : MvPolynomial.aeval W q ∈ AffineChartOfValuationCenter w C W := by
  rw [AffineChartOfValuationCenter, Algebra.adjoin_range_eq_range_aeval]; exact ⟨q, rfl⟩

theorem mem_span_baseRing {m : ℕ} (hm : 0 < m) (P : Polynomial (MvPolynomial (Fin s) (valuationRing C w))) (hdeg : P.natDegree = m)
    (hLC : w (MvPolynomial.aeval W P.leadingCoeff) = 1) (hroot : (P.map (MvPolynomial.aeval W).toRingHom).eval θ = 0)
    {g : Ω} (hg : g ∈ BaseRing w C W θ) :
    g ∈ Submodule.span (valuationCenterSubset (AffineChartOfValuationCenter w C W)) (Set.range fun j : Fin m => θ ^ (j : ℕ)) := by
  set S := valuationCenterSubset (AffineChartOfValuationCenter w C W)
  set M := Submodule.span S (Set.range fun j : Fin m => θ ^ (j : ℕ))
  have hMulMem : ∀ z ∈ S, ∀ y ∈ M, z * y ∈ M := fun z hz y hy => M.smul_mem (⟨z, hz⟩ : S) hy
  have hpow : ∀ j < m, θ ^ j ∈ M := fun j hj => Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
  set φ := (MvPolynomial.aeval (R := valuationRing C w) W).toRingHom
  set u := φ (P.coeff m)
  have hu : w u = 1 := by rw [← hLC, Polynomial.leadingCoeff, hdeg]; rfl
  have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hu; exact zero_ne_one hu
  have huS : u⁻¹ ∈ S := center_inv (mem_center_of_mem (aeval_mem_adjoin _)) hu
  have hθm : θ ^ m ∈ M := by
    have hn : (P.map φ).natDegree < m + 1 := lt_of_le_of_lt Polynomial.natDegree_map_le (by omega)
    have h := hroot
    rw [Polynomial.eval_eq_sum_range' hn, Finset.sum_range_succ] at h
    simp only [Polynomial.coeff_map] at h
    have h3 : ∑ j ∈ Finset.range m, φ (P.coeff j) * θ ^ j = -(u * θ ^ m) := eq_neg_of_add_eq_zero_left h
    have e : θ ^ m = ∑ j ∈ Finset.range m, (-u⁻¹ * φ (P.coeff j)) * θ ^ j := by
      have h4 : ∑ j ∈ Finset.range m, (-u⁻¹ * φ (P.coeff j)) * θ ^ j =
          -u⁻¹ * ∑ j ∈ Finset.range m, φ (P.coeff j) * θ ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [h4, h3]
      field_simp
    rw [e]
    exact sum_mem fun j hj => hMulMem _ (mul_mem (neg_mem huS) (mem_center_of_mem (aeval_mem_adjoin _))) _
      (hpow j (Finset.mem_range.1 hj))
  have hθM : ∀ y ∈ M, θ * y ∈ M := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      rw [← pow_succ']
      by_cases hj : (j : ℕ) + 1 < m
      · exact hpow _ hj
      · rw [show (j : ℕ) + 1 = m by omega]; exact hθm
    | zero => rw [mul_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact M.smul_mem c ha
  have hB0 : ∀ y ∈ M, g * y ∈ M := by
    induction hg using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with ⟨l, rfl⟩ | hz
      · exact hMulMem _ (mem_center_of_mem (Algebra.subset_adjoin (Set.mem_range_self l)))
      · rw [Set.mem_singleton_iff.1 hz]; exact hθM
    | algebraMap c => exact hMulMem _ (mem_center_of_mem ((AffineChartOfValuationCenter w C W).algebraMap_mem c))
    | add a b _ _ ha hb => intro y hy; rw [add_mul]; exact add_mem (ha y hy) (hb y hy)
    | mul a b _ _ ha hb => intro y hy; rw [mul_assoc]; exact ha _ (hb y hy)
  have h1 := hB0 1 (by simpa using hpow 0 hm)
  rwa [mul_one] at h1

theorem baseRing_le_fullChart (hsh : IsSemistableShape w C x W θ) (hP : IsOrthogonalTheta w C x W θ) {g : Ω} (hg : g ∈ BaseRing w C W θ)
    (hg1 : w g < 1) : LocalUniformizationGeneral w C (LocalizedCoordinateRing w C π x' W θ) g := by
  classical
  obtain ⟨m, hm, horth, P, hdeg, hLC, hroot⟩ := hP
  obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (mem_span_baseRing hm P hdeg hLC hroot hg)
  have he' : g = ∑ j, (e j : Ω) * θ ^ (j : ℕ) := by rw [← he]; rfl
  have hE : ∀ j, (e j : Ω) ∈ InitialDivisor C x W := fun j => by
    obtain ⟨a, ha, d, hd, -, hq⟩ := (e j).2
    rw [hq]; exact div_mem (adjoin_le_extensionSubfield ha) (adjoin_le_extensionSubfield hd)
  have hw := horth (fun j => (e j : Ω)) hE
  rw [← he'] at hw
  have hadd : ∀ a ∈ LocalizedCoordinateRing w C π x' W θ, ∀ b ∈ LocalizedCoordinateRing w C π x' W θ, a + b ∈ LocalizedCoordinateRing w C π x' W θ := fun a ha b hb => center_add ha hb
  have hsm : ∀ c : C, w (algebraMap C Ω c) ≤ 1 → ∀ a ∈ LocalizedCoordinateRing w C π x' W θ, algebraMap C Ω c * a ∈ LocalizedCoordinateRing w C π x' W θ :=
    fun c hc a ha => center_mul (mem_center_of_mem
      ((BlowupChartRing w C π x' W θ).algebraMap_mem (⟨c, (Valuation.mem_integer_iff _ _).2 hc⟩ : valuationRing C w))) ha
  rw [he']
  refine Finset.sum_induction _ (LocalUniformizationGeneral w C (LocalizedCoordinateRing w C π x' W θ)) (fun a b ha hb => add_mem_fullChart hadd hsm ha hb)
    ⟨0, by simp, 1, one_mem_center, by simp⟩ fun j _ => ?_
  obtain ⟨a, ha, d, hd, hd1, hq⟩ := (e j).2
  have hj1 : w (e j : Ω) < 1 := lt_of_le_of_lt (hw ▸ Finset.le_sup (f := fun i => w (e i : Ω)) (Finset.mem_univ j)) hg1
  have ha1 : w a < 1 := by rw [hq, map_div₀, hd1, div_one] at hj1; exact hj1
  obtain ⟨ϖ, hϖ, a', ha', rfl⟩ := gaussNorm_div hsh ha ha1
  refine ⟨ϖ, hϖ, a' / d * θ ^ (j : ℕ), center_mul ⟨a', baseRing_le_chartRing (adjoin_le_baseRing ha'), d, baseRing_le_chartRing (adjoin_le_baseRing hd), hd1, rfl⟩
    (mem_center_of_mem (pow_mem (show θ ∈ BlowupChartRing w C π x' W θ from Algebra.subset_adjoin (Or.inr rfl)) _)), ?_⟩
  rw [show ((e j : Ω)) = algebraMap C Ω ϖ * a' / d from hq]
  ring

theorem maximalIdeal_eq_of (hsh : IsSemistableShape w C x W θ) (hP : IsOrthogonalTheta w C x W θ) (hadm : IsAdmissible w C x π x') :
    MaximalEquality w C π x' W θ := by
  intro f hf hf1
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hf
  obtain ⟨g0, hg0, b0, b, hb0, hb, hdec⟩ := exists_decomposition hg
  have hP0 : ∏ i, x' i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => ne_zero_of_isAdmissible hsh.1.1 hadm i
  have hPpos : 0 < w (∏ i, x' i) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hP0)
  have hxz : w (chartCoordinate π x') < 1 := by rw [chartCoordinate, map_div₀]; exact (div_lt_one₀ hPpos).2 hadm.2.2.2
  have hJ : w (b0 * chartCoordinate π x' + ∑ i, b i * x' i) < 1 := by
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_le_one_of_mem_chartRing hsh hadm hb0)) hxz
    · exact w.map_sum_lt one_ne_zero fun i _ => by
        rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_le_one_of_mem_chartRing hsh hadm (hb i))) (hadm.2.1 i)
  have hg1 : w g < 1 := by rw [map_div₀, hh1, div_one] at hf1; exact hf1
  have hg01 : w g0 < 1 := by
    have e : g0 = g - (b0 * chartCoordinate π x' + ∑ i, b i * x' i) := by rw [hdec]; ring
    rw [e]; exact lt_of_le_of_lt (w.map_sub _ _) (max_lt hg1 hJ)
  obtain ⟨ϖ, hϖ, a, ha, hga⟩ := baseRing_le_fullChart (π := π) (x' := x') hsh hP hg0 hg01
  have hhi : h⁻¹ ∈ LocalizedCoordinateRing w C π x' W θ := center_inv (mem_center_of_mem hh) hh1
  refine ⟨ϖ, a * h⁻¹, b0 * h⁻¹, fun i => b i * h⁻¹, hϖ, center_mul ha hhi, center_mul (mem_center_of_mem hb0) hhi,
    fun i => center_mul (mem_center_of_mem (hb i)) hhi, ?_⟩
  have e : (∑ i, b i * x' i) * h⁻¹ = ∑ i, b i * h⁻¹ * x' i := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hdec, hga, div_eq_mul_inv, add_mul, add_mul, e]
  ring

end

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction

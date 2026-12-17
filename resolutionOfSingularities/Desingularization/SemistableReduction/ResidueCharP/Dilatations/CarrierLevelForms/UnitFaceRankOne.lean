import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LogChartFaces
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.NoetherianSpans
open scoped BigOperators NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.EtaleInclusionFlatness
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts

variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {r s : ℕ}
variable {Q : Set (k × (Fin r → ℤ))} {e : Fin r → Kˣ} {z : Fin s → K} {ξ : Subalgebra vk.integer K}

theorem exists_pow_mul_inv_mem_of_isRankOne (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hR : IsRankOneValuation ξ) {y f : K} (hy : y ∈ nonunitsIn ξ) (hy0 : y ≠ 0) (hf : f ≠ 0) :
    ∃ n : ℕ, y ^ n * f⁻¹ ∈ ξ := by
  have hle : ξ ≤ away ξ y := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hval : IsValuationSubalgebra (away ξ y) := fun x => (hR.1 x).imp (fun h => hle h) (fun h => hle h)
  rcases hR.2.2 _ hval hle with h | h
  · exfalso
    have hyi : y⁻¹ ∈ away ξ y := Algebra.subset_adjoin (Or.inr rfl)
    rw [h] at hyi
    exact hy.2 ⟨hy.1, hy0, hyi⟩
  · have hfi : f⁻¹ ∈ away ξ y := by rw [h]; trivial
    exact (hB.mem_away hy.1 hy0).1 hfi

theorem exists_isUnitIn_div_pow_of_dvd_pow {τ : K} (hτ : τ ∈ ξ) (hτ0 : τ ≠ 0) (hmax : nonunitsIn ξ ⊆ span ξ {τ}) :
    ∀ M : ℕ, ∀ x ∈ ξ, (∃ s ∈ ξ, x * s = τ ^ M) → ∃ j : ℕ, IsUnitIn ξ (x / τ ^ j) := by
  intro M
  induction M with
  | zero =>
    rintro x hx ⟨s, hs, h⟩
    refine ⟨0, ?_⟩
    rw [pow_zero] at h
    have hx0 : x ≠ 0 := left_ne_zero_of_mul_eq_one h
    rw [pow_zero, div_one]
    exact ⟨hx, hx0, by rw [inv_eq_of_mul_eq_one_right h]; exact hs⟩
  | succ M ih =>
    rintro x hx ⟨s, hs, h⟩
    by_cases hU : IsUnitIn ξ x
    · exact ⟨0, by rw [pow_zero, div_one]; exact hU⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hmax ⟨hx, hU⟩)
    have hax : x = (a : K) * τ := by rw [← ha]; rfl
    obtain ⟨j, hj⟩ := ih a a.2 ⟨s, hs, by
      apply mul_right_cancel₀ hτ0
      rw [← pow_succ, ← h, hax]; ring⟩
    refine ⟨j + 1, ?_⟩
    have : x / τ ^ (j + 1) = (a : K) / τ ^ j := by
      rw [hax, pow_succ]; field_simp
    rw [this]; exact hj

def pairPow (t : k × (Fin r → ℤ)) : ℕ → k × (Fin r → ℤ)
  | 0 => (1, 0)
  | j + 1 => pairMul t (pairPow t j)

theorem monomialTerm_pairPow (t : k × (Fin r → ℤ)) (j : ℕ) : monomialTerm e (pairPow t j) = monomialTerm e t ^ j := by
  induction j with
  | zero => rw [pow_zero]; exact monomialTerm_one (k := k) e
  | succ j ih => rw [pairPow, monomialTerm_pairMul, ih, pow_succ, mul_comm]

theorem pairPow_mem_nonzeroPairs (hQ : IsValuedMonoid vk Q) {t : k × (Fin r → ℤ)} (ht : t ∈ nonzeroPairs Q) (j : ℕ) : pairPow t j ∈ nonzeroPairs Q := by
  induction j with
  | zero => exact one_mem_nonzeroPairs hQ
  | succ j ih => exact pairMul_mem_nonzeroPairs hQ ht ih

theorem isFace_unitFace (C : ChartHypotheses vk Q e z ξ) : IsFace Q (unitFace Q e ξ) := by
  refine ⟨fun _ h => h.1, one_mem_unitFace C.mon, fun q hq q' hq' => ⟨fun h => ?_, fun h => pairMul_mem_unitFace C.mon h.1 h.2⟩⟩
  rw [unitFace, Set.mem_setOf_eq, monomialTerm_pairMul] at h
  have h1 : monomialTerm e q ∈ ξ := C.le (monomialTerm_mem_monoidTermAlgebra hq.1)
  have h2 : monomialTerm e q' ∈ ξ := C.le (monomialTerm_mem_monoidTermAlgebra hq'.1)
  obtain ⟨-, h0, hi⟩ := h.2
  refine ⟨⟨hq, h1, monomialTerm_ne_zero e hq.2, ?_⟩, ⟨hq', h2, monomialTerm_ne_zero e hq'.2, ?_⟩⟩
  · have : (monomialTerm e q)⁻¹ = monomialTerm e q' * (monomialTerm e q * monomialTerm e q')⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_comm (monomialTerm e q'), mul_assoc, mul_inv_cancel₀ (monomialTerm_ne_zero e hq'.2), mul_one]
    rw [this]; exact ξ.mul_mem h2 hi
  · have : (monomialTerm e q')⁻¹ = monomialTerm e q * (monomialTerm e q * monomialTerm e q')⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (monomialTerm_ne_zero e hq.2), one_mul]
    rw [this]; exact ξ.mul_mem h1 hi

theorem exists_isUnitIn_div_monomialTerm_of_isRankOne (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (C : ChartHypotheses vk Q e z ξ) (hPr : FacePrimesArePrime Q e ξ) (hR : IsRankOneValuation ξ) {w : k × (Fin r → ℤ)} (hw : w ∈ nonzeroPairs Q)
    (hwN : ¬ IsUnitIn ξ (monomialTerm e w)) {x : K} (hx : x ∈ ξ) (hx0 : x ≠ 0) : ∃ q ∈ nonzeroPairs Q, IsUnitIn ξ (x / monomialTerm e q) := by
  have hQ := C.mon
  obtain ⟨h1, hpr⟩ := hPr _ (isFace_unitFace C) subset_rfl
  have hwP : w ∈ nonzeroPairs Q \ unitFace Q e ξ := ⟨hw, fun h => hwN h.2⟩
  have hPN : termIdealSpan e (nonzeroPairs Q \ unitFace Q e ξ) ξ ⊆ nonunitsIn ξ := by
    rw [← C.loc]
    refine Submodule.span_mono ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨C.le (monomialTerm_mem_monoidTermAlgebra hq.1.1), fun h => hq.2 ⟨hq.1, h⟩⟩
  have hNP : nonunitsIn ξ ⊆ termIdealSpan e (nonzeroPairs Q \ unitFace Q e ξ) ξ := by
    intro y hy
    by_cases hy0 : y = 0
    · rw [hy0]; exact Submodule.zero_mem _
    obtain ⟨n, hn⟩ := exists_pow_mul_inv_mem_of_isRankOne hB hR hy hy0 (monomialTerm_ne_zero e hw.2)
    have hyn : y ^ n ∈ termIdealSpan e (nonzeroPairs Q \ unitFace Q e ξ) ξ := by
      have : y ^ n = (y ^ n * (monomialTerm e w)⁻¹) * monomialTerm e w := by rw [mul_assoc, inv_mul_cancel₀ (monomialTerm_ne_zero e hw.2), mul_one]
      rw [this]; exact mul_mem_termIdealSpan hn (monomialTerm_mem_termIdealSpan hwP)
    clear hn
    induction n with
    | zero => exact absurd (by simpa using hyn) h1
    | succ n ih =>
      rw [pow_succ'] at hyn
      rcases hpr y hy.1 (y ^ n) (ξ.pow_mem hy.1 n) hyn with h | h
      · exact h
      · exact ih h
  obtain ⟨T, hTG, hTspan⟩ := exists_finset_subset_span_eq C.noeth {x | ∃ q ∈ nonzeroPairs Q \ unitFace Q e ξ, x = monomialTerm e q} (by
    rintro _ ⟨q, hq, rfl⟩; exact C.le (monomialTerm_mem_monoidTermAlgebra hq.1.1))
  have hTne : (T : Set K).Nonempty := by
    by_contra hT
    rw [Set.not_nonempty_iff_eq_empty] at hT
    have hwT : monomialTerm e w ∈ span ξ (T : Set K) := by rw [hTspan]; exact monomialTerm_mem_termIdealSpan hwP
    rw [hT] at hwT
    have : monomialTerm e w = 0 := by simpa [span] using hwT
    exact monomialTerm_ne_zero e hw.2 this
  obtain ⟨τ, hτT, hτspan⟩ := (hB.val hR.1).2.2 _ T.finite_toSet hTne
  obtain ⟨t, ht, rfl⟩ := hTG hτT
  have hmax : nonunitsIn ξ ⊆ span ξ {monomialTerm e t} := by
    intro y hy
    have := hNP hy
    change y ∈ span ξ {x | ∃ q ∈ nonzeroPairs Q \ unitFace Q e ξ, x = monomialTerm e q} at this
    rwa [← hTspan, hτspan] at this
  have htN : monomialTerm e t ∈ nonunitsIn ξ := ⟨C.le (monomialTerm_mem_monoidTermAlgebra ht.1.1), fun h => ht.2 ⟨ht.1, h⟩⟩
  obtain ⟨M, hM⟩ := exists_pow_mul_inv_mem_of_isRankOne hB hR htN (monomialTerm_ne_zero e ht.1.2) hx0
  obtain ⟨j, hj⟩ := exists_isUnitIn_div_pow_of_dvd_pow htN.1 (monomialTerm_ne_zero e ht.1.2) hmax M x hx ⟨_, hM, by rw [mul_comm, mul_assoc, inv_mul_cancel₀ hx0, mul_one]⟩
  exact ⟨pairPow t j, pairPow_mem_nonzeroPairs hQ ht.1 j, by rw [monomialTerm_pairPow]; exact hj⟩

end Desingularization.SemistableReduction.LevelIdeals.EtaleInclusionFlatness

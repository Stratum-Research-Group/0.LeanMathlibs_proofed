import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.ValuationBalls.DerivationMap
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower

variable {p : ℕ} [Fact p.Prime] {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} [MixedCharValuedField p w]
variable {L : IntermediateField k Ω} {n : ℕ} {τb : Fin n → tiltIntegers p w} {E : ℝ≥0} {Es : ℕ → ℝ≥0}
  {d : ∀ N, Fin n → Derivation k (level L τb N) (level L τb N)} {γ π : tiltIntegers p w}

namespace DerivationData
variable (H : DerivationData L τb E Es d γ π)

def IsPolynomial (x y : tiltMaximalIdeal p w) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → ∃ M u, initialForm L τb M u ∧ tiltFieldValuation p w (x - u) < ε ∧ tiltFieldValuation p w (y - H.psiMap M u) < ε

open Classical in
noncomputable def polynomial (x : tiltMaximalIdeal p w) : tiltMaximalIdeal p w := if h : ∃ y, H.IsPolynomial x y then h.choose else 0

variable {H}

theorem IsPolynomial.of_mem_limitModule {M : ℕ} {u : tiltMaximalIdeal p w} (h : initialForm L τb M u) : H.IsPolynomial u (H.psiMap M u) :=
  fun ε hε => ⟨M, u, h, by simpa using hε, by simpa using hε⟩

theorem IsPolynomial.mem {x y : tiltMaximalIdeal p w} (h : H.IsPolynomial x y) : y ∈ lattice L τb :=
  H.T.isClosed_limit fun ε hε => let ⟨M, u, _, _, h3⟩ := h ε hε; ⟨H.psiMap M u, H.derivationMap_mem M u, h3⟩

variable [IsAlgClosed k]

include H in
omit [IsAlgClosed k] in
theorem exponent_pos : 0 < E ^ n := lt_of_lt_of_le one_pos H.one_le_exponent

theorem IsPolynomial.add {x y x' y' : tiltMaximalIdeal p w} (h : H.IsPolynomial x y) (h' : H.IsPolynomial x' y') : H.IsPolynomial (x + x') (y + y') := by
  intro ε hε
  obtain ⟨M, u, h1, h2, h3⟩ := h ε hε
  obtain ⟨M', u', h1', h2', h3'⟩ := h' ε hε
  refine ⟨max M M', u + u', (h1.mono (le_max_left _ _)).add (h1'.mono (le_max_right _ _)), ?_, ?_⟩
  · have : x + x' - (u + u') = (x - u) + (x' - u') := by ring
    rw [this]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h2 h2')
  · rw [H.derivationMap_add (h1.mono (le_max_left _ _)) (h1'.mono (le_max_right _ _)), H.derivationMap_le (le_max_left _ _) h1,
      H.derivationMap_le (le_max_right _ _) h1']
    have : y + y' - (H.psiMap M u + H.psiMap M' u') = (y - H.psiMap M u) + (y' - H.psiMap M' u') := by ring
    rw [this]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h3 h3')

theorem IsPolynomial.unique {x y y' : tiltMaximalIdeal p w} (h : H.IsPolynomial x y) (h' : H.IsPolynomial x y') : y = y' := by
  rw [← sub_eq_zero, ← map_eq_zero (tiltFieldValuation p w)]
  by_contra hne
  have hη : 0 < tiltFieldValuation p w (y - y') := pos_iff_ne_zero.2 hne
  have hEn := exponent_pos (H := H)
  obtain ⟨M, u, h1, h2, h3⟩ := h _ (div_pos hη hEn)
  obtain ⟨M', u', h1', h2', h3'⟩ := h' _ (div_pos hη hEn)
  have hle : tiltFieldValuation p w (y - y') / E ^ n ≤ tiltFieldValuation p w (y - y') := div_le_self zero_le H.one_le_exponent
  have e1 : tiltFieldValuation p w (u - u') < tiltFieldValuation p w (y - y') / E ^ n := by
    have : u - u' = (x - u') - (x - u) := by ring
    rw [this]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h2' h2)
  have e2 : tiltFieldValuation p w (H.psiMap M u - H.psiMap M' u') < tiltFieldValuation p w (y - y') :=
    lt_of_le_of_lt (H.derivationMap_sub_derivationMap h1 h1') (by rw [mul_comm]; exact (lt_div_iff₀ hEn).1 e1)
  have : y - y' = ((y - H.psiMap M u) - (y' - H.psiMap M' u')) + (H.psiMap M u - H.psiMap M' u') := by ring
  have e3 : tiltFieldValuation p w (y - y') < tiltFieldValuation p w (y - y') := by
    conv_lhs => rw [this]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_sub _ _ _)
      (max_lt (lt_of_lt_of_le h3 hle) (lt_of_lt_of_le h3' hle))) e2)
  exact lt_irrefl _ e3

theorem IsPolynomial.norm_le {x y : tiltMaximalIdeal p w} (h : H.IsPolynomial x y) : tiltFieldValuation p w y ≤ E ^ n * tiltFieldValuation p w x := by
  by_contra hlt
  rw [not_le] at hlt
  have hη : 0 < tiltFieldValuation p w y := lt_of_le_of_lt zero_le hlt
  have hEn := exponent_pos (H := H)
  obtain ⟨M, u, h1, h2, h3⟩ := h _ (div_pos hη hEn)
  have hle : tiltFieldValuation p w y / E ^ n ≤ tiltFieldValuation p w y := div_le_self zero_le H.one_le_exponent
  have e1 : E ^ n * tiltFieldValuation p w u < tiltFieldValuation p w y := by
    have : u = x - (x - u) := by ring
    rw [this]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl (Valuation.map_sub _ _ _)) ?_
    rw [mul_max]
    exact max_lt hlt (by rw [mul_comm]; exact (lt_div_iff₀ hEn).1 h2)
  have : y = (y - H.psiMap M u) + H.psiMap M u := by ring
  have e3 : tiltFieldValuation p w y < tiltFieldValuation p w y := by
    conv_lhs => rw [this]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt (lt_of_lt_of_le h3 hle) (lt_of_le_of_lt (H.norm_derivationMap h1) e1))
  exact lt_irrefl _ e3

variable (H)

theorem exists_isProjection {x : tiltMaximalIdeal p w} (hx : x ∈ latticeLimit L τb) : ∃ y, H.IsPolynomial x y := by
  have hEn := exponent_pos (H := H)
  have hr1 := sqrtNormP_lt_one (p := p) (w := w)
  have hd : ∀ j : ℕ, ∃ M u, initialForm L τb M u ∧ tiltFieldValuation p w (x - u) < tiltToQuotient p w ^ j := fun j =>
    H.T.dense_limitField hx (pow_pos sqrtNormP_pos j)
  choose Mj uj hj hc using hd
  obtain ⟨b, hb⟩ := isComplete_fracValuation (p := p) (w := w) (fun j => H.psiMap (Mj j) (uj j)) (fun ε hε => by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hEn) hr1
    refine ⟨N, fun m hm m' hm' => lt_of_le_of_lt (H.derivationMap_sub_derivationMap (hj m) (hj m')) ?_⟩
    rw [mul_comm]
    refine (lt_div_iff₀ hEn).1 (lt_of_lt_of_le ?_ hN.le)
    have : uj m - uj m' = (x - uj m') - (x - uj m) := by ring
    rw [this]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
      (max_lt (lt_of_lt_of_le (hc m') (pow_le_pow_of_le_one zero_le hr1.le hm'))
        (lt_of_lt_of_le (hc m) (pow_le_pow_of_le_one zero_le hr1.le hm))))
  refine ⟨b, fun ε hε => ?_⟩
  obtain ⟨N₁, hN₁⟩ := hb ε hε
  obtain ⟨N₂, hN₂⟩ := exists_pow_lt_of_lt_one hε hr1
  refine ⟨Mj (max N₁ N₂), uj (max N₁ N₂), hj _, ?_, ?_⟩
  · exact lt_trans (lt_of_lt_of_le (hc _) (pow_le_pow_of_le_one zero_le hr1.le (le_max_right _ _))) hN₂
  · rw [Valuation.map_sub_swap]; exact hN₁ _ (le_max_left _ _)

theorem projection_eq {x y : tiltMaximalIdeal p w} (h : H.IsPolynomial x y) : H.polynomial x = y := by
  have h' : ∃ y, H.IsPolynomial x y := ⟨y, h⟩
  rw [polynomial, dif_pos h']
  exact h'.choose_spec.unique h

theorem isProjection_projection {x : tiltMaximalIdeal p w} (hx : x ∈ latticeLimit L τb) : H.IsPolynomial x (H.polynomial x) := by
  obtain ⟨y, hy⟩ := H.exists_isProjection hx
  rw [H.projection_eq hy]; exact hy

include H in
theorem projection_idempotent : ∃ P : tiltMaximalIdeal p w → tiltMaximalIdeal p w,
    (∀ x ∈ latticeLimit L τb, P x ∈ lattice L τb ∧ tiltFieldValuation p w (P x) ≤ E ^ n * tiltFieldValuation p w x) ∧
    (∀ x ∈ latticeLimit L τb, ∀ y ∈ latticeLimit L τb, P (x + y) = P x + P y) ∧
    (∀ x ∈ lattice L τb, P x = x) ∧
    ∀ x ∈ lattice L τb, ∀ (M : ℕ) (a : Fin n → Fin (p ^ M)), (∃ i, (a i : ℕ) ≠ 0) → P (x * monomialBound τb M a) = 0 := by
  refine ⟨H.polynomial, fun x hx => ⟨(H.isProjection_projection hx).mem, (H.isProjection_projection hx).norm_le⟩,
    fun x hx y hy => H.projection_eq ((H.isProjection_projection hx).add (H.isProjection_projection hy)), fun x hx => ?_, fun x hx M a ha => ?_⟩
  · have := H.projection_eq (IsPolynomial.of_mem_limitModule (H := H) (initialForm.of_mem hx 0))
    rwa [H.derivationMap_of_mem hx] at this
  · have := H.projection_eq (IsPolynomial.of_mem_limitModule (H := H) (H.monomial_mem_limitModule hx M a))
    rwa [H.derivationMap_monomial hx M a ha] at this

end DerivationData

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower

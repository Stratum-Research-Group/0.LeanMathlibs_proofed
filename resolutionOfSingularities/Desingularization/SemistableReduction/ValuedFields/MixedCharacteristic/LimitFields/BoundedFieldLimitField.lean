import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.LimitFields.TruncatedMonicApproximation
open IntermediateField
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit

variable {p : ℕ} [Fact p.Prime] {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} [MixedCharValuedField p w]
variable {n : ℕ} {τb : Fin n → tiltIntegers p w}

theorem isIntegral_limitField {L : IntermediateField k Ω} (h : ValuationRingData L τb) {x : tiltMaximalIdeal p w} (hx : x ∈ lattice L τb) (h1 : tiltFieldValuation p w x ≤ 1) :
    ∃ z ∈ valuationBound L τb, x = inclusionMap p w z := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := (mem_lattice_iff x).1 hx
  have hb' : tiltValuation p w b ≠ 0 := fun h => hb0 (tiltValuation_eq_zero.1 h)
  rw [map_div₀, fracValuation_algebraMap, fracValuation_algebraMap, div_le_one₀ (pos_iff_ne_zero.2 hb')] at h1
  obtain ⟨u, hu, rfl⟩ := h.valring a ha b hb h1
  exact ⟨u, hu, by rw [map_mul, mul_div_cancel_left₀ _ (inclusion_ne_zero hb0)]⟩

theorem truncated_mem_boundedField (i : Fin n) : transcendenceBasis τb i ∈ fiber k τb := subset_adjoin _ _ ⟨i, rfl⟩

theorem boundedField_le_limitField {L : IntermediateField k Ω} (ht : ∀ i, τb i ∈ valuationBound L τb) : fiber k τb ≤ lattice L τb := by
  refine adjoin_le_iff.2 ?_
  rintro _ ⟨i, rfl⟩
  exact inclusion_mem_lattice (ht i)

theorem approx_mem_level (j : ℕ) (i : Fin n) : tauPow τb j i ∈ level (baseField k τb) τb j := by
  cases j with
  | zero => exact subset_adjoin _ _ ⟨i, rfl⟩
  | succ j => exact generatorAt_succ_mem _ τb j i

theorem boundedRoot_mem_limitValuationRing (M : ℕ) (i : Fin n) : tiltPthRoot M (τb i) ∈ limitValuation (baseField k τb) τb := by
  intro N
  refine ⟨tauPow τb (N + M) i, (le_iSup (fun M => level (baseField k τb) τb M) (N + M)) (approx_mem_level _ i), ?_⟩
  rw [root_rootComponent]
  simp [tauPow]

theorem boundedMonic_mem_unionField (M : ℕ) {q : ℕ} (a : Fin n → Fin q) : monomialBound τb M a ∈ latticeLimit (baseField k τb) τb :=
  inclusion_mem_fractionSubring _ (prod_mem fun i _ => pow_mem (boundedRoot_mem_limitValuationRing M i) _)

theorem limitField_le_unionField : lattice (baseField k τb) τb ≤ latticeLimit (baseField k τb) τb :=
  fractionSubring_mono (boundedSubring_mono fun N => le_iSup (fun M => level (baseField k τb) τb M) N)

theorem monic_truncatedMonic (M : ℕ) {q : ℕ} (a : Fin n → Fin q) : monomial (transcendenceBasisMap τb M) a = monomialBound τb M a := by
  unfold monomial monomialBound transcendenceBasisMap
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [map_pow]

theorem minpoly_span (M : ℕ) {z : tiltMaximalIdeal p w} (hz : z ∈ fieldMap k τb M) :
    ∃ c : (Fin n → Fin (p ^ M)) → fiber k τb, z = ∑ a, (c a : tiltMaximalIdeal p w) * monomialBound τb M a := by
  obtain ⟨x, hx⟩ := span_eq_adjoinField (k := TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (L := fiber k τb) (τ := transcendenceBasis τb) (τ₁ := transcendenceBasisMap τb M) (p := p ^ M)
    (pow_pos (Fact.out : p.Prime).pos M) truncated_mem_boundedField (fun i => by
      unfold transcendenceBasisMap transcendenceBasis
      rw [← map_pow, rootComponent_pow]) z ((le_sup_right : fieldMap k τb M ≤ sumNorm (fiber k τb) (transcendenceBasisMap τb M)) hz)
  refine ⟨x, ?_⟩
  rw [hx]
  unfold xCoord
  exact Finset.sum_congr rfl fun a _ => by rw [monic_truncatedMonic]

theorem boundedMonic_eval_zero (M : ℕ) {q : ℕ} (a : Fin n → Fin q) (ha : ∀ i, (a i : ℕ) = 0) : monomialBound τb M a = 1 := by
  unfold monomialBound
  rw [Finset.prod_eq_one (fun i _ => by rw [ha i, pow_zero]), map_one]

theorem valueGroup_dense : ExistsDenseSubfield.{u} := by
  intro p _ k Ω _ _ _ _ _ w _ L n τb E H x hx ε hε
  have : IsAlgClosed k := H.ground.1
  obtain ⟨P, hP1, hP2, hP3, hP4⟩ := H.projectiveDenseGenBase.proj
  have hFL : fiber k τb ≤ lattice (baseField k τb) τb := boundedField_le_limitField H.iK.tau
  have hE1 : 1 ≤ E := by obtain ⟨d₀, hd⟩ := H.basis; exact hd.one_le
  have hEn : 0 < E ^ n := pow_pos (lt_of_lt_of_le one_pos hE1) n
  have hP0 : P 0 = 0 := hP3 0 (zero_mem _)
  have hPneg : ∀ y ∈ latticeLimit (baseField k τb) τb, P (-y) = -P y := by
    intro y hy
    have := hP2 y hy (-y) (neg_mem hy)
    rw [add_neg_cancel, hP0] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  have hPE : ∀ z ∈ baseEmbedding k τb, z ∈ latticeLimit (baseField k τb) τb ∧ P z ∈ fiber k τb := by
    intro z hz
    obtain ⟨M, hM⟩ := mem_baseExtension_iff.1 hz
    obtain ⟨c, rfl⟩ := minpoly_span M hM
    have hterm : ∀ a, (c a : tiltMaximalIdeal p w) * monomialBound τb M a ∈ latticeLimit (baseField k τb) τb := fun a =>
      mul_mem (limitField_le_unionField (hFL (c a).2)) (boundedMonic_mem_unionField M a)
    have hPt : ∀ a, P ((c a : tiltMaximalIdeal p w) * monomialBound τb M a) ∈ fiber k τb := by
      intro a
      by_cases ha : ∃ i, (a i : ℕ) ≠ 0
      · rw [hP4 _ (hFL (c a).2) M a ha]; exact zero_mem _
      · simp only [not_exists, not_not] at ha
        rw [boundedMonic_eval_zero M a ha, mul_one, hP3 _ (hFL (c a).2)]
        exact (c a).2
    have hsum : ∀ s : Finset (Fin n → Fin (p ^ M)),
        (∑ a ∈ s, (c a : tiltMaximalIdeal p w) * monomialBound τb M a) ∈ latticeLimit (baseField k τb) τb ∧
        P (∑ a ∈ s, (c a : tiltMaximalIdeal p w) * monomialBound τb M a) ∈ fiber k τb := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, hP0]; exact ⟨zero_mem _, zero_mem _⟩
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, hP2 _ (hterm a) _ ih.1]
        exact ⟨add_mem (hterm a) ih.1, add_mem (hPt a) ih.2⟩
    exact hsum Finset.univ
  have hint : ∀ z ∈ valuationBound (baseField k τb) τb, ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ fiber k τb, tiltFieldValuation p w (inclusionMap p w z - y) < ε := by
    intro z hz ε hε
    have hzV : z ∈ limitValuation (baseField k τb) τb :=
      (boundedSubring_mono fun N => le_iSup (fun M => level (baseField k τb) τb M) N : valuationBound (baseField k τb) τb ≤ limitValuation (baseField k τb) τb) hz
    obtain ⟨e, he, h1⟩ := exists_approx_in_limitValuationRing hzV (div_pos hε hEn)
    obtain ⟨heL, hPe⟩ := hPE e he
    refine ⟨P e, hPe, ?_⟩
    have hzL : inclusionMap p w z ∈ lattice (baseField k τb) τb := inclusion_mem_lattice hz
    have h2 : inclusionMap p w z - P e = P (inclusionMap p w z - e) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, hP2 _ (limitField_le_unionField hzL) _ (neg_mem heL), hPneg e heL, hP3 _ hzL]
    rw [h2]
    calc tiltFieldValuation p w (P (inclusionMap p w z - e)) ≤ E ^ n * tiltFieldValuation p w (inclusionMap p w z - e) :=
          (hP1 _ (sub_mem (limitField_le_unionField hzL) heL)).2
      _ < E ^ n * (ε / E ^ n) := by gcongr
      _ = ε := mul_div_cancel₀ _ hEn.ne'
  obtain ⟨pb, hpb, hsh⟩ := TiltOfAlgebraicClosure.exists_sharp_eq_of_mem_tilt (p := p) (w := w) (p : k)
  rw [map_natCast] at hsh
  have hwpb : tiltFieldValuation p w pb = w (p : Ω) := by rw [← norm_fracSharp, hsh]
  have hpb0 : pb ≠ 0 := fun h => MixedCharValuedField.wp_ne (p := p) (w := w) (by rw [← hwpb, h, map_zero])
  have hpbF : ∀ M : IntermediateField (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (tiltMaximalIdeal p w), pb ∈ M := fun M => M.algebraMap_mem ⟨pb, hpb⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, tiltFieldValuation p w x * w (p : Ω) ^ j ≤ 1 := by
    by_cases hx0 : tiltFieldValuation p w x = 0
    · exact ⟨0, by simp [hx0]⟩
    obtain ⟨j, hj⟩ := _root_.exists_pow_lt_of_lt_one (inv_pos.2 (pos_iff_ne_zero.2 hx0)) (MixedCharValuedField.wp_lt (p := p) (w := w))
    refine ⟨j, ?_⟩
    calc tiltFieldValuation p w x * w (p : Ω) ^ j ≤ tiltFieldValuation p w x * (tiltFieldValuation p w x)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hx0
  obtain ⟨z, hz, hxz⟩ := isIntegral_limitField H.iK (x := x * pb ^ j) (mul_mem hx (pow_mem (hpbF _) j))
    (by rw [map_mul, map_pow, hwpb]; exact hj)
  have hpj : 0 < w (p : Ω) ^ j := pow_pos (pos_iff_ne_zero.2 (MixedCharValuedField.wp_ne (p := p) (w := w))) j
  obtain ⟨y, hy, h3⟩ := hint z hz (ε * w (p : Ω) ^ j) (mul_pos hε hpj)
  refine ⟨y / pb ^ j, div_mem hy (pow_mem (hpbF _) j), ?_⟩
  have h4 : x - y / pb ^ j = (inclusionMap p w z - y) / pb ^ j := by
    rw [← hxz]; field_simp
  rw [h4, map_div₀, map_pow, hwpb, div_lt_iff₀ hpj]
  exact h3

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit

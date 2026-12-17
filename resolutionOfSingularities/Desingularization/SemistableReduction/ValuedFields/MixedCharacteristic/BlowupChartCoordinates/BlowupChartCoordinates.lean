import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.BlowupChartCoordinates.GroundField
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.BlowupChartCoordinates.ChartNormalForm
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GaussNormBounds.ShapeSubfield
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GaussNormBounds.SliceBounds
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ChartNormalForm
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ThinThickDichotomy

section
variable {p : ℕ} {Ω Ωf : Type u} [Field Ω] [Field Ωf] {w : Valuation Ω ℝ≥0} {sh : Ωf →*₀ Ω} {δ : ℝ≥0}

theorem close_le (hδ : δ ^ 4 = w (p : Ω)) {a : Ω} {z : Ωf} (h : IsNearWithinTwo p w sh a z) : w (sh z - a) ≤ δ ^ 2 :=
  (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 (by rw [← pow_mul, hδ]; exact h)

theorem close_of_le (hδ : δ ^ 4 = w (p : Ω)) {a : Ω} {z : Ωf} (h : w (sh z - a) ≤ δ) : IsNearWithinFour p w sh a z := by
  unfold IsNearWithinFour; rw [← hδ]; exact pow_le_pow_left₀ zero_le h 4

end

theorem blowupChart_coordinates {p : ℕ} {k : Type u} [Field k] [CharZero k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (hG : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω))) (hp0 : w (p : Ω) ≠ 0)
    (hp1 : w (p : Ω) < 1) {Ωf : Type u} [Field Ωf] {wf : Valuation Ωf ℝ≥0} {sh : Ωf →*₀ Ω} {kf : Subfield Ωf}
    (T : SharpEstimate p w wf sh) (Gr : GroundField w sh k kf) {K : IntermediateField k Ω} {Lf : IntermediateField kf Ωf}
    (Cf : MonomialChart wf Lf) {θf : Ωf} {Gf : Polynomial Ωf} (hstd : IsStandard wf Cf θf Gf) {n : ℕ} (e : Fin n ≃ Cf.Index)
    (τ₂ : Fin n → Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.valuationRing w K) (hτ₂ : ∀ j, IsNearWithinTwo p w sh (τ₂ j : Ω) (tauConstant wf Cf (e j)))
    (hbig : ∀ δ : ℝ≥0, δ ^ 4 = w (p : Ω) → δ < wf (algebraMap kf Ωf Cf.π))
    (θt : Ω) (hθt : θt ∈ K) (hθtN : IsNearWithinTwo p w sh θt θf) :
    ∃ (δ : ℝ≥0) (θ : Ω) (π : k) (x0 : Ω) (G : Polynomial Ω), δ ^ 4 = w (p : Ω) ∧ δ < 1 ∧
      (∀ i : Cf.Index, groundFieldInvariant w wf sh (δ ^ 2) (τ₂ (e.symm i) : Ω) (tauConstant wf Cf i)) ∧
      (∀ i, w (τ₂ (e.symm (Sum.inl i)) : Ω) = wf (Cf.x i)) ∧
      π ≠ 0 ∧ w (algebraMap k Ω π) < 1 ∧
      x0 * ∏ i : Fin Cf.r, (τ₂ (e.symm (Sum.inl i)) : Ω) = algebraMap k Ω π ∧ w x0 < 1 ∧ x0 ∈ K ∧
      w (sh (algebraMap kf Ωf Cf.π) - algebraMap k Ω π) ≤ w (p : Ω) * w (algebraMap k Ω π) ∧
      G.Monic ∧ (∀ i, G.coeff i ∈ Algebra.adjoin (Desingularization.SemistableReduction.RegularModels.LocalUniformization.valuationRing k w) (insert x0 (Set.range fun j => (τ₂ j : Ω)))) ∧
      G.eval θ = 0 ∧ w ((derivative G).eval θ) = 1 ∧ G.natDegree = Gf.natDegree ∧
      (∀ i, IsNearWithinFour p w sh (G.coeff i) (Gf.coeff i)) ∧ IsNearWithinFour p w sh θ θf ∧ θ ∈ henselization w K := by
  classical
  have : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k := InfinitePerfectField.of_perfectField k
  have : IsAlgClosed k := hG.1
  have hw : trivialValuation k Ω w := Or.inr hG
  have hB := AlgebraicallyClosedValuedField.isHenselian_iff_exists_root hw
  obtain ⟨hH1, -⟩ := exists_root_of_isHenselian hw
  obtain ⟨hGfm, hGfc, hGf0, hGf1, hRf⟩ := hstd
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq (p : k) (n := 4) (by norm_num)
  set δ : ℝ≥0 := w (algebraMap k Ω γ) with hδ
  have hδ4 : δ ^ 4 = w (p : Ω) := by rw [hδ, ← map_pow, ← map_pow, hγ, map_natCast]
  have hδ1 : δ < 1 := lt_one_of_pow_le hp1 hδ4.le
  have hδ0 : 0 < δ := pos_iff_ne_zero.2 (fun h => hp0 (by rw [← hδ4, h]; simp))
  have hδ2δ : δ ^ 2 ≤ δ := by
    calc δ ^ 2 = δ * δ := sq δ
      _ ≤ δ * 1 := mul_le_mul' le_rfl hδ1.le
      _ = δ := mul_one δ
  have hpδ2 : w (p : Ω) ≤ δ ^ 2 := by
    rw [← hδ4]
    calc δ ^ 4 = δ ^ 2 * δ ^ 2 := by ring
      _ ≤ δ ^ 2 * 1 := mul_le_mul' le_rfl (pow_le_one₀ zero_le hδ1.le)
      _ = δ ^ 2 := mul_one _
  have hpδ : w (p : Ω) ≤ δ := hpδ2.trans hδ2δ
  have hN : ∀ i : Cf.Index, groundFieldInvariant w wf sh (δ ^ 2) (τ₂ (e.symm i) : Ω) (tauConstant wf Cf i) := fun i =>
    ⟨(τ₂ _).2.2, Cf.le_one (mem_center Cf i), close_le hδ4 (by
      have := hτ₂ (e.symm i); rwa [e.apply_symm_apply] at this)⟩
  set x : Fin Cf.r → Ω := fun i => (τ₂ (e.symm (Sum.inl i)) : Ω) with hx
  have hNx : ∀ i, groundFieldInvariant w wf sh (δ ^ 2) (x i) (Cf.x i) := fun i => hN (Sum.inl i)
  set πf : Ωf := algebraMap kf Ωf Cf.π with hπf
  have hπfδ : δ < wf πf := hbig δ hδ4
  have hxf1 : ∀ i, wf (Cf.x i) ≤ 1 := fun i => (Cf.x_mem i).2.le
  have hXf : wf πf ≤ wf (∏ i, Cf.x i) := by
    rw [hπf, ← Cf.prod_eq, map_mul]
    exact mul_le_of_le_one_left zero_le Cf.x0_mem.2.le
  have hxfi : ∀ i, wf (∏ i, Cf.x i) ≤ wf (Cf.x i) := fun i => by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), map_mul, map_prod]
    exact mul_le_of_le_one_right zero_le (Finset.prod_le_one' fun j _ => hxf1 j)
  have hxw : ∀ i, w (x i) = wf (Cf.x i) := fun i =>
    (hNx i).norm_eq T (hδ2δ.trans_lt (hπfδ.trans_le (hXf.trans (hxfi i))))
  have hNX : groundFieldInvariant w wf sh (δ ^ 2) (∏ i, x i) (∏ i, Cf.x i) := groundFieldInvariant.prod T _ fun i _ => hNx i
  have hXw : w (∏ i, x i) = wf (∏ i, Cf.x i) := hNX.norm_eq T (hδ2δ.trans_lt (hπfδ.trans_le hXf))
  have hXpos : 0 < w (∏ i, x i) := by rw [hXw]; exact hδ0.trans (hπfδ.trans_le hXf)
  have hX0 : ∏ i, x i ≠ 0 := (Valuation.ne_zero_iff w).1 hXpos.ne'
  have hπfpos : 0 < wf πf := hδ0.trans hπfδ
  obtain ⟨π, hπ⟩ := Gr.clos Cf.π (w (p : Ω) * wf πf) (mul_pos (pos_iff_ne_zero.2 hp0) hπfpos)
  have hπlt : w (sh πf - algebraMap k Ω π) < w (sh πf) := by
    rw [T.isom]; exact hπ.trans_le (mul_le_of_le_one_left zero_le hp1.le)
  have hπw : w (algebraMap k Ω π) = wf πf := by
    rw [← T.isom]
    exact Valuation.map_eq_of_sub_lt w (by rw [Valuation.map_sub_swap]; exact hπlt)
  have hπ0 : π ≠ 0 := fun h => by rw [h, map_zero, map_zero] at hπw; exact hπfpos.ne hπw
  have hπ1 : w (algebraMap k Ω π) < 1 := by rw [hπw]; exact Cf.pi_lt
  set x0 : Ω := algebraMap k Ω π / ∏ i, x i with hx0
  have hprod : x0 * ∏ i, x i = algebraMap k Ω π := div_mul_cancel₀ _ hX0
  have hx0w : w x0 = wf Cf.x0 := by
    have h1 : wf Cf.x0 * wf (∏ i, Cf.x i) = wf πf := by rw [← map_mul, Cf.prod_eq]
    rw [hx0, map_div₀, hπw, hXw, ← h1, mul_div_cancel_right₀ _ (by rw [← hXw]; exact hXpos.ne')]
  have hx01 : w x0 < 1 := by rw [hx0w]; exact Cf.x0_mem.2
  have hx0K : x0 ∈ K := K.div_mem (K.algebraMap_mem _) (prod_mem fun i _ => (τ₂ _).2.1)
  have hNx0 : groundFieldInvariant w wf sh δ x0 Cf.x0 := by
    refine ⟨hx01.le, Cf.x0_mem.2.le, ?_⟩
    have e1 : (sh Cf.x0 - x0) * ∏ i, x i =
        (sh πf - algebraMap k Ω π) - sh Cf.x0 * (sh (∏ i, Cf.x i) - ∏ i, x i) := by
      rw [hπf, ← Cf.prod_eq, map_mul, sub_mul, hprod]; ring
    have h2 : w ((sh Cf.x0 - x0) * ∏ i, x i) ≤ δ * δ := by
      rw [e1, ← sq]
      refine (w.map_sub _ _).trans (max_le ?_ ?_)
      · exact (hπ.le.trans (mul_le_of_le_one_right zero_le (Cf.pi_lt.le))).trans hpδ2
      · rw [map_mul, T.isom]
        exact (mul_le_of_le_one_left zero_le Cf.x0_mem.2.le).trans hNX.2.2
    rw [map_mul] at h2
    have h3 : δ < w (∏ i, x i) := by rw [hXw]; exact hπfδ.trans_le hXf
    by_contra hcon
    exact absurd h2 (not_le.2 (mul_lt_mul'' (not_le.1 hcon) h3 zero_le zero_le))
  set Bτ : Subalgebra (Desingularization.SemistableReduction.RegularModels.LocalUniformization.valuationRing k w) Ω := Algebra.adjoin (Desingularization.SemistableReduction.RegularModels.LocalUniformization.valuationRing k w) (insert x0 (Set.range fun j => (τ₂ j : Ω))) with hBτ
  have hτB : ∀ j, (τ₂ j : Ω) ∈ Bτ := fun j => Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)
  have hBτK : ∀ f ∈ Bτ, f ∈ K := fun f hf =>
    (Algebra.adjoin_le (S := ToricRefinement.residueSubfield w K) (by
      rintro a (rfl | ⟨j, rfl⟩)
      · exact hx0K
      · exact (τ₂ j).2.1)) hf
  have hdown : ∀ z ∈ Cf.base, ∃ a ∈ Bτ, groundFieldInvariant w wf sh δ a z := by
    intro z hz
    obtain ⟨a, ha, h⟩ := mem_adjoin_of_map (k := k) (kf := kf) T hpδ (S := (Bτ : Set Ω))
      (Sf := insert Cf.x0 (Set.range Cf.parameter)) (by
        rintro z (rfl | ⟨(i | j | l), rfl⟩)
        · exact ⟨x0, Algebra.subset_adjoin (Or.inl rfl), hNx0⟩
        · exact ⟨_, hτB _, (hN (Sum.inl i)).mono hδ2δ⟩
        · refine ⟨(τ₂ (e.symm (Sum.inr (Sum.inl j))) : Ω) - 1, sub_mem (hτB _) (one_mem _), ?_⟩
          have := ((hN (Sum.inr (Sum.inl j))).sub T hpδ2 groundFieldInvariant.one).mono hδ2δ
          simpa [tauConstant, MonomialChart.parameter] using this
        · exact ⟨_, hτB _, (hN (Sum.inr (Sum.inr l))).mono hδ2δ⟩)
      (Gr.of_map T hδ0 hδ1) z hz
    exact ⟨a, by rwa [Algebra.adjoin_eq] at ha, h⟩
  choose g hgB hgN using fun i => hdown (Gf.coeff i) (hGfc i)
  set N := Gf.natDegree with hNdef
  set Tl : Polynomial Ω := ∑ i ∈ Finset.range N, Polynomial.monomial i (g i) with hTl
  have hTlc : ∀ m, Tl.coeff m = if m < N then g m else 0 := by
    intro m; simp only [hTl, finsetSum_coeff, Polynomial.coeff_monomial_apply,
      Finset.sum_ite_eq', Finset.mem_range]
  have hTld : Tl.degree < N := (degree_lt_iff_coeff_zero _ _).2 fun m hm => by
    rw [hTlc, if_neg (not_lt.2 hm)]
  have hGm : (X ^ N + Tl).Monic := monic_X_pow_add hTld
  have hGdeg : (X ^ N + Tl).natDegree = N := by
    rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact hTld), natDegree_X_pow]
  have hGcoef : ∀ m, (X ^ N + Tl).coeff m = if m < N then g m else if m = N then 1 else 0 := by
    intro m
    rw [coeff_add, coeff_X_pow, hTlc]
    rcases lt_trichotomy m N with h | h | h
    · simp [h, h.ne]
    · simp [h]
    · simp [h.ne', not_lt.2 h.le]
  have hGN : ∀ m, groundFieldInvariant w wf sh δ ((X ^ N + Tl).coeff m) (Gf.coeff m) := by
    intro m
    rw [hGcoef]
    rcases lt_trichotomy m N with h | h | h
    · rw [if_pos h]; exact hgN m
    · rw [if_neg (by omega), if_pos h, h, hNdef, hGfm.coeff_natDegree]; exact groundFieldInvariant.one
    · rw [if_neg (by omega), if_neg h.ne', coeff_eq_zero_of_natDegree_lt h]; exact groundFieldInvariant.zero
  have hGB : ∀ m, (X ^ N + Tl).coeff m ∈ Bτ := by
    intro m
    rw [hGcoef]
    split_ifs
    exacts [hgB m, one_mem _, zero_mem _]
  have hθfR : θf ∈ Cf.R := by
    rw [← SetLike.mem_coe, hRf]
    exact ⟨θf, Algebra.mem_sup_right (Algebra.subset_adjoin rfl), 1, one_mem _, map_one _, by simp⟩
  have hθf1 : wf θf ≤ 1 := Cf.le_one hθfR
  have hθt1 : w θt ≤ 1 := le_one_of_close hp1 (by rw [T.isom]; exact hθf1) hθtN
  have hNθt : groundFieldInvariant w wf sh δ θt θf := ⟨hθt1, hθf1, (close_le hδ4 hθtN).trans hδ2δ⟩
  have hev := groundFieldInvariant.eval T hpδ hGN hNθt
  have hevs : w ((X ^ N + Tl).eval θt) ≤ δ := by
    have := hev.2.2
    rwa [hGf0, map_zero, zero_sub, Valuation.map_neg] at this
  have hdv : w ((derivative (X ^ N + Tl)).eval θt) = 1 :=
    ((groundFieldInvariant.eval T hpδ (groundFieldInvariant.deriv T hpδ hGN) hNθt).eq_one_iff T hδ1).2 hGf1
  have hG1 : ∀ m, w ((X ^ N + Tl).coeff m) ≤ 1 := fun m => (hGN m).1
  obtain ⟨θ, hθh, hθ0, hθc, hθd⟩ := hH1 K (X ^ N + Tl) θt (fun i => ⟨(hB K).2.1 (hBτK _ (hGB i)), hG1 i⟩)
    ((hB K).2.1 hθt) hθt1 (by rw [hdv, one_pow]; exact hevs.trans_lt hδ1)
  rw [hdv] at hθc
  rw [hdv, mul_one] at hθd
  have hθ1 : w θ ≤ 1 := by
    rw [show θ = (θ - θt) + θt by ring]
    exact (w.map_add _ _).trans (max_le hθc.le hθt1)
  have hdθ : w ((derivative (X ^ N + Tl)).eval θ) = 1 :=
    (ToricRefinement.residueField_isSeparable_of_isSeparable hG1 (ShapeInvariance.coeff_derivative_le hG1) hθ1 hθt1 hθc (hevs.trans_lt hδ1) hdv).2
  refine ⟨δ, θ, π, x0, X ^ N + Tl, hδ4, hδ1, hN, hxw, hπ0, hπ1, hprod, hx01, hx0K, ?_, hGm, hGB, hθ0, hdθ, hGdeg,
    fun i => close_of_le hδ4 (hGN i).2.2, close_of_le hδ4 ?_, hθh⟩
  · rw [hπw]; exact hπ.le
  · rw [show sh θf - θ = (sh θf - θt) - (θ - θt) by ring]
    exact (w.map_sub _ _).trans (max_le hNθt.2.2 (hθd ▸ hevs))

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ChartNormalForm

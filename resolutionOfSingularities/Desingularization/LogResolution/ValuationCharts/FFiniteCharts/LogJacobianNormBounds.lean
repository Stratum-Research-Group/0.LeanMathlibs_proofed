import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialLogJacobian
import Desingularization.LogResolution.ThickLocalUniformization.UnitBallSubring
import Desingularization.LogResolution.ThickLocalUniformization.FrobeniusEvaluation
open IntermediateField Matrix
open scoped NNReal
universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω}

theorem infLogJacobianNorm_eq_sInf (C : ValuationChart w K) : C.infLogJacobianNorm =
    sInf {a | ∃ (C' : ValuationChart w K) (J : Ω), C.IsDominatedBy C' ∧ C.IsLogJacobian C' J ∧ a = w J} := rfl

theorem exists_valuation_derivation_le_mul_of_isThick [Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)] {n : ℕ} (hn : HasPDegree K n) (hT : IsThick w K)
    (D : Derivation k K Ω) : ∃ M : ℝ≥0, ∀ f : K, w (D f) ≤ M * w f := by
  haveI : CharP K (ringExpChar Ω) := (RingHom.charP_iff_charP (algebraMap K Ω) _).2 inferInstance
  obtain ⟨t, ht⟩ := hn
  obtain ⟨d, M, hd, hM⟩ := existsBoundedDualDerivationsOfThick (ringExpChar Ω) K (Desingularization.restrict w K) n t ht hT
  have hsp : DualDerivations.SpansByPMonomials (ringExpChar Ω) t := fun f => (ht f).exists
  have key : ∀ f : K, D f = ∑ j, D (t j) * (d j f : Ω) := by
    refine DualDerivations.induction_of_spansByPMonomials hsp (fun f => D f = ∑ j, D (t j) * (d j f : Ω)) (by simp) (by simp) ?_ ?_ ?_ ?_
    · intro x y hx hy
      simp only [map_add, hx, hy, IntermediateField.coe_add, mul_add, Finset.sum_add_distrib]
    · intro x y hx hy
      rw [Derivation.leibniz, hx, hy]
      simp only [Derivation.leibniz, Algebra.smul_def, IntermediateField.algebraMap_apply, smul_eq_mul,
        IntermediateField.coe_add, IntermediateField.coe_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
        Algebra.algebraMap_self, RingHom.id_apply]
      exact Finset.sum_congr rfl fun j _ => by ring
    · intro i
      rw [Finset.sum_eq_single i]
      · rw [hd i i]; simp
      · intro j _ hj; rw [hd j i]; simp [hj]
      · simp
    · intro a
      simp only [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero]
      simp
  refine ⟨(Finset.univ.sup fun j => w (D (t j))) * M, fun f => ?_⟩
  rw [key f]
  refine w.map_sum_le fun j _ => ?_
  rw [map_mul, mul_assoc]
  exact mul_le_mul' (Finset.le_sup (f := fun j => w (D (t j))) (Finset.mem_univ j)) (hM j f)

theorem valuation_det_le_pow_card {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι Ω) (M : ℝ≥0) (h : ∀ i j, w (B i j) ≤ M) :
    w B.det ≤ M ^ Fintype.card ι := by
  rw [det_apply]
  refine w.map_sum_le fun σ _ => ?_
  have e : w (Equiv.Perm.sign σ • ∏ i, B (σ i) i) = w (∏ i, B (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [e, map_prod, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod' fun i _ => h _ _

theorem infLogJacobianNorm_pos [Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)] (hS : ChartCoordsSpanPBasis k Ω w) (hD : ExistsUniqueDualDerivations k Ω w)
    (hT : IsThick w K) (C : ValuationChart w K) : 0 < C.infLogJacobianNorm := by
  obtain ⟨d, hd⟩ := (hD K C).1
  choose M hM using fun i => exists_valuation_derivation_le_mul_of_isThick (hS K C).2 hT (d i)
  set M₀ : ℝ≥0 := max 1 (Finset.univ.sup M) with hM₀
  have hpos : 0 < M₀ ^ Fintype.card C.CoordinateIndex := pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
  refine lt_of_lt_of_le (inv_pos.2 hpos) (le_infLogJacobianNorm ?_ ?_)
  · obtain ⟨J, hJ⟩ := exists_isLogJacobian hD C C
    exact ⟨C, J, ValuationChart.IsDominatedBy.refl C, hJ⟩
  · rintro C' J - ⟨e, d', τ, hd', hτ, rfl⟩
    obtain rfl : τ = coordInField C := funext fun i => Subtype.ext (hτ i)
    rw [of_div_logNormalizer_eq_submatrix_derivMatrix]
    set A₀ := (derivMatrix C d' (coordInField C)).submatrix id e
    set B₀ : Matrix C.CoordinateIndex C.CoordinateIndex Ω := of fun i l => d i (coordInField C' (e l)) / C'.logNormalizer (e l)
    have hAB : A₀ᵀ * B₀ = 1 := by
      ext j l
      simp only [Matrix.mul_apply, transpose_apply, A₀, B₀, submatrix_apply, derivMatrix, of_apply, id]
      have := derivation_div_eq_sum_dual_mul hD C hd (fun i => rfl : ∀ i, ((coordInField C i : K) : Ω) = C.coords i) (d' (e j))
        (coordInField C' (e l)) (C'.logNormalizer (e l))
      rw [Finset.sum_congr rfl fun i _ => mul_comm _ _, ← this, hd' (e j) (e l) _ rfl, Matrix.one_apply]
      by_cases h : j = l
      · subst h
        simp [logNormalizer_ne_zero]
      · simp [h]
    have hdet : A₀.det * B₀.det = 1 := by rw [← det_transpose A₀, ← det_mul, hAB, det_one]
    have hB : w B₀.det ≤ M₀ ^ Fintype.card C.CoordinateIndex := valuation_det_le_pow_card B₀ M₀ fun i l => by
      have h0 : 0 < w (C'.logNormalizer (e l)) := (Valuation.pos_iff w).2 (logNormalizer_ne_zero C' _)
      have h1 : w (C'.coords (e l)) ≤ w (C'.logNormalizer (e l)) := by
        rcases hl : e l with m | m
        · exact le_rfl
        · rw [show C'.logNormalizer (Sum.inr m) = 1 from rfl, map_one]; exact C'.valuation_le_one (C'.coords_mem _)
      simp only [B₀, of_apply]
      rw [map_div₀, div_le_iff₀ h0]
      exact (hM i _).trans (mul_le_mul' ((Finset.le_sup (f := M) (Finset.mem_univ i)).trans (le_max_right _ _)) h1)
    rw [inv_le_iff_one_le_mul₀ hpos]
    calc (1 : ℝ≥0) = w A₀.det * w B₀.det := by rw [← map_mul, hdet, map_one]
      _ ≤ _ := mul_le_mul' le_rfl hB

theorem expNegEpsBounds_of_chartCoordsSpanPBasis (p : ℕ) [Fact p.Prime] [CharP Ω p] (hS : ChartCoordsSpanPBasis k Ω w) (hD : ExistsUniqueDualDerivations k Ω w)
    (hJ : ExistsMonomialLogJac k Ω w) (hJ' : LogJacUniqueMultiplicative k Ω w) : ExpNegEpsBounds k Ω w := by
  obtain rfl := eq_ringExpChar_of_charP (Ω := Ω) p
  intro κ K hK C hG
  have pos : IsThick w K → 0 < C.infLogJacobianNorm := fun hT => infLogJacobianNorm_pos hS hD hT C
  refine ⟨?_, ?_, pos, ?_⟩
  · obtain ⟨J, hl, -, hm, -⟩ := hJ κ K hK C C hG (ValuationChart.IsDominatedBy.refl C)
    exact (infLogJacobianNorm_le_of_isLogJacobian (ValuationChart.IsDominatedBy.refl C) hl).trans (C.valuation_le_one hm)
  · intro C' hCC'
    obtain ⟨J, -, -, hm, e⟩ := hJ κ K hK C C' hG hCC'
    rw [e]
    exact mul_le_of_le_one_left (by positivity) (C'.valuation_le_one hm)
  · intro hF θ hθ
    have h0 := pos hF
    rcases eq_zero_or_pos θ with rfl | hθ0
    · exact ⟨C, ValuationChart.IsDominatedBy.refl C, h0⟩
    have hlt : C.infLogJacobianNorm < C.infLogJacobianNorm / θ := by
      rw [lt_div_iff₀ hθ0]
      exact mul_lt_of_lt_one_right h0 hθ
    have hne : {a | ∃ (C' : ValuationChart w K) (J : Ω), C.IsDominatedBy C' ∧ C.IsLogJacobian C' J ∧ a = w J}.Nonempty := by
      obtain ⟨J, hl, -⟩ := hJ κ K hK C C hG (ValuationChart.IsDominatedBy.refl C)
      exact ⟨_, C, J, ValuationChart.IsDominatedBy.refl C, hl, rfl⟩
    rw [infLogJacobianNorm_eq_sInf] at hlt
    obtain ⟨_, ⟨C', J', hCC', hl', rfl⟩, hlt'⟩ := exists_lt_of_csInf_lt hne hlt
    rw [← infLogJacobianNorm_eq_sInf] at hlt'
    obtain ⟨J, hl, hm, -, e⟩ := hJ κ K hK C C' hG hCC'
    have hw : w J' = w J := by
      rcases ((hJ' K C C' hCC').2 J hl).2.2.1 J' hl' with h | h
      · rw [h]
      · rw [h, Valuation.map_neg]
    rw [hw, lt_div_iff₀ hθ0, e] at hlt'
    exact ⟨C', hCC', lt_of_mul_lt_mul_left hlt' (by positivity)⟩

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts

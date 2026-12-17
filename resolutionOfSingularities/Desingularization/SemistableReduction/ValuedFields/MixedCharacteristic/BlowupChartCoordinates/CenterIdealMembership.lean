import Desingularization.SemistableReduction.ValuedFields.Charts.StandardForm
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ChartNormalForm
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuationCharts

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem eval_mem {R : Subalgebra (valuationRing k w) Ω} {P : Polynomial Ω} (hP : ∀ i, P.coeff i ∈ R) {θ : Ω} (hθ : θ ∈ R) :
    P.eval θ ∈ R := by
  rw [eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hP i) (pow_mem hθ i)

theorem deriv_coeff_mem {R : Subalgebra (valuationRing k w) Ω} {P : Polynomial Ω} (hP : ∀ i, P.coeff i ∈ R) (i : ℕ) :
    (derivative P).coeff i ∈ R := by
  rw [coeff_derivative]
  exact mul_mem (hP _) (by exact_mod_cast natCast_mem R (i + 1))

theorem ideal_restrict {R : Subalgebra (valuationRing k w) Ω} {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → Ω) {S : Set Ω}
    (hz : ∀ i, z i ∈ R) (hS : ∀ a ∈ S, a ∈ R) :
    ∀ g ∈ Algebra.adjoin (valuationRing k w) (Set.range z ∪ S), ∃ g₀ ∈ Algebra.adjoin (valuationRing k w) S, initialIdealCenter R z (g - g₀) := by
  have hle : Algebra.adjoin (valuationRing k w) (Set.range z ∪ S) ≤ R := Algebra.adjoin_le (by
    rintro a (⟨i, rfl⟩ | ha)
    · exact hz i
    · exact hS a ha)
  have hle' : Algebra.adjoin (valuationRing k w) S ≤ R := Algebra.adjoin_le hS
  intro g hg
  induction hg using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with ⟨i, rfl⟩ | ha
    · exact ⟨0, zero_mem _, by rw [sub_zero]; exact initialIdealCenter.generator i⟩
    · exact ⟨a, Algebra.subset_adjoin ha, by rw [sub_self]; exact initialIdealCenter.zero⟩
  | algebraMap c => exact ⟨_, Subalgebra.algebraMap_mem _ c, by rw [sub_self]; exact initialIdealCenter.zero⟩
  | add a b _ _ iha ihb =>
    obtain ⟨a₀, ha₀, h1⟩ := iha
    obtain ⟨b₀, hb₀, h2⟩ := ihb
    refine ⟨a₀ + b₀, add_mem ha₀ hb₀, ?_⟩
    rw [show a + b - (a₀ + b₀) = (a - a₀) + (b - b₀) by ring]
    exact h1.add h2
  | mul a b _ hb iha ihb =>
    obtain ⟨a₀, ha₀, h1⟩ := iha
    obtain ⟨b₀, hb₀, h2⟩ := ihb
    refine ⟨a₀ * b₀, mul_mem ha₀ hb₀, ?_⟩
    rw [show a * b - a₀ * b₀ = b * (a - a₀) + a₀ * (b - b₀) by ring]
    exact (h1.mul_left (hle hb)).add (h2.mul_left (hle' ha₀))

theorem mem_centerIdeal_of_valuation_lt {R : Subalgebra (valuationRing k w) Ω} {ι : Type} [Fintype ι] (z : ι → Ω) {s : ℕ} {W : Fin s → Ω}
    (hW : IsResidueAlgIndependent k w W) (hWR : ∀ l, W l ∈ R) {g : Ω} (hg : g ∈ Algebra.adjoin (valuationRing k w) (Set.range W))
    (h1 : w g < 1) : initialIdealCenter R z g := by
  rw [Algebra.adjoin_range_eq_range_aeval] at hg
  obtain ⟨q, rfl⟩ := hg
  have hsmall : ∀ d, w (algebraMap k Ω ((q.coeff d : valuationRing k w) : k)) < 1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨d, hd⟩ := hcon
    have h := hW (MvPolynomial.map (algebraMap (valuationRing k w) k) q)
      (fun e => by rw [MvPolynomial.coeff_map]; exact (q.coeff e).2)
      ⟨d, by rw [MvPolynomial.coeff_map]; exact le_antisymm (q.coeff d).2 hd⟩
    rw [MvPolynomial.aeval_map_algebraMap] at h
    have h1' : w (MvPolynomial.aeval W q) < 1 := h1
    rw [h] at h1'
    exact lt_irrefl _ h1'
  show initialIdealCenter R z (MvPolynomial.aeval W q)
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine initialIdealCenter.sum _ fun d _ => ?_
  rw [mul_comm]
  exact (initialIdealCenter.const (hsmall d)).mul_left (prod_mem fun i _ => pow_mem (hWR i) _)

theorem mem_centerIdeal_of_residue_minimal {R R' : Subalgebra (valuationRing k w) Ω} {ι : Type} [Fintype ι] (z : ι → Ω) (hRR' : R ≤ R')
    (hR'1 : ∀ f ∈ R', w f ≤ 1) (hctr : center w R' = R') (hmax : ∀ f ∈ R, w f < 1 → initialIdealCenter R' z f) {θ : Ω}
    (hθ : θ ∈ R') {G h : Polynomial Ω} (hGc : ∀ i, G.coeff i ∈ R) (hG0 : G.eval θ = 0)
    (hG1 : w ((derivative G).eval θ) = 1) (hh : IsMinimalOverResidueField w R θ h) : initialIdealCenter R' z (h.eval θ) := by
  obtain ⟨hmon, hhc, hhθ, hmin⟩ := hh
  have hinj : Function.Injective (algebraMap R Ω) := fun a b hab => Subtype.ext hab
  obtain ⟨GR, hGR⟩ := (mem_lifts G).1 ((lifts_iff_coeff_lifts G).2 fun n => ⟨⟨_, hGc n⟩, rfl⟩ :
    G ∈ lifts (algebraMap R Ω))
  obtain ⟨hR, hhR⟩ := (mem_lifts h).1 ((lifts_iff_coeff_lifts h).2 fun n => ⟨⟨_, hhc n⟩, rfl⟩ :
    h ∈ lifts (algebraMap R Ω))
  have hRmon : hR.Monic := monic_of_injective hinj (by rw [hhR]; exact hmon)
  set ν : Polynomial Ω := (GR /ₘ hR).map (algebraMap R Ω) with hν
  set ρ : Polynomial Ω := (GR %ₘ hR).map (algebraMap R Ω) with hρ
  have hνc : ∀ i, ν.coeff i ∈ R' := fun i => by rw [hν, coeff_map]; exact hRR' ((GR /ₘ hR).coeff i).2
  have hρc : ∀ i, ρ.coeff i ∈ R := fun i => by rw [hρ, coeff_map]; exact ((GR %ₘ hR).coeff i).2
  have hhc' : ∀ i, h.coeff i ∈ R' := fun i => hRR' (hhc i)
  have hdec : G = ρ + h * ν := by
    rw [hρ, hν, ← hhR, ← Polynomial.map_mul, ← Polynomial.map_add, modByMonic_add_div, hGR]
  have hdeg : ρ.degree < h.degree := by
    rw [hρ, ← hhR, degree_map_eq_of_injective hinj, degree_map_eq_of_injective hinj]
    exact degree_modByMonic_lt _ hRmon
  have hνθ : w (ν.eval θ) ≤ 1 := hR'1 _ (eval_mem hνc hθ)
  have e0 : ρ.eval θ = -(h.eval θ * ν.eval θ) := by
    have := hG0
    rw [hdec, eval_add, eval_mul] at this
    exact eq_neg_of_add_eq_zero_left this
  have hρθ : w (ρ.eval θ) < 1 := by
    rw [e0, Valuation.map_neg, map_mul]
    exact (mul_le_of_le_one_right zero_le hνθ).trans_lt hhθ
  have hρs : ∀ i, w (ρ.coeff i) < 1 := hmin ρ hρc hdeg hρθ
  have hθ1 : w θ ≤ 1 := hR'1 _ hθ
  have hρI : initialIdealCenter R' z (ρ.eval θ) := by
    rw [eval_eq_sum_range]
    refine initialIdealCenter.sum _ fun i _ => ?_
    rw [mul_comm]
    exact (hmax _ (hρc i) (hρs i)).mul_left (pow_mem hθ i)
  have hρ'θ : w ((derivative ρ).eval θ) < 1 := by
    rw [eval_eq_sum_range]
    refine w.map_sum_lt one_ne_zero fun i _ => ?_
    rw [map_mul, map_pow, coeff_derivative, map_mul]
    have h1 : w ((i : Ω) + 1) ≤ 1 := hR'1 _ (by exact_mod_cast natCast_mem R' (i + 1))
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hθ1)).trans_lt
      ((mul_le_of_le_one_right zero_le h1).trans_lt (hρs _))
  have hν1 : w (ν.eval θ) = 1 := by
    refine le_antisymm hνθ (not_lt.1 fun hlt => ?_)
    have e1 : (derivative G).eval θ = (derivative ρ).eval θ +
        ((derivative h).eval θ * ν.eval θ + h.eval θ * (derivative ν).eval θ) := by
      rw [hdec]; simp only [derivative_add, derivative_mul, eval_add, eval_mul]
    have h1 : w ((derivative h).eval θ * ν.eval θ) < 1 := by
      rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (hR'1 _ (eval_mem (deriv_coeff_mem hhc') hθ))).trans_lt hlt
    have h2 : w (h.eval θ * (derivative ν).eval θ) < 1 := by
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le (hR'1 _ (eval_mem (deriv_coeff_mem hνc) hθ))).trans_lt hhθ
    have := w.map_add_lt hρ'θ (w.map_add_lt h1 h2)
    rw [← e1, hG1] at this
    exact lt_irrefl _ this
  have hν0 : ν.eval θ ≠ 0 := fun h0 => by rw [h0, map_zero] at hν1; exact zero_ne_one hν1
  have hinv : (ν.eval θ)⁻¹ ∈ R' := by
    have := inv_mem_center (B := R') (by rw [hctr]; exact eval_mem hνc hθ) hν1
    rwa [hctr] at this
  have e2 : h.eval θ = (ν.eval θ)⁻¹ * (0 - ρ.eval θ) := by
    rw [e0]; field_simp; ring
  rw [e2]
  exact (initialIdealCenter.zero.sub hρI).mul_left hinv

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ChartNormalForm

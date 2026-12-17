import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.CoordinateExchange.ChartJacobian
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ChartExchange
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

section
variable {Ω : Type*} [Field Ω] {σ : Type*}

theorem aeval_mem_of_integral_coeff {τ : Type*} {A : Subring Ω} {g : τ → MvPolynomial σ Ω} (hg : ∀ m, g m ∈ chartResidueMap σ A)
    {F : MvPolynomial τ Ω} (hF : F ∈ chartResidueMap τ A) : MvPolynomial.aeval g F ∈ chartResidueMap σ A := by
  obtain ⟨G, rfl⟩ := hF
  induction G using MvPolynomial.induction_on with
  | C a => simpa [MvPolynomial.aeval_C] using integral_C (σ := σ) a.2
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p n hp => simpa using mul_mem hp (hg n)

variable (w : Valuation Ω ℝ≥0)

theorem valuation_eval_le_one {F : MvPolynomial σ Ω} (hF : F ∈ chartResidueMap σ w.integer) {y : σ → Ω}
    (hy : ∀ j, w (y j) ≤ 1) : w (MvPolynomial.eval y F) ≤ 1 := by
  obtain ⟨G, rfl⟩ := hF
  induction G using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.map_C, MvPolynomial.eval_C, Subring.coe_subtype]; exact a.2
  | add p q hp hq => simpa using (w.map_add _ _).trans (max_le hp hq)
  | mul_X p n hp => simpa using mul_le_one' hp (hy n)

theorem valuation_eval_sub_lt {F : MvPolynomial σ Ω} (hF : F ∈ chartResidueMap σ w.integer) {y y' : σ → Ω}
    (hy : ∀ j, w (y j) ≤ 1) (hy' : ∀ j, w (y' j) ≤ 1) {r : ℝ≥0} (r0 : 0 < r) (hr : ∀ j, w (y j - y' j) < r) :
    w (MvPolynomial.eval y F - MvPolynomial.eval y' F) < r := by
  obtain ⟨G, rfl⟩ := hF
  induction G using MvPolynomial.induction_on with
  | C a => simpa using r0
  | add p q hp hq =>
    simp only [map_add]
    rw [add_sub_add_comm]; exact lt_of_le_of_lt (w.map_add _ _) (max_lt hp hq)
  | mul_X p n hp =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.eval_X]
    have e : MvPolynomial.eval y (MvPolynomial.map w.integer.subtype p) * y n -
        MvPolynomial.eval y' (MvPolynomial.map w.integer.subtype p) * y' n =
        (MvPolynomial.eval y (MvPolynomial.map w.integer.subtype p) -
          MvPolynomial.eval y' (MvPolynomial.map w.integer.subtype p)) * y n +
        MvPolynomial.eval y' (MvPolynomial.map w.integer.subtype p) * (y n - y' n) := by ring
    rw [e]
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (hy n)) hp
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_eval_le_one w ⟨p, rfl⟩ hy')) (hr n)

end

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {ι : Type}

theorem mem_adjoin_of_polynomial_C {s : ι → Ω} {θ x : Ω} (hx : x ∈ Algebra.adjoin (valuationRing k w) (insert θ (Set.range s))) :
    ∃ H : (MvPolynomial ι (valuationRing k w))[X], x = (H.map (MvPolynomial.aeval s).toRingHom).eval θ := by
  let ev : (MvPolynomial ι (valuationRing k w))[X] →ₐ[valuationRing k w] Ω :=
    Polynomial.eval₂AlgHom (MvPolynomial.aeval s) θ (fun _ => Commute.all _ _)
  have hle : Algebra.adjoin (valuationRing k w) (insert θ (Set.range s)) ≤ ev.range := by
    rw [Algebra.adjoin_le_iff]
    rintro _ (rfl | ⟨j, rfl⟩)
    · exact ⟨Polynomial.X, by simp [ev]⟩
    · exact ⟨Polynomial.C (MvPolynomial.X j), by simp [ev]⟩
  obtain ⟨H, hH⟩ := hle hx
  refine ⟨H, ?_⟩
  rw [← hH]
  simp [ev, Polynomial.eval_map]

noncomputable def chartCenterMap {R : Subalgebra (valuationRing k w) Ω} (sR : ι → R) (θR : R) : (MvPolynomial ι (valuationRing k w))[X] →+* R :=
  Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom (algebraMap (valuationRing k w) R) sR) θR

theorem coe_eval_comp {R : Subalgebra (valuationRing k w) Ω} (sR : ι → R) (θR : R) (H : (MvPolynomial ι (valuationRing k w))[X]) :
    ((chartCenterMap sR θR H : R) : Ω) = (H.map (MvPolynomial.aeval (fun j => (sR j : Ω))).toRingHom).eval (θR : Ω) := by
  have h1 : (algebraMap R Ω).comp (MvPolynomial.eval₂Hom (algebraMap (valuationRing k w) R) sR) =
      (MvPolynomial.aeval (R := valuationRing k w) (fun j => (sR j : Ω))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [MvPolynomial.aeval_C]
    · intro j; simp
  change algebraMap R Ω (chartCenterMap sR θR H) = _
  simp only [chartCenterMap, Polynomial.coe_eval₂RingHom, Polynomial.eval_map]
  rw [Polynomial.hom_eval₂, h1]; rfl

theorem algebraMap_eval_comp {R : Subalgebra (valuationRing k w) Ω} (σ : R →ₐ[valuationRing k w] Ω) (sR : ι → R) (θR : R) (s' : ι → Ω) (θ' : Ω)
    (hs : ∀ j, σ (sR j) = s' j) (hθ : σ θR = θ') (H : (MvPolynomial ι (valuationRing k w))[X]) :
    σ (chartCenterMap sR θR H) = (H.map (MvPolynomial.aeval s').toRingHom).eval θ' := by
  have : σ.toRingHom.comp (chartCenterMap sR θR) =
      Polynomial.eval₂RingHom (MvPolynomial.aeval (R := valuationRing k w) s').toRingHom θ' := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, chartCenterMap, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      change σ (MvPolynomial.eval₂Hom (algebraMap (valuationRing k w) R) sR c) = _
      induction c using MvPolynomial.induction_on with
      | C a => simp [MvPolynomial.aeval_C]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p j hp => simp only [map_mul, hp, MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X, hs,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]; simp [Polynomial.eval₂_mul]
    · simp [chartCenterMap, hθ]
  have h2 := congrArg (fun F => F H) this
  simp only [RingHom.comp_apply] at h2
  change σ (chartCenterMap sR θR H) = _ at h2
  rw [h2]
  simp [Polynomial.eval_map]

end

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
open Desingularization.SemistableReduction.RegularModels.ChartExpansion
theorem exists_clear_denominators (s : Set Ω) (f : Polynomial Ω) (hf : ∀ n, f.coeff n ∈ IntermediateField.adjoin k s) :
    ∃ D ∈ Algebra.adjoin k s, D ≠ 0 ∧ ∀ n, D * f.coeff n ∈ Algebra.adjoin k s := by
  classical
  have key : ∀ t : Finset ℕ, ∃ D ∈ Algebra.adjoin k s, D ≠ 0 ∧ ∀ n ∈ t, D * f.coeff n ∈ Algebra.adjoin k s := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, one_ne_zero, by simp⟩
    | insert n t _ ih =>
      obtain ⟨D, hD, hD0, hDt⟩ := ih
      obtain ⟨r, hr, q, hq, he⟩ := IntermediateField.mem_adjoin_iff_div.1 (hf n)
      by_cases hq0 : q = 0
      · refine ⟨D, hD, hD0, ?_⟩
        intro m hm
        rcases Finset.mem_insert.1 hm with rfl | hm
        · rw [he, hq0, div_zero, mul_zero]; exact zero_mem _
        · exact hDt m hm
      · refine ⟨q * D, mul_mem hq hD, mul_ne_zero hq0 hD0, ?_⟩
        intro m hm
        rcases Finset.mem_insert.1 hm with rfl | hm
        · have : q * D * f.coeff m = D * r := by rw [he]; field_simp
          rw [this]; exact mul_mem hD hr
        · rw [mul_assoc]; exact mul_mem hq (hDt m hm)
  obtain ⟨D, hD, hD0, hDt⟩ := key f.support
  refine ⟨D, hD, hD0, fun n => ?_⟩
  by_cases hn : n ∈ f.support
  · exact hDt n hn
  · rw [Polynomial.notMem_support_iff.1 hn, mul_zero]; exact zero_mem _

theorem mul_far_root_eq {w : Valuation Ω ℝ≥0} {f : Polynomial Ω} {a : Ω} {ρ : ℝ≥0} (h : FarFromRoots w f a ρ)
    {D : Ω} (hD : D ≠ 0) : FarFromRoots w (Polynomial.C D * f) a ρ := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [h1], by simp [Polynomial.derivative_C_mul, h2, hD], fun i hi => ?_⟩
  have e : ∀ g : Polynomial Ω, Polynomial.C D * g = D • g := fun g => (Polynomial.smul_eq_C_mul D).symm
  rw [e, map_smul, Polynomial.eval_smul, smul_eq_mul, ← e, Polynomial.derivative_C_mul,
    Polynomial.eval_mul, Polynomial.eval_C, map_mul, map_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h3 i hi) zero_le

theorem sup_adjoin_simple_eq (s : Set Ω) (c : Ω) :
    IntermediateField.adjoin k s ⊔ k⟮c⟯ = IntermediateField.adjoin k (insert c s) := by
  rw [Set.insert_eq, IntermediateField.adjoin_union, sup_comm]

end

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {l : IntermediateField k Ω} (S : MonomialChart w l)

theorem affine_change_eq : ∃ B, IsAffine w l B ∧ S.R = center w B := by
  obtain ⟨B, hB, h⟩ := S.aff
  exact ⟨B, hB, SetLike.coe_injective (h.trans (coe_center (w := w) B).symm)⟩

theorem valuation_change_le_one {f : Ω} (hf : f ∈ S.R) : w f ≤ 1 := by
  obtain ⟨B, hB, h⟩ := affine_change_eq S; rw [h] at hf; exact center_le_one hB.2.1 f hf

theorem change_mem_fractionField {f : Ω} (hf : f ∈ S.R) : f ∈ l := by
  obtain ⟨B, hB, h⟩ := affine_change_eq S; rw [h] at hf
  obtain ⟨g, hg, h', hh, -, rfl⟩ := hf
  have hl : ∀ x ∈ B, x ∈ l := fun x hx => (hB.2.2 x).2 ⟨x, hx, 1, one_mem _, by simp⟩
  exact l.div_mem (hl g hg) (hl h' hh)

theorem inv_mem_of_change {f : Ω} (hf : f ∈ S.R) (h1 : w f = 1) : f⁻¹ ∈ S.R := by
  obtain ⟨B, -, h⟩ := affine_change_eq S; rw [h] at hf ⊢; exact inv_mem_center hf h1

theorem change_uniformizer_mem (i : S.Index) : S.parameter i ∈ S.R := by
  rcases i with i | i | i
  · exact (S.x_mem i).1
  · exact (S.y_mem i).1
  · exact S.W_mem i

end
end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ChartExchange

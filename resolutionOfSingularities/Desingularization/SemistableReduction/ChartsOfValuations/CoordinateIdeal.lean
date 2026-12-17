import Desingularization.SemistableReduction.ChartsOfValuations.ChartExistenceProperties
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts.CoordinateIdeal
open Desingularization.SemistableReduction.LocalMonomialization

variable (k : Type u) [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)
  {σ : Type} (t : σ → Ω) (θ : Ω)

noncomputable def evalCoords : (MvPolynomial σ k)[X] →+* Ω := eval₂RingHom (MvPolynomial.aeval t).toRingHom θ

abbrev adjoinThetaCoords : Subalgebra k Ω := Algebra.adjoin k (insert θ (Set.range t))

abbrev centerLocalization : Subalgebra k Ω := localizationAtCenterSubalgebra w (adjoinThetaCoords k t θ)

theorem evalCoords_mem_adjoinThetaCoords (H : (MvPolynomial σ k)[X]) : evalCoords k t θ H ∈ adjoinThetaCoords k t θ := by
  induction H using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a =>
    have ha : MvPolynomial.aeval t a ∈ adjoinThetaCoords k t θ := by
      have : MvPolynomial.aeval t a ∈ Algebra.adjoin k (Set.range t) := by
        rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨a, rfl⟩
      exact Algebra.adjoin_mono (Set.subset_insert _ _) this
    have hθ : θ ∈ adjoinThetaCoords k t θ := Algebra.subset_adjoin (Set.mem_insert _ _)
    rw [evalCoords, coe_eval₂RingHom, eval₂_monomial]
    exact mul_mem ha (pow_mem hθ n)

@[simp] theorem evalCoords_C_X (j : σ) : evalCoords k t θ (Polynomial.C (MvPolynomial.X j)) = t j := by simp [evalCoords]

@[simp] theorem evalCoords_X : evalCoords k t θ (X : (MvPolynomial σ k)[X]) = θ := by simp [evalCoords]

theorem mem_centerLocalization_iff (f : Ω) :
    f ∈ centerLocalization k w t θ ↔ ∃ g ∈ adjoinThetaCoords k t θ, ∃ h ∈ adjoinThetaCoords k t θ, w h = 1 ∧ f = g / h := Iff.rfl

theorem mem_centerLocalization_of_mem {f : Ω} (hf : f ∈ adjoinThetaCoords k t θ) : f ∈ centerLocalization k w t θ :=
  ⟨f, hf, 1, one_mem _, by simp, by simp⟩

noncomputable def evalCenter : (MvPolynomial σ k)[X] →+* centerLocalization k w t θ :=
  (evalCoords k t θ).codRestrict (centerLocalization k w t θ) (fun H => mem_centerLocalization_of_mem k w t θ (evalCoords_mem_adjoinThetaCoords k t θ H))

@[simp] theorem coe_evalCenter (H : (MvPolynomial σ k)[X]) : (evalCenter k w t θ H : Ω) = evalCoords k t θ H := rfl

theorem exists_evalCoords_eq_of_mem {b : Ω} (hb : b ∈ adjoinThetaCoords k t θ) : ∃ H, evalCoords k t θ H = b := by
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨i, rfl⟩
    · exact ⟨X, by simp⟩
    · exact ⟨Polynomial.C (MvPolynomial.X i), by simp⟩
  | algebraMap r => exact ⟨Polynomial.C (MvPolynomial.C r), by simp [evalCoords]⟩
  | add x y _ _ hx hy =>
    obtain ⟨H, rfl⟩ := hx; obtain ⟨H', rfl⟩ := hy; exact ⟨H + H', map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨H, rfl⟩ := hx; obtain ⟨H', rfl⟩ := hy; exact ⟨H * H', map_mul _ _ _⟩

theorem exists_mul_evalCenter_eq_evalCenter (f : centerLocalization k w t θ) : ∃ a s, w (evalCoords k t θ s) = 1 ∧ f * evalCenter k w t θ s = evalCenter k w t θ a := by
  obtain ⟨g, hg, h, hh, h1, hf⟩ := (mem_centerLocalization_iff k w t θ _).1 f.2
  obtain ⟨a, rfl⟩ := exists_evalCoords_eq_of_mem k t θ hg
  obtain ⟨s, rfl⟩ := exists_evalCoords_eq_of_mem k t θ hh
  refine ⟨a, s, h1, Subtype.ext ?_⟩
  have h0 : evalCoords k t θ s ≠ 0 := by intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
  simp only [MulMemClass.coe_mul, coe_evalCenter, hf]
  field_simp

theorem isUnit_of_valuation_eq_one (f : centerLocalization k w t θ) (hf : w (f : Ω) = 1) : IsUnit f := by
  obtain ⟨g, hg, h, hh, h1, hfe⟩ := (mem_centerLocalization_iff k w t θ _).1 f.2
  have h0 : h ≠ 0 := by rintro rfl; simp at h1
  have hg1 : w g = 1 := by rw [hfe, map_div₀, h1, div_one] at hf; exact hf
  have g0 : g ≠ 0 := by rintro rfl; simp at hg1
  refine isUnit_iff_exists_inv.2 ⟨⟨h / g, (mem_centerLocalization_iff k w t θ _).2 ⟨h, hh, g, hg, hg1, rfl⟩⟩,
    Subtype.ext ?_⟩
  simp only [MulMemClass.coe_mul, OneMemClass.coe_one]
  rw [hfe]; field_simp

variable {k w t θ}

def maximalIdeal (hR1 : ∀ f ∈ centerLocalization k w t θ, w f ≤ 1) : Ideal (centerLocalization k w t θ) where
  carrier := {f | w (f : Ω) < 1}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    show w ((a : Ω) + b) < 1
    exact (Valuation.map_add w _ _).trans_lt (max_lt ha hb)
  smul_mem' := by
    intro c f hf
    show w ((c : Ω) * f) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (hR1 _ c.2)) hf

theorem maximalIdeal_isPrime (hR1 : ∀ f ∈ centerLocalization k w t θ, w f ≤ 1) : (maximalIdeal hR1).IsPrime := by
  refine ⟨fun h => ?_, fun {a b} hab => ?_⟩
  · have : (1 : centerLocalization k w t θ) ∈ maximalIdeal hR1 := (Ideal.eq_top_iff_one _).1 h
    change w ((1 : centerLocalization k w t θ) : Ω) < 1 at this
    simp at this
  · by_contra hc
    rw [not_or] at hc
    have ha := le_antisymm (hR1 _ a.2) (not_lt.1 hc.1)
    have hb := le_antisymm (hR1 _ b.2) (not_lt.1 hc.2)
    change w ((a : Ω) * b) < 1 at hab
    rw [map_mul, ha, hb, mul_one] at hab
    exact lt_irrefl _ hab

variable (k w t θ) {ι : Type} [Fintype ι] (e : ι → σ)

noncomputable def coordinateIdeal : Ideal (centerLocalization k w t θ) :=
  Ideal.span (Set.range fun i => evalCenter k w t θ (Polynomial.C (MvPolynomial.X (e i))))

theorem coordinateIdeal_le_maximalIdeal (hR1 : ∀ f ∈ centerLocalization k w t θ, w f ≤ 1) (he : ∀ i, w (t (e i)) < 1) :
    coordinateIdeal k w t θ e ≤ maximalIdeal hR1 := by
  rw [coordinateIdeal, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  show w (evalCoords k t θ _) < 1
  rw [evalCoords_C_X]; exact he i

theorem memIdealSpan_iff_mem_coordinateIdeal (he : ∀ i, t (e i) ∈ centerLocalization k w t θ) (f : Ω) :
    MemIdealSpan (centerLocalization k w t θ) (fun i => t (e i)) f ↔ ∃ hf : f ∈ centerLocalization k w t θ, (⟨f, hf⟩ : centerLocalization k w t θ) ∈ coordinateIdeal k w t θ e := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨sum_mem fun i _ => mul_mem (ha i) (he i), ?_⟩
    rw [coordinateIdeal, Ideal.mem_span_range_iff_exists_fun]
    exact ⟨fun i => ⟨a i, ha i⟩, Subtype.ext (by simp)⟩
  · rintro ⟨hf, hm⟩
    rw [coordinateIdeal, Ideal.mem_span_range_iff_exists_fun] at hm
    obtain ⟨c, hc⟩ := hm
    refine ⟨fun i => c i, fun i => (c i).2, ?_⟩
    have := congrArg Subtype.val hc
    simpa using this.symm

open Classical in
noncomputable def evalZeroOnRange : MvPolynomial σ k →+* MvPolynomial σ k :=
  (MvPolynomial.aeval fun i => if i ∈ Set.range e then 0 else MvPolynomial.X i).toRingHom

noncomputable def mapEvalZeroOnRange : (MvPolynomial σ k)[X] →+* (MvPolynomial σ k)[X] := mapRingHom (evalZeroOnRange k e)

theorem evalCenter_mapEvalZeroOnRange_sub_mem_coordinateIdeal (H : (MvPolynomial σ k)[X]) :
    evalCenter k w t θ (mapEvalZeroOnRange k e H) - evalCenter k w t θ H ∈ coordinateIdeal k w t θ e := by
  have key : (Ideal.Quotient.mk (coordinateIdeal k w t θ e)).comp ((evalCenter k w t θ).comp (mapEvalZeroOnRange k e)) =
      (Ideal.Quotient.mk _).comp (evalCenter k w t θ) := by
    apply Polynomial.ringHom_ext
    · intro a
      have : (((Ideal.Quotient.mk (coordinateIdeal k w t θ e)).comp ((evalCenter k w t θ).comp Polynomial.C)).comp
          (evalZeroOnRange k e)) = (Ideal.Quotient.mk _).comp ((evalCenter k w t θ).comp Polynomial.C) := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp [evalZeroOnRange]
        · intro i
          simp only [evalZeroOnRange, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe, MvPolynomial.aeval_X]
          split_ifs with hi
          · obtain ⟨j, rfl⟩ := hi
            rw [Polynomial.C_0, map_zero, map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.subset_span ⟨j, rfl⟩
          · rfl
      simpa [mapEvalZeroOnRange] using RingHom.congr_fun this a
    · simp [mapEvalZeroOnRange]
  exact Ideal.Quotient.eq.1 (by simpa using RingHom.congr_fun key H)

variable {k t θ}

theorem dvd_of_evalCoords_eq_zero (hind : AlgebraicIndependent k t) {G : (MvPolynomial σ k)[X]} (hGm : G.Monic)
    (hGi : Irreducible G) (hG0 : evalCoords k t θ G = 0) {F : (MvPolynomial σ k)[X]} (hF : evalCoords k t θ F = 0) :
    G ∣ F := by
  let _ : Algebra (MvPolynomial σ k) Ω := (MvPolynomial.aeval t).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (MvPolynomial σ k) Ω) := fun a b h => hind h
  have : Module.IsTorsionFree (MvPolynomial σ k) Ω :=
    (Module.isTorsionFree_iff_algebraMap_injective).2 hinj
  have hev : ∀ F, Polynomial.aeval θ F = evalCoords k t θ F := fun F => rfl
  have hint : IsIntegral (MvPolynomial σ k) θ := ⟨G, hGm, by rw [← hG0]; rfl⟩
  have h1 : minpoly _ θ ∣ G := minpoly.isIntegrallyClosed_dvd hint (by rw [hev]; exact hG0)
  have h2 : minpoly _ θ ∣ F := minpoly.isIntegrallyClosed_dvd hint (by rw [hev]; exact hF)
  obtain ⟨c, hc⟩ := h1
  rcases hGi.isUnit_or_isUnit hc with hu | hu
  · exact absurd hu (minpoly.not_isUnit _ _)
  · have : G ∣ minpoly _ θ := ⟨↑hu.unit⁻¹, by rw [hc, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
    exact this.trans h2

end Desingularization.SemistableReduction.Charts.CoordinateIdeal

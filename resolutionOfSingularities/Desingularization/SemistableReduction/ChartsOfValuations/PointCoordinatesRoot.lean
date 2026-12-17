import Desingularization.SemistableReduction.ChartsOfValuations.PointCoordinatesNearness
open Polynomial Desingularization.SemistableReduction.LocalMonomialization
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts.ChartPolynomialRoot

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem dvd_of_eval_map_eq_zero {σ : Type} [Finite σ] {t : σ → Ω} (ht : AlgebraicIndependent k t)
    {G : (MvPolynomial σ k)[X]} (hG : Irreducible G) (hm : G.Monic) {θ : Ω}
    (h0 : (G.map (MvPolynomial.aeval t).toRingHom).eval θ = 0) {p : (MvPolynomial σ k)[X]}
    (hp : (p.map (MvPolynomial.aeval t).toRingHom).eval θ = 0) : G ∣ p := by
  let _ : Algebra (MvPolynomial σ k) Ω := (MvPolynomial.aeval t).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (MvPolynomial σ k) Ω) := ht
  have : FaithfulSMul (MvPolynomial σ k) Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have hae : ∀ q : (MvPolynomial σ k)[X],
      Polynomial.aeval θ q = (q.map (MvPolynomial.aeval t).toRingHom).eval θ := fun q => by
    rw [aeval_def, eval_map]; rfl
  have hint : IsIntegral (MvPolynomial σ k) θ := ⟨G, hm, by rw [← aeval_def, hae, h0]⟩
  have h1 : minpoly _ θ ∣ G := minpoly.isIntegrallyClosed_dvd hint (by rw [hae]; exact h0)
  have h2 : minpoly _ θ ∣ p := minpoly.isIntegrallyClosed_dvd hint (by rw [hae]; exact hp)
  obtain ⟨c, hc⟩ := h1
  rcases hG.isUnit_or_isUnit hc with hu | hu
  · exact absurd hu (minpoly.not_isUnit _ θ)
  · have : G ∣ minpoly _ θ := by
      rw [← hu.dvd_mul_right, ← hc]
    exact this.trans h2

variable {K : IntermediateField k Ω} {C : MonomialChart w K} {θ : Ω} {G : (MvPolynomial C.CoordinateIndex k)[X]}
  {F : Type u} [Field F] [Algebra k F] (v : Valuation F ℝ≥0) (P : C.R →ₐ[k] F)

theorem comp_aeval_coordsInChart (φ : C.R →ₐ[k] F) : (φ : C.R →+* F).comp (MvPolynomial.aeval (coordsInChart C)).toRingHom =
    (MvPolynomial.aeval (R := k) fun i => φ (coordsInChart C i)).toRingHom := by
  refine RingHom.ext fun p => ?_
  change φ (MvPolynomial.aeval (coordsInChart C) p) = MvPolynomial.aeval (fun i => φ (coordsInChart C i)) p
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem polynomialInChart_map (φ : C.R →ₐ[k] F) : (polynomialInChart C G).map (φ : C.R →+* F) =
    G.map (MvPolynomial.aeval (R := k) fun i => φ (coordsInChart C i)).toRingHom := by
  rw [polynomialInChart, Polynomial.map_map, comp_aeval_coordsInChart]

theorem eval_map_thetaInChart_eq_zero (h : C.IsStandardEtale θ G) (φ : C.R →ₐ[k] F) :
    (G.map (MvPolynomial.aeval (R := k) fun i => φ (coordsInChart C i)).toRingHom).eval (φ (thetaInChart h)) = 0 := by
  rw [← polynomialInChart_map]
  have := map_eval_eq_eval_map (φ : C.R →+* F) (polynomialInChart C G) (thetaInChart h)
  rw [polynomialInChart_eval_thetaInChart h, map_zero] at this; exact this.symm

theorem valuation_aeval_sub_aeval_lt_one (hP1 : ∀ f, v (P f) ≤ 1) (T : C.CoordinateIndex → F) (hT : ∀ i, v (T i - P (coordsInChart C i)) < 1)
    (q : MvPolynomial C.CoordinateIndex k) :
    v (MvPolynomial.aeval T q) ≤ 1 ∧ v (MvPolynomial.aeval (fun i => P (coordsInChart C i)) q) ≤ 1 ∧
      v (MvPolynomial.aeval T q - MvPolynomial.aeval (fun i => P (coordsInChart C i)) q) < 1 := by
  have hk := valuation_algebraMap_le_one v P hP1
  refine forall_mem_adjoin_sub_lt v (MvPolynomial.aeval T) (MvPolynomial.aeval (fun i => P (coordsInChart C i))) hk 1 one_pos
    (Set.range MvPolynomial.X) ?_ q (by rw [MvPolynomial.adjoin_range_X]; trivial)
  rintro _ ⟨j, rfl⟩
  simp only [MvPolynomial.aeval_X]
  refine ⟨?_, hP1 _, hT j⟩
  have e : T j = P (coordsInChart C j) + (T j - P (coordsInChart C j)) := by ring
  rw [e]; exact (v.map_add _ _).trans (max_le (hP1 _) (hT j).le)

theorem exists_root_valuation_sub_lt_one [IsAlgClosed F] (h : C.IsStandardEtale θ G) (hP1 : ∀ f, v (P f) ≤ 1) (T : C.CoordinateIndex → F)
    (hT : ∀ i, v (T i - P (coordsInChart C i)) < 1) :
    ∃ Θ, (G.map (MvPolynomial.aeval T).toRingHom).eval Θ = 0 ∧ v (Θ - P (thetaInChart h)) < 1 := by
  set GT := G.map (MvPolynomial.aeval T).toRingHom with hGT
  have h1 := eval_map_sub_lt v G (MvPolynomial.aeval T).toRingHom
    (MvPolynomial.aeval (fun i => P (coordsInChart C i))).toRingHom 1 one_pos
    (fun i => (valuation_aeval_sub_aeval_lt_one v P hP1 T hT (G.coeff i)).2.2) (hP1 (thetaInChart h))
  rw [eval_map_thetaInChart_eq_zero h P, sub_zero, ← hGT] at h1
  have hm : GT.Monic := h.1.map _
  rw [(IsAlgClosed.splits GT).eval_eq_prod_roots_of_monic hm, map_multiset_prod, Multiset.map_map] at h1
  by_contra H
  push Not at H
  refine absurd h1 (not_lt.2 (Multiset.one_le_prod_of_one_le fun x hx => ?_))
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
  have hr' : GT.eval r = 0 := (mem_roots hm.ne_zero).1 hr
  simp only [Function.comp_apply]
  rw [Valuation.map_sub_swap]
  exact H r hr'

end Desingularization.SemistableReduction.Charts.ChartPolynomialRoot

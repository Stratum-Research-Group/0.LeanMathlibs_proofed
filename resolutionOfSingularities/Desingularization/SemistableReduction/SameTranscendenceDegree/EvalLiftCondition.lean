import Desingularization.SemistableReduction.SameTranscendenceDegree.ApproxByTruncation
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts
namespace TaylorExpansion
open Desingularization.SemistableReduction.LocalMonomialization

section
variable {k : Type*} [Field k] {σ : Type*} {T : Type*} [CommRing T] [Algebra k T]

theorem constantCoeff_evalPoint (b : σ → PowerSeries T) (F : PowerSeries T) (H : (MvPolynomial σ k)[X]) :
    PowerSeries.constantCoeff (evalPoint b F H) =
      evalPoint (fun j => PowerSeries.constantCoeff (b j)) (PowerSeries.constantCoeff F) H :=
  map_evalPoint _ (fun c => by simp [PowerSeries.algebraMap_apply]) b F H

theorem exists_evalPoint_eq_zero_of_isUnit_derivative {G : (MvPolynomial σ k)[X]} (hG : G.Monic) (a : σ → T) (x₀ : T) (h0 : evalPoint a x₀ G = 0)
    (h1 : IsUnit (evalPoint a x₀ (derivative G))) (b : σ → PowerSeries T)
    (hb : ∀ j, PowerSeries.constantCoeff (b j) = a j) :
    ∃ Th : PowerSeries T, evalPoint b Th G = 0 ∧ PowerSeries.constantCoeff Th = x₀ := by
  have hf : (G.map (MvPolynomial.aeval (R := k) b).toRingHom).Monic := hG.map _
  have hev : ∀ (H : (MvPolynomial σ k)[X]) F,
      (H.map (MvPolynomial.aeval (R := k) b).toRingHom).eval F = evalPoint b F H := fun H F => by
    rw [eval_map]; rfl
  have hb' : (fun j => PowerSeries.constantCoeff (b j)) = a := funext hb
  have hcc : ∀ H : (MvPolynomial σ k)[X],
      PowerSeries.constantCoeff (evalPoint b (PowerSeries.C x₀) H) = evalPoint a x₀ H := by
    intro H; rw [constantCoeff_evalPoint, hb', PowerSeries.constantCoeff_C]
  have e1 : (G.map (MvPolynomial.aeval (R := k) b).toRingHom).eval (PowerSeries.C x₀) ∈
      Ideal.span {PowerSeries.X} := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, hev, hcc, h0]
  have e2 : IsUnit (Ideal.Quotient.mk (Ideal.span {PowerSeries.X})
      ((G.map (MvPolynomial.aeval (R := k) b).toRingHom).derivative.eval (PowerSeries.C x₀))) := by
    apply IsUnit.map
    rw [Polynomial.derivative_map, hev, PowerSeries.isUnit_iff_constantCoeff, hcc]
    exact h1
  obtain ⟨Th, hroot, hmem⟩ := HenselianRing.is_henselian (I := Ideal.span {PowerSeries.X}) _ hf
    (PowerSeries.C x₀) e1 e2
  refine ⟨Th, ?_, ?_⟩
  · rw [← hev]; exact hroot
  · rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C,
      sub_eq_zero] at hmem
    exact hmem

end

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {σ : Type} [Finite σ] {P : Type*} [CommRing P] [Algebra k P]

theorem exists_evalPoint_eq_of_mem_adjoin (t : σ → Ω) (θ : Ω) {g : Ω} (hg : g ∈ Algebra.adjoin k (insert θ (Set.range t))) :
    ∃ H : (MvPolynomial σ k)[X], evalPoint t θ H = g := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨j, rfl⟩
    · exact ⟨Polynomial.X, by simp⟩
    · exact ⟨Polynomial.C (MvPolynomial.X j), by simp⟩
  | algebraMap c => exact ⟨Polynomial.C (MvPolynomial.C c), by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨H, rfl⟩ := hx; obtain ⟨K, rfl⟩ := hy; exact ⟨H + K, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨H, rfl⟩ := hx; obtain ⟨K, rfl⟩ := hy; exact ⟨H * K, map_mul _ _ _⟩

theorem exists_mul_evalPoint_eq (t : σ → Ω) (θ : Ω) {x : Ω} (hx : x ∈ localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ (Set.range t)))) :
    ∃ H1 H2 : (MvPolynomial σ k)[X], w (evalPoint t θ H2) = 1 ∧ x * evalPoint t θ H2 = evalPoint t θ H1 := by
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hx
  obtain ⟨H1, rfl⟩ := exists_evalPoint_eq_of_mem_adjoin t θ hg
  obtain ⟨H2, rfl⟩ := exists_evalPoint_eq_of_mem_adjoin t θ hh
  refine ⟨H1, H2, h1, ?_⟩
  have : evalPoint t θ H2 ≠ 0 := by intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
  field_simp

structure EvalLiftCondition (w : Valuation Ω ℝ≥0) (t : σ → Ω) (θ : Ω) (G : (MvPolynomial σ k)[X]) (φ : σ → P)
    (Y : P) : Prop where
  indep : AlgebraicIndependent k t
  monic : G.Monic
  irr : Irreducible G
  root : evalPoint t θ G = 0
  root' : evalPoint φ Y G = 0
  unit : ∀ H : (MvPolynomial σ k)[X], w (evalPoint t θ H) = 1 → IsUnit (evalPoint φ Y H)

variable {t : σ → Ω} {θ : Ω} {G : (MvPolynomial σ k)[X]} {φ : σ → P} {Y : P}

theorem EvalLiftCondition.evalPoint_eq_zero_of_evalPoint_eq_zero (hd : EvalLiftCondition w t θ G φ Y) {H : (MvPolynomial σ k)[X]} (hH : evalPoint t θ H = 0) :
    evalPoint φ Y H = 0 := by
  obtain ⟨Q, hQ⟩ := dvd_of_evalPoint_eq_zero hd.indep hd.monic hd.irr hd.root hH
  rw [hQ, map_mul, hd.root', zero_mul]

noncomputable def liftFun (w : Valuation Ω ℝ≥0) (t : σ → Ω) (θ : Ω) (φ : σ → P) (Y : P)
    (x : localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ (Set.range t)))) : P :=
  evalPoint φ Y (Classical.choose (exists_mul_evalPoint_eq t θ x.2)) *
    Ring.inverse (evalPoint φ Y (Classical.choose (Classical.choose_spec (exists_mul_evalPoint_eq t θ x.2))))

theorem liftFun_mul_evalPoint (hd : EvalLiftCondition w t θ G φ Y) (x : localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ (Set.range t))))
    {H1 H2 : (MvPolynomial σ k)[X]} (h2 : w (evalPoint t θ H2) = 1) (hx : (x : Ω) * evalPoint t θ H2 = evalPoint t θ H1) :
    liftFun w t θ φ Y x * evalPoint φ Y H2 = evalPoint φ Y H1 := by
  obtain ⟨hK2, hK⟩ := Classical.choose_spec (Classical.choose_spec (exists_mul_evalPoint_eq t θ x.2))
  set K1 := Classical.choose (exists_mul_evalPoint_eq t θ x.2)
  set K2 := Classical.choose (Classical.choose_spec (exists_mul_evalPoint_eq t θ x.2))
  have h0 : evalPoint t θ (H1 * K2 - K1 * H2) = 0 := by
    rw [map_sub, map_mul, map_mul, ← hx, ← hK]; ring
  have h0' := hd.evalPoint_eq_zero_of_evalPoint_eq_zero h0
  rw [map_sub, map_mul, map_mul, sub_eq_zero] at h0'
  have hu := hd.unit K2 hK2
  show evalPoint φ Y K1 * Ring.inverse (evalPoint φ Y K2) * evalPoint φ Y H2 = evalPoint φ Y H1
  calc evalPoint φ Y K1 * Ring.inverse (evalPoint φ Y K2) * evalPoint φ Y H2
      = Ring.inverse (evalPoint φ Y K2) * (evalPoint φ Y K1 * evalPoint φ Y H2) := by ring
    _ = Ring.inverse (evalPoint φ Y K2) * evalPoint φ Y K2 * evalPoint φ Y H1 := by rw [← h0']; ring
    _ = evalPoint φ Y H1 := by rw [Ring.inverse_mul_cancel _ hu, one_mul]

theorem liftFun_eq_of_mul_evalPoint (hd : EvalLiftCondition w t θ G φ Y) {x : localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ (Set.range t)))}
    {F : P} {H1 H2 : (MvPolynomial σ k)[X]} (h2 : w (evalPoint t θ H2) = 1) (hx : (x : Ω) * evalPoint t θ H2 = evalPoint t θ H1)
    (hF : F * evalPoint φ Y H2 = evalPoint φ Y H1) : liftFun w t θ φ Y x = F :=
  ((hd.unit H2 h2).mul_left_inj).1 ((liftFun_mul_evalPoint hd x h2 hx).trans hF.symm)

noncomputable def liftAlgHom (hd : EvalLiftCondition w t θ G φ Y) :
    localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ (Set.range t))) →ₐ[k] P where
  toFun := liftFun w t θ φ Y
  map_one' := liftFun_eq_of_mul_evalPoint hd (H1 := 1) (H2 := 1) (by rw [map_one, map_one])
    (by rw [map_one, mul_one]; rfl) (by rw [map_one, mul_one])
  map_mul' x y := by
    obtain ⟨H1, H2, h2, hx⟩ := exists_mul_evalPoint_eq t θ x.2
    obtain ⟨K1, K2, k2, hy⟩ := exists_mul_evalPoint_eq t θ y.2
    refine liftFun_eq_of_mul_evalPoint hd (H1 := H1 * K1) (H2 := H2 * K2) (by rw [map_mul, map_mul, h2, k2, one_mul])
      (by rw [map_mul, map_mul, Subalgebra.coe_mul, ← hx, ← hy]; ring) ?_
    rw [map_mul, map_mul, ← liftFun_mul_evalPoint hd x h2 hx, ← liftFun_mul_evalPoint hd y k2 hy]; ring
  map_zero' := liftFun_eq_of_mul_evalPoint hd (H1 := 0) (H2 := 1) (by rw [map_one, map_one])
    (by rw [map_one, mul_one, map_zero]; rfl) (by rw [map_one, mul_one, map_zero])
  map_add' x y := by
    obtain ⟨H1, H2, h2, hx⟩ := exists_mul_evalPoint_eq t θ x.2
    obtain ⟨K1, K2, k2, hy⟩ := exists_mul_evalPoint_eq t θ y.2
    refine liftFun_eq_of_mul_evalPoint hd (H1 := H1 * K2 + K1 * H2) (H2 := H2 * K2)
      (by rw [map_mul, map_mul, h2, k2, one_mul])
      (by simp only [map_add, map_mul, Subalgebra.coe_add]; rw [← hx, ← hy]; ring) ?_
    simp only [map_add, map_mul]
    rw [← liftFun_mul_evalPoint hd x h2 hx, ← liftFun_mul_evalPoint hd y k2 hy]; ring
  commutes' c := liftFun_eq_of_mul_evalPoint hd (H1 := Polynomial.C (MvPolynomial.C c)) (H2 := 1)
    (by rw [map_one, map_one])
    (by rw [map_one, mul_one, evalPoint_C, MvPolynomial.aeval_C]; rfl)
    (by rw [map_one, mul_one, evalPoint_C, MvPolynomial.aeval_C])

theorem liftAlgHom_mul_evalPoint (hd : EvalLiftCondition w t θ G φ Y) (x : localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ (Set.range t))))
    {H1 H2 : (MvPolynomial σ k)[X]} (h2 : w (evalPoint t θ H2) = 1) (hx : (x : Ω) * evalPoint t θ H2 = evalPoint t θ H1) :
    liftAlgHom hd x * evalPoint φ Y H2 = evalPoint φ Y H1 := liftFun_mul_evalPoint hd x h2 hx

end

end TaylorExpansion
end Desingularization.SemistableReduction.GoodCharts

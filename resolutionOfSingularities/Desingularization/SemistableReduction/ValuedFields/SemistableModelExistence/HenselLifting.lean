import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.PowerSeriesEvaluationClosure
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion
namespace BinomialSeriesExpansion
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

section
variable {k : Type*} [CommRing k] {σ : Type*} {T : Type*} [CommRing T] [Algebra k T]

theorem constantCoeff_eval (b : σ → PowerSeries T) (F : PowerSeries T) (H : (MvPolynomial σ k)[X]) :
    PowerSeries.constantCoeff (eval b F H) =
      eval (fun j => PowerSeries.constantCoeff (b j)) (PowerSeries.constantCoeff F) H :=
  map_eval _ (fun c => by simp [PowerSeries.algebraMap_apply]) b F H

theorem exists_root_hensel {G : (MvPolynomial σ k)[X]} (hG : G.Monic) (a : σ → T) (x₀ : T) (h0 : eval a x₀ G = 0)
    (h1 : IsUnit (eval a x₀ (derivative G))) (b : σ → PowerSeries T)
    (hb : ∀ j, PowerSeries.constantCoeff (b j) = a j) :
    ∃ Th : PowerSeries T, eval b Th G = 0 ∧ PowerSeries.constantCoeff Th = x₀ := by
  have hf : (G.map (MvPolynomial.aeval (R := k) b).toRingHom).Monic := hG.map _
  have hev : ∀ (H : (MvPolynomial σ k)[X]) F,
      (H.map (MvPolynomial.aeval (R := k) b).toRingHom).eval F = eval b F H := fun H F => by
    rw [eval_map]; rfl
  have hb' : (fun j => PowerSeries.constantCoeff (b j)) = a := funext hb
  have hcc : ∀ H : (MvPolynomial σ k)[X],
      PowerSeries.constantCoeff (eval b (PowerSeries.C x₀) H) = eval a x₀ H := by
    intro H; rw [constantCoeff_eval, hb', PowerSeries.constantCoeff_C]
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
  {σ : Type} {P : Type*} [CommRing P] [Algebra (valuationRing k w) P]

theorem eval_surjective (t : σ → Ω) (θ : Ω) {g : Ω}
    (hg : g ∈ Algebra.adjoin (valuationRing k w) (insert θ (Set.range t))) :
    ∃ H : (MvPolynomial σ (valuationRing k w))[X], eval t θ H = g := by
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

theorem exists_representative (t : σ → Ω) (θ : Ω) {x : Ω}
    (hx : x ∈ center w (Algebra.adjoin (valuationRing k w) (insert θ (Set.range t)))) :
    ∃ H1 H2 : (MvPolynomial σ (valuationRing k w))[X], w (eval t θ H2) = 1 ∧ x * eval t θ H2 = eval t θ H1 := by
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hx
  obtain ⟨H1, rfl⟩ := eval_surjective t θ hg
  obtain ⟨H2, rfl⟩ := eval_surjective t θ hh
  refine ⟨H1, H2, h1, ?_⟩
  have : eval t θ H2 ≠ 0 := by intro h0; rw [h0, map_zero] at h1; exact zero_ne_one h1
  field_simp

variable (k w) in
structure LiftingData (t : σ → Ω) (θ : Ω) (φ : σ → P) (Y : P) : Prop where
  ker : ∀ {H : (MvPolynomial σ (valuationRing k w))[X]}, eval t θ H = 0 → eval φ Y H = 0
  unit : ∀ H : (MvPolynomial σ (valuationRing k w))[X], w (eval t θ H) = 1 → IsUnit (eval φ Y H)

variable {t : σ → Ω} {θ : Ω} {φ : σ → P} {Y : P}

variable (k w) in
noncomputable def lift (t : σ → Ω) (θ : Ω) (φ : σ → P) (Y : P)
    (x : center w (Algebra.adjoin (valuationRing k w) (insert θ (Set.range t)))) : P :=
  eval φ Y (Classical.choose (exists_representative t θ x.2)) *
    Ring.inverse (eval φ Y (Classical.choose (Classical.choose_spec (exists_representative t θ x.2))))

theorem lift_spec (hd : LiftingData k w t θ φ Y)
    (x : center w (Algebra.adjoin (valuationRing k w) (insert θ (Set.range t))))
    {H1 H2 : (MvPolynomial σ (valuationRing k w))[X]} (h2 : w (eval t θ H2) = 1)
    (hx : (x : Ω) * eval t θ H2 = eval t θ H1) :
    lift k w t θ φ Y x * eval φ Y H2 = eval φ Y H1 := by
  obtain ⟨hK2, hK⟩ := Classical.choose_spec (Classical.choose_spec (exists_representative t θ x.2))
  set K1 := Classical.choose (exists_representative t θ x.2)
  set K2 := Classical.choose (Classical.choose_spec (exists_representative t θ x.2))
  have h0 : eval t θ (H1 * K2 - K1 * H2) = 0 := by
    rw [map_sub, map_mul, map_mul, ← hx, ← hK]; ring
  have h0' := hd.ker h0
  rw [map_sub, map_mul, map_mul, sub_eq_zero] at h0'
  have hu := hd.unit K2 hK2
  show eval φ Y K1 * Ring.inverse (eval φ Y K2) * eval φ Y H2 = eval φ Y H1
  calc eval φ Y K1 * Ring.inverse (eval φ Y K2) * eval φ Y H2
      = Ring.inverse (eval φ Y K2) * (eval φ Y K1 * eval φ Y H2) := by ring
    _ = Ring.inverse (eval φ Y K2) * eval φ Y K2 * eval φ Y H1 := by rw [← h0']; ring
    _ = eval φ Y H1 := by rw [Ring.inverse_mul_cancel _ hu, one_mul]

theorem lift_unique (hd : LiftingData k w t θ φ Y)
    {x : center w (Algebra.adjoin (valuationRing k w) (insert θ (Set.range t)))}
    {F : P} {H1 H2 : (MvPolynomial σ (valuationRing k w))[X]} (h2 : w (eval t θ H2) = 1)
    (hx : (x : Ω) * eval t θ H2 = eval t θ H1)
    (hF : F * eval φ Y H2 = eval φ Y H1) : lift k w t θ φ Y x = F :=
  ((hd.unit H2 h2).mul_left_inj).1 ((lift_spec hd x h2 hx).trans hF.symm)

noncomputable def liftAlgHom (hd : LiftingData k w t θ φ Y) :
    center w (Algebra.adjoin (valuationRing k w) (insert θ (Set.range t))) →ₐ[valuationRing k w] P where
  toFun := lift k w t θ φ Y
  map_one' := lift_unique hd (H1 := 1) (H2 := 1) (by rw [map_one, map_one])
    (by rw [map_one, mul_one]; rfl) (by rw [map_one, mul_one])
  map_mul' x y := by
    obtain ⟨H1, H2, h2, hx⟩ := exists_representative t θ x.2
    obtain ⟨K1, K2, k2, hy⟩ := exists_representative t θ y.2
    refine lift_unique hd (H1 := H1 * K1) (H2 := H2 * K2)
      (by rw [map_mul, map_mul, h2, k2, one_mul])
      (by rw [map_mul, map_mul, Subalgebra.coe_mul, ← hx, ← hy]; ring) ?_
    rw [map_mul, map_mul, ← lift_spec hd x h2 hx, ← lift_spec hd y k2 hy]; ring
  map_zero' := lift_unique hd (H1 := 0) (H2 := 1) (by rw [map_one, map_one])
    (by rw [map_one, mul_one, map_zero]; rfl) (by rw [map_one, mul_one, map_zero])
  map_add' x y := by
    obtain ⟨H1, H2, h2, hx⟩ := exists_representative t θ x.2
    obtain ⟨K1, K2, k2, hy⟩ := exists_representative t θ y.2
    refine lift_unique hd (H1 := H1 * K2 + K1 * H2) (H2 := H2 * K2)
      (by rw [map_mul, map_mul, h2, k2, one_mul])
      (by simp only [map_add, map_mul, Subalgebra.coe_add]; rw [← hx, ← hy]; ring) ?_
    simp only [map_add, map_mul]
    rw [← lift_spec hd x h2 hx, ← lift_spec hd y k2 hy]; ring
  commutes' c := lift_unique hd (H1 := Polynomial.C (MvPolynomial.C c)) (H2 := 1)
    (by rw [map_one, map_one])
    (by rw [map_one, mul_one, eval_C, MvPolynomial.aeval_C]; rfl)
    (by rw [map_one, mul_one, eval_C, MvPolynomial.aeval_C])

theorem liftAlgHom_spec (hd : LiftingData k w t θ φ Y)
    (x : center w (Algebra.adjoin (valuationRing k w) (insert θ (Set.range t))))
    {H1 H2 : (MvPolynomial σ (valuationRing k w))[X]} (h2 : w (eval t θ H2) = 1)
    (hx : (x : Ω) * eval t θ H2 = eval t θ H1) :
    liftAlgHom hd x * eval φ Y H2 = eval φ Y H1 := lift_spec hd x h2 hx

end

end BinomialSeriesExpansion
end Desingularization.SemistableReduction.RegularModels.ChartExpansion

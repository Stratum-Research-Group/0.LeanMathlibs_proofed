import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.TaylorFirstOrder
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.UntiltNorms
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.JetIdeals
open AlgebraicGeometry CategoryTheory

universe u

section

section
variable {n : ℕ} {R : Type u} [CommRing R]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.orderTwoIdeal (n : ℕ) (R : Type u) [CommRing R] : Ideal (MvPowerSeries (Fin n) R) where
  carrier := {F | MvPowerSeries.constantCoeff F = 0 ∧ ∀ i, MvPowerSeries.coeff (Finsupp.single i 1) F = 0}
  add_mem' := by
    rintro a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩
    exact ⟨by simp [ha0, hb0], fun i => by simp [ha1 i, hb1 i]⟩
  zero_mem' := ⟨by simp, fun i => by simp⟩
  smul_mem' := by
    rintro c F ⟨h0, h1⟩
    exact ⟨by simp [smul_eq_mul, h0], fun i => by simp [smul_eq_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.coeff_single_mul, h0, h1 i]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.mem_orderTwoIdeal {F : MvPowerSeries (Fin n) R} : F ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.orderTwoIdeal n R ↔
    MvPowerSeries.constantCoeff F = 0 ∧ ∀ i, MvPowerSeries.coeff (Finsupp.single i 1) F = 0 := Iff.rfl

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.jetIdeal (E : MvPowerSeries (Fin n) R) : Ideal (MvPowerSeries (Fin n) R) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.orderTwoIdeal n R ⊔ Ideal.span {E}

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.JetQuotient (E : MvPowerSeries (Fin n) R) := MvPowerSeries (Fin n) R ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.jetIdeal E

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.constantCoeffQuotient (E : MvPowerSeries (Fin n) R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.JetQuotient E →+* R ⧸ Ideal.span {MvPowerSeries.constantCoeff E} :=
  Ideal.Quotient.lift (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.jetIdeal E) ((Ideal.Quotient.mk _).comp MvPowerSeries.constantCoeff) (by
    intro F hF
    obtain ⟨d, hd, y, hy, rfl⟩ := Submodule.mem_sup.1 hF
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    simp only [RingHom.comp_apply, map_add, map_mul, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.mem_orderTwoIdeal.1 hd).1]
    rw [← map_mul, ← map_add, Ideal.Quotient.eq_zero_iff_mem, zero_add]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.constantCoeffQuotient_mk (E F : MvPowerSeries (Fin n) R) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.constantCoeffQuotient E (Ideal.Quotient.mk _ F) = Ideal.Quotient.mk _ (MvPowerSeries.constantCoeff F) := rfl

end

section
variable {n : ℕ} {R : Type u} [CommRing R]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.firstOrderEval {B : Type*} [CommRing B] (φ : R →+* B) (κ : Fin n → B) (hκ : ∀ i k, κ i * κ k = 0) :
    MvPowerSeries (Fin n) R →+* B where
  toFun F := φ (MvPowerSeries.constantCoeff F) + ∑ i, φ (MvPowerSeries.coeff (Finsupp.single i 1) F) * κ i
  map_one' := by
    have : ∀ i : Fin n, MvPowerSeries.coeff (Finsupp.single i 1) (1 : MvPowerSeries (Fin n) R) = 0 := by
      intro i; rw [MvPowerSeries.coeff_one, if_neg]; simp
    simp [this]
  map_mul' F G := by
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.coeff_single_mul, map_mul, map_add]
    have hκκ : (∑ i, φ (MvPowerSeries.coeff (Finsupp.single i 1) F) * κ i) *
        (∑ i, φ (MvPowerSeries.coeff (Finsupp.single i 1) G) * κ i) = 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      calc _ = φ (MvPowerSeries.coeff (Finsupp.single i 1) F) * φ (MvPowerSeries.coeff (Finsupp.single k 1) G) *
          (κ i * κ k) := by ring
        _ = 0 := by rw [hκ, mul_zero]
    have e1 : (φ (MvPowerSeries.constantCoeff F) + ∑ i, φ (MvPowerSeries.coeff (Finsupp.single i 1) F) * κ i) *
        (φ (MvPowerSeries.constantCoeff G) + ∑ i, φ (MvPowerSeries.coeff (Finsupp.single i 1) G) * κ i) =
        φ (MvPowerSeries.constantCoeff F) * φ (MvPowerSeries.constantCoeff G) +
        (∑ i, (φ (MvPowerSeries.constantCoeff F) * φ (MvPowerSeries.coeff (Finsupp.single i 1) G) +
          φ (MvPowerSeries.coeff (Finsupp.single i 1) F) * φ (MvPowerSeries.constantCoeff G)) * κ i) +
        (∑ i, φ (MvPowerSeries.coeff (Finsupp.single i 1) F) * κ i) *
        (∑ i, φ (MvPowerSeries.coeff (Finsupp.single i 1) G) * κ i) := by
      have hs : (∑ i, (φ (MvPowerSeries.constantCoeff F) * φ (MvPowerSeries.coeff (Finsupp.single i 1) G) +
          φ (MvPowerSeries.coeff (Finsupp.single i 1) F) * φ (MvPowerSeries.constantCoeff G)) * κ i) =
          φ (MvPowerSeries.constantCoeff F) * (∑ i, φ (MvPowerSeries.coeff (Finsupp.single i 1) G) * κ i) +
          φ (MvPowerSeries.constantCoeff G) * (∑ i, φ (MvPowerSeries.coeff (Finsupp.single i 1) F) * κ i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [hs]; ring
    rw [e1, hκκ, add_zero]
  map_zero' := by simp
  map_add' F G := by
    simp only [map_add, add_mul, Finset.sum_add_distrib]; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.firstOrderEval_apply {B : Type*} [CommRing B] (φ : R →+* B) (κ : Fin n → B) (hκ : ∀ i k, κ i * κ k = 0)
    (F : MvPowerSeries (Fin n) R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.firstOrderEval φ κ hκ F =
      φ (MvPowerSeries.constantCoeff F) + ∑ i, φ (MvPowerSeries.coeff (Finsupp.single i 1) F) * κ i := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.firstOrderEval_orderTwoIdeal {B : Type*} [CommRing B] (φ : R →+* B) (κ : Fin n → B) (hκ : ∀ i k, κ i * κ k = 0)
    (F : MvPowerSeries (Fin n) R) (hF : F ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.orderTwoIdeal n R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.firstOrderEval φ κ hκ F = 0 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.firstOrderEval_apply, hF.1]; simp [hF.2]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.firstOrderEvalQuotient {B : Type*} [CommRing B] (E : MvPowerSeries (Fin n) R) (φ : R →+* B) (κ : Fin n → B)
    (hκ : ∀ i k, κ i * κ k = 0) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.firstOrderEval φ κ hκ E = 0) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.JetQuotient E →+* B :=
  Ideal.Quotient.lift (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.jetIdeal E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.firstOrderEval φ κ hκ) (by
    intro F hF
    obtain ⟨d, hd, y, hy, rfl⟩ := Submodule.mem_sup.1 hF
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    rw [map_add, map_mul, hE, mul_zero, add_zero]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.firstOrderEval_orderTwoIdeal φ κ hκ d hd)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.firstOrderEvalQuotient_mk {B : Type*} [CommRing B] (E : MvPowerSeries (Fin n) R) (φ : R →+* B) (κ : Fin n → B)
    (hκ : ∀ i k, κ i * κ k = 0) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.firstOrderEval φ κ hκ E = 0) (F : MvPowerSeries (Fin n) R) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.firstOrderEvalQuotient E φ κ hκ hE (Ideal.Quotient.mk _ F) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.firstOrderEval φ κ hκ F := rfl

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstOrderJetEvaluation.JetIdeals

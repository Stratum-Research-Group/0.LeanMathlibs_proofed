import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.EtaleCoordinateMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.Perturbations
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ShiftQuotients
open MvPolynomial

universe u

section

variable {p : ℕ} [Fact p.Prime] {n : ℕ} (xs : Finset (Fin n)) (γ : Fin n → ℕ)

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ShiftQuotient (xs : Finset (Fin n)) (γ : Fin n → ℕ) : Type u :=
  MvPolynomial (Fin n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.DoublePolynomialRingULift.{u} p n) ⧸ Ideal.span (Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbationEquation (p := p) xs γ))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientMk : MvPolynomial (Fin n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.DoublePolynomialRingULift.{u} p n) →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ShiftQuotient.{u} (p := p) xs γ := Ideal.Quotient.mk _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientMk_eq_of_sub_mem (a b : MvPolynomial (Fin n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.DoublePolynomialRingULift.{u} p n)) (h : a - b ∈ Ideal.span (Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbationEquation (p := p) xs γ))) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientMk xs γ a = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientMk xs γ b := Ideal.Quotient.eq.2 h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.intCast_comp_shiftMap : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHomULift.{u} (p := p) xs γ).comp (Int.castRingHom _) = Int.castRingHom _ := RingHom.ext_int _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.constant_reduction (q : MvPolynomial (Fin n) ℤ) :
    (C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (p := p) q) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.DoublePolynomialRing.{u} p n) = eval₂ (Int.castRingHom _) (fun j => C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (X j))) q :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.map_reduceModP_eq_eval₂ (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.DoublePolynomialRing.{u} p n) q

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.eval₂_map_intCast (q : MvPolynomial (Fin n) ℤ) :
    eval₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHomULift.{u} (p := p) xs γ) (fun i => C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (X i))) (MvPolynomial.map (Int.castRingHom _) q) = C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP q) := by
  rw [eval₂_map, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.intCast_comp_shiftMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.constant_reduction]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.eval_shiftPolynomial_eq_zero (i : Fin n) : eval₂Hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHomULift.{u} (p := p) xs γ) (fun i => C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (X i))) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbationEquation xs γ i) = 0 := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbationEquation, RingHom.map_sub, RingHom.map_add, RingHom.map_mul, coe_eval₂Hom, eval₂_X, eval₂_C]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.eval₂_map_intCast]
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHomULift, coe_eval₂Hom, eval₂_X, eval₂_C, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHom_reduceModP_X, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbedVariable]
  ring

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientToPoly : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ShiftQuotient.{u} (p := p) xs γ →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.DoublePolynomialRing.{u} p n :=
  Ideal.Quotient.lift _ (eval₂Hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHomULift xs γ) (fun i => C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (X i)))) (by
    have : Ideal.span (Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbationEquation (p := p) xs γ)) ≤
        RingHom.ker (eval₂Hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHomULift (p := p) xs γ) (fun i => C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (X i)))) :=
      Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (RingHom.mem_ker).2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.eval_shiftPolynomial_eq_zero xs γ i))
    exact fun a ha => (RingHom.mem_ker).1 (this ha))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientToPoly_mk (x : MvPolynomial (Fin n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.DoublePolynomialRingULift.{u} p n)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientToPoly (p := p) xs γ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientMk xs γ x) = eval₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHomULift xs γ) (fun i => C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (X i))) x := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.natCast_prime_shiftQuotient : ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ShiftQuotient.{u} (p := p) xs γ) = 0 := by
  rw [← map_natCast ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientMk.{u} (p := p) xs γ).comp ((C : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.DoublePolynomialRingULift.{u} p n →+* _).comp (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.DoublePolynomialRingULift.{u} p n))) p,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.natCast_p_eq_zero_modP, map_zero]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.baseToShiftQuotient : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ShiftQuotient.{u} (p := p) xs γ :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.liftModP (p := p) (T := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ShiftQuotient.{u} (p := p) xs γ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.natCast_prime_shiftQuotient xs γ) (fun j => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientMk xs γ (X j))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.polyToShiftQuotient : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.DoublePolynomialRing.{u} p n →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ShiftQuotient.{u} (p := p) xs γ :=
  eval₂Hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.baseToShiftQuotient xs γ) (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientMk xs γ (C (X (ULift.up i))))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.baseToShiftQuotient_reduction (q : MvPolynomial (Fin n) ℤ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.baseToShiftQuotient.{u} (p := p) xs γ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP q) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientMk xs γ (MvPolynomial.map (Int.castRingHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.DoublePolynomialRingULift.{u} p n)) q) := by
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ringHom_mvPolynomial_int_eq_eval₂ (T := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ShiftQuotient.{u} (p := p) xs γ) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientMk.{u} (p := p) xs γ).comp (MvPolynomial.map (Int.castRingHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.DoublePolynomialRingULift.{u} p n)))) q
  simp only [RingHom.comp_apply, map_X] at h
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.baseToShiftQuotient, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.liftModP_reduceModP]
  exact h.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientToPoly_comp_baseToShiftQuotient : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientToPoly.{u} (p := p) xs γ).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.baseToShiftQuotient xs γ) = C := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.modP_ringHom_ext
  intro i
  rw [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.baseToShiftQuotient_reduction, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientToPoly_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.eval₂_map_intCast]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientToPoly_comp_polyToShiftQuotient : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientToPoly.{u} (p := p) xs γ).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.polyToShiftQuotient xs γ) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro a
    have := RingHom.congr_fun (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientToPoly_comp_baseToShiftQuotient.{u} (p := p) xs γ) a
    simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.polyToShiftQuotient] using this
  · intro i
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.polyToShiftQuotient, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientToPoly_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHomULift]

set_option synthInstance.maxHeartbeats 150000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.polyToShiftQuotient_comp_shiftMap : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.polyToShiftQuotient.{u} (p := p) xs γ).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHomULift xs γ) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientMk xs γ).comp C := by
  apply MvPolynomial.ringHom_ext
  · have h : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.polyToShiftQuotient.{u} (p := p) xs γ).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHomULift xs γ)).comp C = ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientMk xs γ).comp C).comp C := by
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.modP_ringHom_ext (p := p) (T := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ShiftQuotient.{u} (p := p) xs γ) _ _ (fun j => ?_)
      simp only [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHomULift, coe_eval₂Hom, eval₂_C, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHom_reduceModP_X, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbedVariable, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.polyToShiftQuotient, RingHom.map_add, RingHom.map_mul, eval₂_X]
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.baseToShiftQuotient_reduction, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.baseToShiftQuotient_reduction, ← RingHom.map_mul, ← RingHom.map_add]
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientMk_eq_of_sub_mem xs γ _ _ (Ideal.subset_span ⟨j, ?_⟩)
      simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbationEquation]
    intro r
    exact RingHom.congr_fun h r
  · intro i
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.polyToShiftQuotient, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHomULift]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.polyToShiftQuotient_comp_shiftQuotientToPoly : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.polyToShiftQuotient.{u} (p := p) xs γ).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientToPoly xs γ) = RingHom.id _ := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [show (Ideal.Quotient.mk _ (C r) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ShiftQuotient.{u} (p := p) xs γ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientMk xs γ (C r) from rfl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientToPoly_mk, eval₂_C]
    exact RingHom.congr_fun (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.polyToShiftQuotient_comp_shiftMap.{u} (p := p) xs γ) r
  · intro i
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [show (Ideal.Quotient.mk _ (X i) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ShiftQuotient.{u} (p := p) xs γ) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientMk xs γ (X i) from rfl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.shiftQuotientToPoly_mk, eval₂_X, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.polyToShiftQuotient,
      coe_eval₂Hom, eval₂_C, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.baseToShiftQuotient_reduction, map_X]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ShiftQuotients

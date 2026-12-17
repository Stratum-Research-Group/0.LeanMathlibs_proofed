import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.BallRingMaps
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ShiftedChart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ShiftedPolynomialBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ShiftedPolynomialBaseChangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ShiftedChartSupplement
open scoped TensorProduct
section
universe w

noncomputable section

variable {n : ℕ} {S : Type w} [CommRing S]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.toIteratedPolynomial (n : ℕ) : MvPolynomial (Fin (n + n)) ℤ →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.IteratedPolynomial n :=
  MvPolynomial.eval₂Hom (Int.castRingHom _)
    (Fin.append (fun i => MvPolynomial.C (MvPolynomial.X i)) (fun i => MvPolynomial.X i))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ofIteratedPolynomial (n : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.IteratedPolynomial n →+* MvPolynomial (Fin (n + n)) ℤ :=
  MvPolynomial.eval₂Hom (MvPolynomial.eval₂Hom (Int.castRingHom _)
    (fun i => MvPolynomial.X (Fin.castAdd n i))) (fun i => MvPolynomial.X (Fin.natAdd n i))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ofIteratedPolynomial_comp_toIteratedPolynomial (n : ℕ) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ofIteratedPolynomial n).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.toIteratedPolynomial n) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro z; simp
  · intro k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.toIteratedPolynomial, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ofIteratedPolynomial, RingHom.coe_comp, Function.comp_apply, MvPolynomial.eval₂Hom_X',
        Fin.append_left, MvPolynomial.eval₂Hom_C, RingHom.id_apply]
    · simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.toIteratedPolynomial, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ofIteratedPolynomial, RingHom.coe_comp, Function.comp_apply, MvPolynomial.eval₂Hom_X',
        Fin.append_right, RingHom.id_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.toIteratedPolynomial_comp_ofIteratedPolynomial (n : ℕ) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.toIteratedPolynomial n).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ofIteratedPolynomial n) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro r
    have : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.toIteratedPolynomial n).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ofIteratedPolynomial n)).comp (MvPolynomial.C) = (RingHom.id _).comp MvPolynomial.C := by
      apply MvPolynomial.ringHom_ext
      · intro z; simp
      · intro i; simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.toIteratedPolynomial, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ofIteratedPolynomial]
    exact congrArg (fun f => f r) this
  · intro i
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.toIteratedPolynomial, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ofIteratedPolynomial, RingHom.coe_comp, Function.comp_apply, MvPolynomial.eval₂Hom_X',
      Fin.append_right, RingHom.id_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.toIteratedPolynomial_bijective (n : ℕ) : Function.Bijective (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.toIteratedPolynomial n) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ofIteratedPolynomial n, fun x => ?_, fun y => ?_⟩
  · exact congrArg (fun f => f x) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ofIteratedPolynomial_comp_toIteratedPolynomial n)
  · exact congrArg (fun f => f y) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.toIteratedPolynomial_comp_ofIteratedPolynomial n)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.toIteratedPolynomial_formallyEtale (n : ℕ) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.toIteratedPolynomial n).FormallyEtale := by
  let _ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.toIteratedPolynomial n).toAlgebra
  let e : MvPolynomial (Fin (n + n)) ℤ ≃ₐ[MvPolynomial (Fin (n + n)) ℤ] _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.IteratedPolynomial n :=
    { RingEquiv.ofBijective (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.toIteratedPolynomial n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.toIteratedPolynomial_bijective n) with commutes' := fun _ => rfl }
  exact Algebra.FormallyEtale.of_equiv e

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.toIteratedPolynomial_essFiniteType (n : ℕ) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.toIteratedPolynomial n).EssFiniteType :=
  (RingHom.FiniteType.of_surjective _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.toIteratedPolynomial_bijective n).2).essFiniteType

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChartMap (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (γ : Fin n → ℕ) : MvPolynomial (Fin (n + n)) ℤ →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballRing C γ :=
  (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ShiftedBaseChange C γ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballRing C γ)).comp ((algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ShiftedPolynomialBaseChange C γ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ShiftedBaseChange C γ)).comp
    ((algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.IteratedPolynomial n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ShiftedPolynomialBaseChange C γ)).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.toIteratedPolynomial n)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChartMap_formallyEtale (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (γ : Fin n → ℕ) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChartMap C γ).FormallyEtale := by
  refine RingHom.FormallyEtale.comp (RingHom.FormallyEtale.comp
    (RingHom.FormallyEtale.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.toIteratedPolynomial_formallyEtale n) ?_) ?_) ?_ <;>
  exact RingHom.formallyEtale_algebraMap.mpr inferInstance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChartMap_essFiniteType (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (γ : Fin n → ℕ) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChartMap C γ).EssFiniteType := by
  refine RingHom.EssFiniteType.comp (RingHom.EssFiniteType.comp
    (RingHom.EssFiniteType.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.toIteratedPolynomial_essFiniteType n) ?_) ?_) ?_ <;>
  exact RingHom.essFiniteType_algebraMap.mpr inferInstance

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (γ : Fin n → ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart (n + n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballRing C γ) where
  xs := C.xs.map ⟨Fin.castAdd n, Fin.castAdd_injective n n⟩
  τ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChartMap C γ
  etale := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChartMap_formallyEtale C γ
  eft := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChartMap_essFiniteType C γ
  α := Fin.append C.α 0
  α_pos := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk
    show 1 ≤ Fin.append C.α 0 (Fin.castAdd n i)
    rw [Fin.append_left]; exact C.α_pos i hi
  α_zero := by
    intro k hk
    induction k using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      apply C.α_zero
      intro hi; exact hk (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
    | right i => rw [Fin.append_right]; rfl
  g := (∏ i, (1 + _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.chartRingToBallRing C γ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ) * _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballCoord C γ i) ^ C.α i) * _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shift C γ C.g

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart_coord_castAdd (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (γ : Fin n → ℕ) (i : Fin n) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart C γ).coord (Fin.castAdd n i) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.chartRingToBallRing C γ (C.coord i) := by
  show _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChartMap C γ (MvPolynomial.X (Fin.castAdd n i)) = _
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChartMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.toIteratedPolynomial, RingHom.coe_comp, Function.comp_apply, MvPolynomial.eval₂Hom_X',
    Fin.append_left]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.algebraMap_iteratedPolynomial_eq_toShifted, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.tmul_one_eq_eval, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart_coord_natAdd (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (γ : Fin n → ℕ) (i : Fin n) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart C γ).coord (Fin.natAdd n i) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballCoord C γ i := by
  show _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChartMap C γ (MvPolynomial.X (Fin.natAdd n i)) = _
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChartMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.toIteratedPolynomial, RingHom.coe_comp, Function.comp_apply, MvPolynomial.eval₂Hom_X',
    Fin.append_right]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart_exponent_castAdd (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (γ : Fin n → ℕ) (i : Fin n) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart C γ).α (Fin.castAdd n i) = C.α i := Fin.append_left _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart_exponent_natAdd (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (γ : Fin n → ℕ) (i : Fin n) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart C γ).α (Fin.natAdd n i) = 0 := Fin.append_right _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.prod_shiftedChart_coord_pow_exponent {M : Type*} [CommMonoid M] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (γ : Fin n → ℕ) (f : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballRing C γ →* M) :
    ∏ k, f ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart C γ).coord k) ^ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart C γ).α k = ∏ i, f (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.chartRingToBallRing C γ (C.coord i)) ^ C.α i := by
  rw [Fin.prod_univ_add]
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart_coord_castAdd, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart_coord_natAdd, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart_exponent_castAdd, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart_exponent_natAdd, pow_zero, Finset.prod_const_one, mul_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shift_coord_pow_exponent (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (γ : Fin n → ℕ) (i : Fin n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shift C γ (C.coord i) ^ C.α i =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.chartRingToBallRing C γ (C.coord i) ^ C.α i * (1 + _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.chartRingToBallRing C γ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ) * _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballCoord C γ i) ^ C.α i := by
  by_cases hi : i ∈ C.xs
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shift_coord, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, if_pos hi, ← mul_pow, map_mul]
    congr 1; ring
  · rw [C.α_zero i hi]; simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart_equation (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (γ : Fin n → ℕ) (p : ℕ) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart C γ).equation p = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shift C γ (C.equation p) := by
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.prod_shiftedChart_coord_pow_exponent C γ (MonoidHom.id _)
  simp only [MonoidHom.id_apply] at h
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation, map_sub, map_natCast, map_mul, map_prod, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shift_coord_pow_exponent,
    Finset.prod_mul_distrib, h]
  show (p : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballRing C γ) - (∏ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.chartRingToBallRing C γ (C.coord i) ^ C.α i) *
      ((∏ i, (1 + _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.chartRingToBallRing C γ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ) * _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballCoord C γ i) ^ C.α i) * _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shift C γ C.g) = _
  ring

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ShiftedChartSupplement

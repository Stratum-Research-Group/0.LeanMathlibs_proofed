import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.BallRingMaps
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdicLiftUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ShiftedChart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ShiftedChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ShiftedPolynomialBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ShiftedPolynomialBaseChangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.BallRingExtension
open scoped TensorProduct
section
universe u w

noncomputable section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.baseChangeEval (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (τ : S →+* O) (β : Fin n → O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.PolynomialBaseChange C →+* O :=
  let _ : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.IntPolynomial n) O := (τ.comp C.τ).toAlgebra
  (Algebra.TensorProduct.lift (MvPolynomial.aeval β : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.IteratedPolynomial n →ₐ[_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.IntPolynomial n] O)
    ({ (τ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ChartRing C →+* O) with commutes' := fun _ => rfl } : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ChartRing C →ₐ[_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.IntPolynomial n] O)
    (fun _ _ => Commute.all _ _)).toRingHom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.baseChangeEval_includeRight (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (τ : S →+* O) (β : Fin n → O) (s : S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.baseChangeEval C τ β (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.includeRight C s) = τ s := by
  let _ : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.IntPolynomial n) O := (τ.comp C.τ).toAlgebra
  show (Algebra.TensorProduct.lift _ _ _) ((1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.IteratedPolynomial n) ⊗ₜ[_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.IntPolynomial n] (show _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ChartRing C from s)) = _
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.baseChangeEval_tensorX (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (τ : S →+* O) (β : Fin n → O) (i : Fin n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.baseChangeEval C τ β (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.tensorX C i) = β i := by
  let _ : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.IntPolynomial n) O := (τ.comp C.τ).toAlgebra
  show (Algebra.TensorProduct.lift _ _ _) ((MvPolynomial.X i : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.IteratedPolynomial n) ⊗ₜ[_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.IntPolynomial n] (1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ChartRing C)) = _
  rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one, MvPolynomial.aeval_X]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.fromShifted (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (γ : Fin n → ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ShiftedPolynomialBaseChange C γ →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.PolynomialBaseChange C := RingHom.id _

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedEval (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (γ : Fin n → ℕ) (τ : S →+* O) (β : Fin n → O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ShiftedPolynomialBaseChange C γ →+* O :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.baseChangeEval C τ β).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.fromShifted C γ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedEval_includeRight (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (γ : Fin n → ℕ) (τ : S →+* O) (β : Fin n → O) (s : S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedEval C γ τ β (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.toShifted C γ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.includeRight C s)) = τ s := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.baseChangeEval_includeRight C τ β s

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedEval_tensorX (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (γ : Fin n → ℕ) (τ : S →+* O) (β : Fin n → O) (i : Fin n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedEval C γ τ β (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.toShifted C γ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.tensorX C i)) = β i := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.baseChangeEval_tensorX C τ β i

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.quotientEval (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (γ : Fin n → ℕ) (τ : S →+* O) (β : Fin n → O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ShiftedPolynomialBaseChange C γ ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.monomialIdeal C γ →+* O ⧸ Ideal.span {τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ)} :=
  Ideal.quotientMap _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedEval C γ τ β) (by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.monomialIdeal
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedEval_includeRight]
    exact Ideal.mem_span_singleton_self _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.quotientEval_mk (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (γ : Fin n → ℕ) (τ : S →+* O) (β : Fin n → O) (x : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ShiftedPolynomialBaseChange C γ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.quotientEval C γ τ β (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedEval C γ τ β x) :=
  Ideal.quotientMap_mk

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballAugmentation (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (γ : Fin n → ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballRing C γ →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ShiftedPolynomialBaseChange C γ ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.monomialIdeal C γ :=
  IsLocalization.Away.lift (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.idempotent C γ) (g := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.augmentation C γ).toRingHom)
    (by rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.augmentation_idempotent]; exact isUnit_one)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballAugmentation_algebraMap (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (γ : Fin n → ℕ) (b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ShiftedBaseChange C γ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballAugmentation C γ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ShiftedBaseChange C γ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballRing C γ) b) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.augmentation C γ b :=
  IsLocalization.Away.lift_eq _ _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballAugmentation_chartRingToBallRing (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (γ : Fin n → ℕ) (s : S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballAugmentation C γ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.chartRingToBallRing C γ s) = Ideal.Quotient.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.toShifted C γ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.includeRight C s)) := by
  show _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballAugmentation C γ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ShiftedBaseChange C γ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballRing C γ) _) = _
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballAugmentation_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.augmentation_algebraMap]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballAugmentation_shift (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (γ : Fin n → ℕ) (s : S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballAugmentation C γ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shift C γ s) = Ideal.Quotient.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.toShifted C γ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.includeRight C s)) := by
  show _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballAugmentation C γ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ShiftedBaseChange C γ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballRing C γ) _) = _
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballAugmentation_algebraMap]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.augmentation_includeRight C γ s

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballAugmentation_ballCoord (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (γ : Fin n → ℕ) (i : Fin n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballAugmentation C γ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballCoord C γ i) = Ideal.Quotient.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.toShifted C γ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.tensorX C i)) := by
  show _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballAugmentation C γ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ShiftedBaseChange C γ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballRing C γ) _) = _
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballAugmentation_algebraMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.augmentation_algebraMap]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChartEval (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (τ : S →+* O) (β : Fin n → O) : MvPolynomial (Fin (n + n)) ℤ →+* O :=
  MvPolynomial.eval₂Hom (Int.castRingHom O) (Fin.append (fun i => τ (C.coord i)) β)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.reduction_comp_eq (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (γ : Fin n → ℕ) (τ : S →+* O) (β : Fin n → O) :
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.quotientEval C γ τ β).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballAugmentation C γ)).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart C γ).τ =
      (Ideal.Quotient.mk (Ideal.span {τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ)})).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChartEval C τ β) := by
  apply MvPolynomial.ringHom_ext
  · intro z; simp
  · intro k
    induction k using Fin.addCases with
    | left i =>
      have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart_coord_castAdd C γ i
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.coord] at h
      simp only [RingHom.coe_comp, Function.comp_apply, h, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballAugmentation_chartRingToBallRing, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChartEval,
        MvPolynomial.eval₂Hom_X', Fin.append_left, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.quotientEval_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedEval_includeRight]
      rfl
    | right i =>
      have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart_coord_natAdd C γ i
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.coord] at h
      simp only [RingHom.coe_comp, Function.comp_apply, h, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballAugmentation_ballCoord, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChartEval,
        MvPolynomial.eval₂Hom_X', Fin.append_right, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.quotientEval_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedEval_tensorX]

variable {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {γ : Fin n → ℕ} {τ : S →+* O} {β : Fin n → O} in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballRingHom_shiftedChart_coord (τ1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballRing C γ →+* O) (hphi : τ1.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart C γ).τ = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChartEval C τ β) (k : Fin (n + n)) :
    τ1 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart C γ).coord k) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChartEval C τ β (MvPolynomial.X k) :=
  congrArg (fun f => f (MvPolynomial.X k)) hphi

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.exists_ballRing_hom_extending (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (γ : Fin n → ℕ) (τ : S →+* O) (β : Fin n → O)
    (h0 : τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ) ≠ 0) (h1 : V.v (τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ)) < 1) :
    ∃ τ1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballRing C γ →+* O, (∀ s, τ1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.chartRingToBallRing C γ s) = τ s) ∧ (∀ i, τ1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballCoord C γ i) = β i) ∧
      (∀ s, τ1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shift C γ s) - τ s ∈ Ideal.span {τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ)}) := by
  obtain ⟨τ1, ⟨hphi, hmk⟩, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.existsUnique_lift_of_isAdicComplete (n + n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballRing C γ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart C γ) O (Ideal.span {τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ)})
    (V.complete _ h0 h1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChartEval C τ β) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.quotientEval C γ τ β).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballAugmentation C γ)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.reduction_comp_eq C γ τ β)
  have hmk' : ∀ x, Ideal.Quotient.mk _ (τ1 x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.quotientEval C γ τ β (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballAugmentation C γ x) :=
    fun x => congrArg (fun f => f x) hmk
  have hkap : τ1.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.chartRingToBallRing C γ) = τ := by
    obtain ⟨_, _, huniq⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.existsUnique_lift_of_isAdicComplete n S C O (Ideal.span {τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.coordMonomial C γ)}) (V.complete _ h0 h1)
      (τ.comp C.τ) ((Ideal.Quotient.mk _).comp τ) rfl
    have e2 := huniq τ ⟨rfl, rfl⟩
    refine (huniq (τ1.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.chartRingToBallRing C γ)) ⟨?_, ?_⟩).trans e2.symm
    · apply MvPolynomial.ringHom_ext
      · intro z; simp
      · intro i
        have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballRingHom_shiftedChart_coord τ1 hphi (Fin.castAdd n i)
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart_coord_castAdd] at h
        simp only [RingHom.coe_comp, Function.comp_apply]
        rw [show C.τ (MvPolynomial.X i) = C.coord i from rfl, h]
        simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChartEval, Fin.append_left]
    · ext s
      simp only [RingHom.coe_comp, Function.comp_apply]
      rw [hmk', _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballAugmentation_chartRingToBallRing, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.quotientEval_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedEval_includeRight]
  refine ⟨τ1, fun s => congrArg (fun f => f s) hkap, fun i => ?_, fun s => ?_⟩
  · have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballRingHom_shiftedChart_coord τ1 hphi (Fin.natAdd n i)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChart_coord_natAdd] at h
    rw [h]; simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedChartEval, MvPolynomial.eval₂Hom_X', Fin.append_right]
  · rw [← Ideal.Quotient.eq, hmk', _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.ballAugmentation_shift, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.quotientEval_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.shiftedEval_includeRight]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupBallNormPowerEqTiltNorm.BallRingExtension

import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CoefficientMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalBaseChangeMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.CanonicalZeroPartBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.MonomialPowers
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.SubalgebraComponents
import Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.TraceGeneratorBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.InclusionFlat
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.BaseChangeFlat
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Field K'] [Algebra k K] [Algebra k K'] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.exists_flat_zeroPart_baseChange {X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {D : Fin r} (φ : K →+* K') (B : Set K') (hX : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra X)
    (hfl : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D X).toRingHom.Flat) (ψ : X →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X) (hψ : ∀ x : X, (ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ x)
    (hψf : ψ.Flat) :
    ∃ ψ' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X),
      (∀ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X, (ψ' x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ x) ∧ ψ'.Flat := by
  have hX' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X) := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.SquareListBaseChange.isGradedSubalgebra_baseChange φ B X hX
  have hEq := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.baseChange_zeroPart (φ := φ) (B := B) hX D
  have hmem : ∀ a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X,
      ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X).val.toRingHom.comp (ψ.comp (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D X).toRingHom)) a ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X) := by
    intro a
    show ((ψ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D X a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X)
    rw [hψ]
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_baseChange a.2
  let ψ' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X) :=
    ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X).val.toRingHom.comp (ψ.comp (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D X).toRingHom)).codRestrict _ hmem
  refine ⟨ψ', fun x => hψ _, ?_⟩
  have hcomp : (ψ.comp (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D X).toRingHom).Flat := RingHom.Flat.comp hfl hψf
  let _ : Algebra (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X) := (ψ.comp (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D X).toRingHom).toAlgebra
  let _ : Algebra (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X)) := ψ'.toAlgebra
  have hfM : Module.Flat (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X) := hcomp
  show Module.Flat (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X))
  have hle : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X) ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.baseChange_mono inf_le_left
  have hW : ∀ y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X), (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightZeroSubalgebra k K' r D := fun y => by
    have h1 : (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X) := by
      rw [← hEq]
      exact y.2
    exact ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D _ _).1 h1).2
  let i : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X) →ₗ[_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X :=
    { toFun := fun y => ⟨y, hle y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  let ρ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X →ₗ[_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X) :=
    { toFun := fun z => ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D 0 z, by
        rw [hEq]
        exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D _ _).2 ⟨_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_mem hX' D 0 z.2, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_zero_mem_weightZero D 0 _ rfl⟩⟩
      map_add' := fun z w => Subtype.ext (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_add D 0 _ _)
      map_smul' := fun a z => Subtype.ext (by
        show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D 0 (((ψ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D X a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) * (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)) =
          ((ψ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.zeroPartInclusion D X a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D 0 (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r)
        rw [hψ]
        exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_zero_mul_weightZero D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.NodeBaseChange.coefficientMap_mem_weightZeroSubalgebra φ D ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.mem_zeroPart_iff D _ _).1 a.2).2) _) }
  refine Module.Flat.of_retract i ρ (LinearMap.ext fun y => Subtype.ext ?_)
  show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection D 0 (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = y
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.directionProjection_zero_of_weightZero D (hW y)

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartFlatness.BaseChangeFlat

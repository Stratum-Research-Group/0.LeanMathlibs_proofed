import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleChartsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTilt
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTiltSupplement
section
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

variable (A : Subalgebra k K) (q : Ideal A)

variable {B : Type u} [CommRing B]

end
end

section
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsTiltPointOfChartTilt (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ K kb Kb : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb]
    [Field Kb] [Algebra kb Kb] [Algebra Λ (WittVector p O)] [Algebra kb O] : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt V Λ K kb Kb := by
  intro D τ hkb htilt
  have hdom := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.isDomain V
  let τb : (D.S ⧸ Ideal.span {(p : D.S)}) →+* O := Ideal.Quotient.lift _ τ (fun a ha => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [map_mul, map_natCast, CharP.cast_eq_zero, mul_zero])
  let η₀ : D.Rb →+* O := τb.comp D.ιb
  let g : D.Rb →+* FractionRing O := (algebraMap O (FractionRing O)).comp η₀
  let q : Ideal D.Rb := RingHom.ker η₀
  have hq : q.IsPrime := RingHom.ker_isPrime η₀
  have hker : ∀ a, g a = 0 ↔ a ∈ q := fun a => by
    rw [RingHom.mem_ker]
    exact map_eq_zero_iff _ (IsFractionRing.injective O (FractionRing O))
  have hg : ∀ y : q.primeCompl, IsUnit (g y) := fun y => by
    have hy : η₀ y ≠ 0 := fun h => y.2 (RingHom.mem_ker.2 h)
    exact IsLocalization.map_units (FractionRing O) (⟨η₀ y, mem_nonZeroDivisors_of_ne_zero hy⟩ : nonZeroDivisors O)
  refine ⟨⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.Rb q, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.liftLocalization D.Rb q g hg, fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.liftLocalization_eq_zero_iff D.Rb q g hg hker x⟩,
    fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.le_localizationAt _ _ x.2, hkb, htilt, ?_⟩
  intro x s hs
  change _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.liftLocalization D.Rb q g hg (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.toLocalization D.Rb q x) = _
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.liftLocalization_toLocalization]
  change algebraMap O (FractionRing O) (τb (D.ιb x)) = _
  rw [← hs, Ideal.Quotient.lift_mk]

end

end Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTiltSupplement

import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.ResidueSubalgebra
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.LocalizationMembership
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalizationLocalization.NormalizationLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IntegralSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.KernelIdeal
section
section
open IsLocalRing
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] [IsDomain O]
  (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb]
  [Algebra kb Kb] [Algebra Λ (WittVector p O)] [Algebra kb O] (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) {S' : Type u}
  [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S')
  (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C') {B LL : Type u} [CommRing B] [IsDomain B] [Field LL] [Algebra B LL] [IsFractionRing B LL]
  (ψ : S' →+* B) (ιK : Kb →+* LL) (h0 : ∀ r : kb, ∃ b : B, ιK (algebraMap kb Kb r) = algebraMap B LL b)
  (hιK : ∀ (x : D.Rb) (s : D.S), D.ιb x = Ideal.Quotient.mk _ s → ιK x = algebraMap B LL (ψ (L.Φ s)))
  (θ : B →+* O) (τ : S' →+* O) (hθ : ∀ y, θ (ψ y) = τ y)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.kernelIdeal : Ideal D.Rb :=
  RingHom.ker (θ.comp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0).comp (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueChart_le D C' L ψ ιK h0 hιK)).toRingHom))

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.kernelIdeal_isPrime : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.kernelIdeal D C' L ψ ιK h0 hιK θ).IsPrime := RingHom.ker_isPrime _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.mem_kernelIdeal (b : D.Rb) :
    b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.kernelIdeal D C' L ψ ιK h0 hιK θ ↔ θ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueChart_le D C' L ψ ιK h0 hιK) b)) = 0 :=
  RingHom.mem_ker

include hθ in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.tiltPoint_eval_residueChart (τQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (hQ : D.IsChartTiltOf V τQ (τ.comp L.Φ)) (x : D.Rb) :
    ∃ hx : (x : Kb) ∈ τQ.R, τQ.η ⟨x, hx⟩ =
      algebraMap O (FractionRing O) (θ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueChart_le D C' L ψ ιK h0 hιK) x))) := by
  obtain ⟨h, -, -, he⟩ := hQ
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ιb x)
  refine ⟨h x, ?_⟩
  rw [he x s hs, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.localMap_residueChart D C' L ψ ιK h0 hιK x s hs.symm, hθ]
  rfl

include hθ in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.tiltPoint_eval_of_mem_localization (τQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (hQ : D.IsChartTiltOf V τQ (τ.comp L.Φ)) {x : Kb}
    (hx : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.Rb (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.kernelIdeal D C' L ψ ιK h0 hιK θ)) (hxS : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0) :
    ∃ hxQ : x ∈ τQ.R, τQ.η ⟨x, hxQ⟩ = algebraMap O (FractionRing O) (θ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 ⟨x, hxS⟩)) := by
  obtain ⟨a, b, hb, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.mem_localizationAt_iff D.Rb _ x).1 hx
  have hb0 : (b : Kb) ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.coe_ne_zero_of_notMem hb
  obtain ⟨hbQ, hηb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.tiltPoint_eval_residueChart V D C' L ψ ιK h0 hιK θ τ hθ τQ hQ b
  obtain ⟨haQ, hηa⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.tiltPoint_eval_residueChart V D C' L ψ ιK h0 hιK θ τ hθ τQ hQ a
  have hθb : θ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueChart_le D C' L ψ ιK h0 hιK) b)) ≠ 0 := hb
  have hηb0 : τQ.η ⟨b, hbQ⟩ ≠ 0 := by
    rw [hηb]; exact (map_ne_zero_iff _ (IsFractionRing.injective O (FractionRing O))).2 hθb
  have hUb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn τQ.R (b : Kb) := by
    by_contra hnu; exact hηb0 ((τQ.ker ⟨_, hbQ⟩).2 hnu)
  have hxQ : (a : Kb) / b ∈ τQ.R := by
    rw [div_eq_mul_inv]; exact τQ.R.mul_mem haQ hUb.2.2
  refine ⟨hxQ, ?_⟩
  have hm : τQ.η ⟨(a : Kb) / b, hxQ⟩ * τQ.η ⟨b, hbQ⟩ = τQ.η ⟨a, haQ⟩ := by
    rw [← map_mul]; congr 1; apply Subtype.ext; simp [div_mul_cancel₀ _ hb0]
  have hphi : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueChart_le D C' L ψ ιK h0 hιK) a) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 ⟨_, hxS⟩ * _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueChart_le D C' L ψ ιK h0 hιK) b) := by
    rw [← map_mul]; congr 1; apply Subtype.ext; simp [div_mul_cancel₀ _ hb0]
  rw [hηa, hphi, map_mul, map_mul, ← hηb] at hm
  exact mul_right_cancel₀ hηb0 hm

include hθ in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.tiltPoint_valuation_of_mem_localization (τQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (hQ : D.IsChartTiltOf V τQ (τ.comp L.Φ)) {x : Kb}
    (hx : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.Rb (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.kernelIdeal D C' L ψ ιK h0 hιK θ)) (hxS : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0) :
    x ∈ τQ.R ∧ τQ.seminorm x = V.v (θ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 ⟨x, hxS⟩)) := by
  obtain ⟨hxQ, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.tiltPoint_eval_of_mem_localization V D C' L ψ ιK h0 hιK θ τ hθ τQ hQ hx hxS
  refine ⟨hxQ, ?_⟩
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint.seminorm
  rw [dif_pos hxQ, he, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.fractionFieldNorm_algebraMap]

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.KernelIdeal

import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.LocalizationMembership
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.JacobianChartSetting
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IntegralSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.ResidueSubalgebra
section
section
open IsLocalRing
universe u

section
variable {p : ℕ} [Fact p.Prime] {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb]
  [Algebra kb Kb] (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S')
  (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C') {B LL : Type u} [CommRing B] [IsDomain B] [Field LL] [Algebra B LL] [IsFractionRing B LL]
  (ψ : S' →+* B) (ιK : Kb →+* LL) (h0 : ∀ r : kb, ∃ b : B, ιK (algebraMap kb Kb r) = algebraMap B LL b)
  (hιK : ∀ (x : D.Rb) (s : D.S), D.ιb x = Ideal.Quotient.mk _ s → ιK x = algebraMap B LL (ψ (L.Φ s)))
  (Tb : Finset Kb) (fo : Kb) (hTB : ∀ f ∈ Tb, f / fo ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0)

include hιK in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueChart_le : D.Rb ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0 := by
  intro x hx
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ιb ⟨x, hx⟩)
  exact ⟨ψ (L.Φ s), hιK ⟨x, hx⟩ s hs.symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.localMap_residueChart (x : D.Rb) (s : D.S) (hs : D.ιb x = Ideal.Quotient.mk _ s) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueChart_le D C' L ψ ιK h0 hιK) x) = ψ (L.Φ s) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom_eq ιK h0 (hιK x s hs)

include hιK hTB in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.adjoin_le : Algebra.adjoin kb ((D.Rb : Set Kb) ∪ (fun f => f / fo) '' (Tb : Set Kb)) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0 := by
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨f, hf, rfl⟩)
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueChart_le D C' L ψ ιK h0 hιK hx
  · exact hTB f hf

include hιK hTB in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.normalizedBlowupChart_le [IsIntegrallyClosed B] : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart D.Rb (Tb : Set Kb) fo ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0 :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.normalization_le_integralSubalgebra ιK h0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.adjoin_le D C' L ψ ιK h0 hιK Tb fo hTB)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.centerIdeal [IsIntegrallyClosed B] [IsLocalRing B] : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart D.Rb (Tb : Set Kb) fo) :=
  (maximalIdeal B).comap ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0).comp (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.normalizedBlowupChart_le D C' L ψ ιK h0 hιK Tb fo hTB)).toRingHom)

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.centerIdeal_isPrime [IsIntegrallyClosed B] [IsLocalRing B] : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.centerIdeal D C' L ψ ιK h0 hιK Tb fo hTB).IsPrime :=
  Ideal.comap_isPrime _ _

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueSubalgebra [IsIntegrallyClosed B] [IsLocalRing B] : Subalgebra kb Kb :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowupChart D.Rb (Tb : Set Kb) fo) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.centerIdeal D C' L ψ ιK h0 hιK Tb fo hTB)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueSubalgebra_le [IsIntegrallyClosed B] [IsLocalRing B] : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueSubalgebra D C' L ψ ιK h0 hιK Tb fo hTB ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0 :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.localizationAt_le_integralSubalgebra ιK h0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.normalizedBlowupChart_le D C' L ψ ιK h0 hιK Tb fo hTB)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.isUnitIn_residueSubalgebra_iff [IsIntegrallyClosed B] [IsLocalRing B] {x : Kb} (hx : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueSubalgebra D C' L ψ ιK h0 hιK Tb fo hTB) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueSubalgebra D C' L ψ ιK h0 hιK Tb fo hTB) x ↔
      IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 ⟨x, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueSubalgebra_le D C' L ψ ιK h0 hιK Tb fo hTB hx⟩) := by
  have hle := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.residueSubalgebra_le D C' L ψ ιK h0 hιK Tb fo hTB
  constructor
  · rintro ⟨-, hx0, hinv⟩
    refine isUnit_iff_exists_inv.2 ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 ⟨x⁻¹, hle hinv⟩, ?_⟩
    rw [← map_mul, ← map_one (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0)]
    congr 1
    apply Subtype.ext
    simp [mul_inv_cancel₀ hx0]
  · intro hu
    obtain ⟨a, b, hb, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.mem_localizationAt_iff _ _ _).1 hx
    have hbS := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.normalizedBlowupChart_le D C' L ψ ιK h0 hιK Tb fo hTB
    have hbu : IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion hbS b)) := by
      by_contra h
      exact hb ((mem_maximalIdeal _).2 h)
    have hb0 : (b : Kb) ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.coe_ne_zero_of_notMem hb
    have hae : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion hbS a) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 ⟨(a : Kb) / b, hle hx⟩ * _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion hbS b) := by
      rw [← map_mul]
      congr 1
      apply Subtype.ext
      simp [div_mul_cancel₀ _ hb0]
    have ha : a ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.centerIdeal D C' L ψ ιK h0 hιK Tb fo hTB := by
      intro h
      have h' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion hbS a) ∈ maximalIdeal B := h
      rw [hae] at h'
      exact (mem_maximalIdeal _).1 h' (hu.mul hbu)
    have ha0 : (a : Kb) ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.coe_ne_zero_of_notMem ha
    refine ⟨hx, div_ne_zero ha0 hb0, ?_⟩
    rw [inv_div]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.mem_localizationAt_iff _ _ _).2 ⟨b, a, ha, rfl⟩

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.ResidueSubalgebra

import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.LocalizationMembership
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalizationLocalization.NormalizationLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.DescentConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.UnitQuotients
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.SeminormCenteredLocalization
section
section
open IsLocalRing
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.seminorm_centred_localizationAt {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] (R : Subalgebra Λ K) {B LL : Type u}
    [CommRing B] [Field LL] [Algebra B LL] (ιK : K →+* LL) (φ : R →+* B) (hφ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IsCompatibleLocalHom R ιK φ)
    {k : Type u} [CommRing k] [Algebra k LL] (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm k LL) (hw : w.R = ⊤) (𝔮 : Ideal B) [𝔮.IsPrime]
    (hval : ∀ b, w.v (algebraMap B LL b) ≤ 1 ∧ (w.v (algebraMap B LL b) < 1 ↔ b ∈ 𝔮)) :
    ∀ f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt R (𝔮.comap φ), w.v (ιK f) ≤ 1 ∧ (w.v (ιK f) < 1 ↔ ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt R (𝔮.comap φ)) f) := by
  have hall : ∀ x, x ∈ w.R := fun x => by rw [hw]; exact Algebra.mem_top
  haveI : (𝔮.comap φ).IsPrime := Ideal.comap_isPrime _ _
  intro f hf
  obtain ⟨a, b, hb, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.mem_localizationAt_iff R _ f).1 hf
  have hb0 : (b : K) ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.coe_ne_zero_of_notMem hb
  have hφb : φ b ∉ 𝔮 := hb
  have hw1 : w.v (algebraMap B LL (φ b)) = 1 :=
    le_antisymm (hval _).1 (not_lt.1 (fun h => hφb ((hval _).2.1 h)))
  have hv : w.v (ιK ((a : K) / b)) = w.v (algebraMap B LL (φ a)) := by
    have e : ιK ((a : K) / b) * algebraMap B LL (φ b) = algebraMap B LL (φ a) := by
      rw [hφ.1, hφ.1, ← map_mul, div_mul_cancel₀ _ hb0]
    have h2 := congrArg w.v e
    rw [w.mul _ (hall _) _ (hall _), hw1, mul_one] at h2
    exact h2
  rw [hv]
  refine ⟨(hval _).1, ?_⟩
  rw [(hval _).2]
  have hUb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt R (𝔮.comap φ)) (b : K) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.isUnitIn_localizationAt_iff R _ b).2 hb
  have haL : (a : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt R (𝔮.comap φ) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NormalizationLocalization.le_localizationAt R _ a.2
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isUnitIn_div_iff haL hUb, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.isUnitIn_localizationAt_iff R _ a]
  simp [Ideal.mem_comap]

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.SeminormCenteredLocalization

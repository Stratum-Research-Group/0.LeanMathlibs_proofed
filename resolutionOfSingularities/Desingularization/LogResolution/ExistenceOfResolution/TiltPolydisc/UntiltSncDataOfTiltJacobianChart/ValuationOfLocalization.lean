import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.LocalizationMembership
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.ChartKernel
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.IntegralSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.ValuationOfLocalization
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.untiltPoint_v_mul (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {k K : Type u} [CommRing k] [Field K] [Algebra k K] [Algebra k (WittVector p O)]
    (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K) {f g : K} (hf : f ∈ P.R) (hg : g ∈ P.R) : P.seminorm (f * g) = P.seminorm f * P.seminorm g := by
  have hP := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V P.ξ P.dist
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
  rw [dif_pos (P.R.mul_mem hf hg), dif_pos hf, dif_pos hg]
  have : P.η ⟨f * g, P.R.mul_mem hf hg⟩ = P.η ⟨f, hf⟩ * P.η ⟨g, hg⟩ := by
    rw [← map_mul]; rfl
  rw [this, hP.2.2.1]; push_cast; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.untiltRingNorm_ne_zero (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) [IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ)] {y : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ}
    (hy : y ≠ 0) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V ξ y ≠ 0 := by
  have hP := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V _ hξ
  rw [← hP.2.2.2.2.2.1]
  intro h
  apply hy
  have := (hP.2.2.2.2.1 _).1 h
  exact (IsFractionRing.injective _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ)) (by rw [this, map_zero])

section
variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb]
  [Algebra kb Kb] [Algebra Λ (WittVector p O)] (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S')
  (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C') {B LL : Type u} [CommRing B] [IsDomain B] [Field LL] [Algebra B LL] [IsFractionRing B LL]
  (ψ : S' →+* B) (ιK : K →+* LL) (h0 : ∀ r : Λ, ∃ b : B, ιK (algebraMap Λ K r) = algebraMap B LL b)
  (hι : Function.Surjective D.ι)
  (hιK : ∀ (x : D.R) (s : D.S), D.ι x = Ideal.Quotient.mk _ s → ιK x = algebraMap B LL (ψ (L.Φ s)))
  (j₂ : S' →+* WittVector p O) (hd₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j₂ (C'.equation p)))
  (θ : B →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V (j₂ (C'.equation p))) (hθ : ∀ y, θ (ψ y) = Ideal.Quotient.mk _ (j₂ y))

include hθ hd₂ in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.v_localization_eq_untiltRingNorm_of_congr [IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V (j₂ (C'.equation p)))] (P₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (j : D.S →+* WittVector p O) (hl : D.IsChartLiftOf V P₂ j)
    (hsp : Ideal.span {j (D.C.equation p)} = Ideal.span {j₂ (C'.equation p)})
    (hcg : ∀ s, j s - j₂ (L.Φ s) ∈ Ideal.span {j₂ (C'.equation p)}) {x : K}
    (hx : x ∈ @_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt Λ K _ _ _ D.R (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.chartKernel V D C' L ψ ιK h0 hι hιK j₂ θ)) (hxS : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0) :
    x ∈ P₂.R ∧ P₂.seminorm x = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V (j₂ (C'.equation p)) (θ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 ⟨x, hxS⟩)) := by
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.isPrime_chartKernel V D C' L ψ ιK h0 hι hιK j₂ θ
  obtain ⟨a, b, hb, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.mem_localizationAt_iff D.R _ x).1 hx
  have hb0 : (b : K) ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltJacobianChartWithMonomialGenerator.coe_ne_zero_of_notMem hb
  obtain ⟨hbP, hvb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_mem_v_eq_untiltRingNorm_of_congr V D C' L ψ ιK h0 hι hιK j₂ hd₂ θ hθ P₂ j hl hsp hcg b
  obtain ⟨haP, hva⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_mem_v_eq_untiltRingNorm_of_congr V D C' L ψ ιK h0 hι hιK j₂ hd₂ θ hθ P₂ j hl hsp hcg a
  have hθb : θ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.chartSubalgebra_le_integralSubalgebra D C' L ψ ιK h0 hι hιK) b)) ≠ 0 := hb
  have hvb0 : P₂.seminorm b ≠ 0 := by
    rw [hvb]; exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.untiltRingNorm_ne_zero V hd₂ hθb
  have hUb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn P₂.R (b : K) := by
    by_contra hnu
    apply hvb0
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
    rw [dif_pos hbP, (P₂.ker ⟨_, hbP⟩).2 hnu]
    have hP := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V P₂.ξ P₂.dist
    rw [(hP.2.2.2.2.1 0).2 rfl]; rfl
  have hxP : (a : K) / b ∈ P₂.R := by
    rw [div_eq_mul_inv]; exact P₂.R.mul_mem haP hUb.2.2
  refine ⟨hxP, ?_⟩
  have hm := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.untiltPoint_v_mul V P₂ hxP hbP
  rw [div_mul_cancel₀ _ hb0, hva] at hm
  have hphi : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.chartSubalgebra_le_integralSubalgebra D C' L ψ ιK h0 hι hιK) a) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 ⟨_, hxS⟩ * _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.chartSubalgebra_le_integralSubalgebra D C' L ψ ιK h0 hι hιK) b) := by
    rw [← map_mul]; congr 1; apply Subtype.ext; simp [div_mul_cancel₀ _ hb0]
  rw [hphi, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_mul V _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hd₂] at hm
  push_cast at hm
  rw [← hvb] at hm
  exact mul_right_cancel₀ hvb0 hm.symm

include hθ hd₂ in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.v_localization_eq_untiltRingNorm [IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V (j₂ (C'.equation p)))] (P₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (hl : D.IsChartLiftOf V P₂ (j₂.comp L.Φ)) {x : K}
    (hx : x ∈ @_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt Λ K _ _ _ D.R (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.chartKernel V D C' L ψ ιK h0 hι hιK j₂ θ)) (hxS : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebra ιK h0) :
    x ∈ P₂.R ∧ P₂.seminorm x = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V (j₂ (C'.equation p)) (θ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.integralSubalgebraHom ιK h0 ⟨x, hxS⟩)) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.v_localization_eq_untiltRingNorm_of_congr V D C' L ψ ιK h0 hι hιK j₂ hd₂ θ hθ P₂ _ hl (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.span_comp_logChartHom D C' L j₂)
    (fun s => by rw [RingHom.comp_apply, sub_self]; exact Ideal.zero_mem _) hx hxS

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.ValuationOfLocalization

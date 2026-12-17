import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.CommonMonomialDenominator
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.SeminormPointCenters
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SeparatedModels
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)
open Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators (IsIntegrallyClosedIn)
universe u
namespace EvalToField
section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tt : Fin mt → k}

theorem one_notMem_pullback_of_mem_untiltTube (hC : UntiltFieldIsValued Vp) {j : ℕ} (F : EquivariantBoundaryVariety k K' j) {U : PointSpace k K'} {P : UntiltPoint Vp k K' tt}
    (hP : P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube F U) {z : Subalgebra k K'} (hz : IsCenter P z) : (1 : K') ∉ pullback F.X F.π z := by
  intro h1
  have hbdd : BddAbove {t | ∃ R ∈ F.X, IsCenter P R ∧ ∃ f ∈ F.π R, t = P.seminorm f} := by
    refine ⟨1, ?_⟩
    rintro t ⟨R, hR, hc, f, hf, rfl⟩
    exact (hc.2 f (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.boundaryIdeal_subset F hR hf)).1
  have hM0 : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P := by
    apply Real.sSup_nonneg
    rintro t ⟨R, -, -, f, -, rfl⟩
    exact LiftSpecialization.seminorm_nonneg hC P f
  have hb : ∀ f ∈ {f | ∃ R ∈ F.X, Dominates z R ∧ f ∈ F.π R}, P.seminorm f ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P := by
    rintro f ⟨R₀, hR₀, hd, hf⟩
    exact le_csSup hbdd ⟨R₀, hR₀, LiftSpecialization.isCenter_of_dominates P hz hd, f, hf, rfl⟩
  have hS : {f | ∃ R ∈ F.X, Dominates z R ∧ f ∈ F.π R} ⊆ (z : Set K') := by
    rintro f ⟨R₀, hR₀, hd, hf⟩
    exact hd.1 (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.boundaryIdeal_subset F hR₀ hf)
  have key := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.seminorm_le_of_mem_spanIn hC P hz hS _ hM0 hb 1 h1).2
  rw [LiftSpecialization.seminorm_one hC P] at key
  exact absurd hP.2.2.2 (not_lt.2 key)

theorem seminorm_ne_zero_of_mem_boundaryMonoid (hC : UntiltFieldIsValued Vp) {j : ℕ} (F : EquivariantBoundaryVariety k K' j) {P : UntiltPoint Vp k K' tt} (hPX : P.R ∈ F.X)
    (h1 : (1 : K') ∈ F.π P.R) {z : Subalgebra k K'} (hz : IsCenter P z) {R₀ : Subalgebra k K'} (hR₀ : R₀ ∈ F.X)
    (hd : Dominates z R₀) {s : K'} (hs : s ∈ boundaryMonoid (pullback F.X F.π) z) : P.seminorm s ≠ 0 := by
  obtain ⟨A, hA, hAX, hR₀A⟩ := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.exists_isNormalAffineChart_of_mem_space F hR₀
  have hAP : A ≤ P.R := (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.le_of_mem_spec hR₀A).trans (hd.1.trans hz.1)
  have hPA := LiftSpecialization.support_mem_spec_of_le hC F.var P hPX hAX hAP
  obtain ⟨S, -, hSA, -, hS⟩ := F.idl A hA hAX
  rw [hS _ hPA] at h1
  have hex : ∃ t ∈ S, P.seminorm t ≠ 0 := by
    by_contra hno
    push Not at hno
    have hz1 := LiftSpecialization.seminorm_eq_zero_of_mem_spanIn hC P (fun t ht => hAP (hSA ht)) hno 1 h1
    rw [LiftSpecialization.seminorm_one hC P] at hz1
    exact one_ne_zero hz1
  obtain ⟨t, htS, ht0⟩ := hex
  have htR₀ : t ∈ F.π R₀ := by rw [hS _ hR₀A]; exact Submodule.subset_span htS
  have htz : t ∈ pullback F.X F.π z := Submodule.subset_span ⟨R₀, hR₀, hd, htR₀⟩
  obtain ⟨-, n, hn⟩ := hs.2.2 htz
  obtain ⟨r, hr, e⟩ := Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationDenominators.mem_spanIn_singleton_iff.1 hn
  intro h0
  apply ht0
  have hv : P.seminorm (t ^ n) = 0 := by
    rw [e, LiftSpecialization.seminorm_mul hC P (hz.1 hr) (hz.1 hs.1), h0, mul_zero]
  have htP : t ∈ P.R := hAP (hSA htS)
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm.seminorm_pow hC P htP] at hv
  exact (pow_eq_zero_iff'.1 hv).1

end

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] {p : ℕ}

theorem coordinate_mem_boundaryMonoid {π : IdealSheaf k K'} {U : PointSpace k K'} (c : ZariskiChart p π U) {z : Subalgebra k K'} (hz : z ∈ spec c.A)
    {i : Fin c.n} (hi : i ∈ c.C.xs) (h0 : ((c.xA i : c.A) : K') ≠ 0) : ((c.xA i : c.A) : K') ∈ boundaryMonoid π z := by
  have hAz := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.le_of_mem_spec hz
  refine ⟨hAz (c.xA _).2, h0, fun f hf => ?_⟩
  rw [c.pi z hz] at hf
  obtain ⟨r, hr, rfl⟩ := Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationDenominators.mem_spanIn_singleton_iff.1 hf
  refine ⟨z.mul_mem hr (hAz (Subtype.property _)), 1, Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.NormalizationDenominators.mem_spanIn_singleton_iff.2 ?_⟩
  have hα : c.C.α i = (c.C.α i - 1) + 1 := (Nat.sub_add_cancel (c.C.α_pos i hi)).symm
  refine ⟨r * (((∏ j ∈ Finset.univ.erase i, c.xA j ^ c.C.α j : c.A) : K') * ((c.xA i : c.A) : K') ^ (c.C.α i - 1)),
    z.mul_mem hr (z.mul_mem (hAz (Subtype.property _)) (z.pow_mem (hAz (c.xA _).2) _)), ?_⟩
  rw [pow_one, ← Finset.mul_prod_erase Finset.univ (fun j => c.xA j ^ c.C.α j) (Finset.mem_univ i)]
  simp only [Subalgebra.coe_mul, Subalgebra.coe_pow]
  conv_lhs => rw [hα]
  ring
end
end EvalToField
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading

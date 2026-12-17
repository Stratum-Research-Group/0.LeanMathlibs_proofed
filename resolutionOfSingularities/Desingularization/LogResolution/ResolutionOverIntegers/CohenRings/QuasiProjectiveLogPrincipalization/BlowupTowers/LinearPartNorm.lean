import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.LinearPartNormDistinguished
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ValuationSubalgebraCenter
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LinearPartNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter MvPowerSeries
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra (openUnitBallIdeal valuation_nonneg valuation_mul valuation_add_le_max)
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → Λ} {π : IdealSheaf Λ K} {U : PointSpace Λ K}

theorem linearPartNorm_le_of_forall_coeff_single_le {n : ℕ} {ξ : (WittVector p O)} {F : MvPowerSeries (Fin n) (WittVector p O)} {B : NNReal}
    (h : ∀ i, untiltNorm Vp ξ (coeff (Finsupp.single i 1) F) ≤ B) : linearPartNorm Vp ξ F ≤ B :=
  Finset.sup_le fun i _ => h i

theorem untiltNorm_coeff_single_le_linearPartNorm {n : ℕ} (ξ : (WittVector p O)) (F : MvPowerSeries (Fin n) (WittVector p O)) (i : Fin n) :
    untiltNorm Vp ξ (coeff (Finsupp.single i 1) F) ≤ linearPartNorm Vp ξ F :=
  Finset.le_sup (f := fun i => untiltNorm Vp ξ (coeff (Finsupp.single i 1) F)) (Finset.mem_univ i)

theorem linearPartNorm_le_one {n : ℕ} {ξ : (WittVector p O)} (hξ : IsDistinguished Vp ξ) (F : MvPowerSeries (Fin n) (WittVector p O)) : linearPartNorm Vp ξ F ≤ 1 :=
  linearPartNorm_le_of_forall_coeff_single_le fun _ => (ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ).2.2.2.2.2.1 _

theorem linearPartNorm_add_le {n : ℕ} {ξ : (WittVector p O)} (hξ : IsDistinguished Vp ξ) (F G : MvPowerSeries (Fin n) (WittVector p O)) :
    linearPartNorm Vp ξ (F + G) ≤ max (linearPartNorm Vp ξ F) (linearPartNorm Vp ξ G) :=
  linearPartNorm_le_of_forall_coeff_single_le fun i => by
    rw [map_add]
    exact ((ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ).2.2.1 _ _).trans (max_le_max (untiltNorm_coeff_single_le_linearPartNorm ξ F i) (untiltNorm_coeff_single_le_linearPartNorm ξ G i))

theorem linearPartNorm_neg {n : ℕ} {ξ : (WittVector p O)} (hξ : IsDistinguished Vp ξ) (F : MvPowerSeries (Fin n) (WittVector p O)) :
    linearPartNorm Vp ξ (-F) = linearPartNorm Vp ξ F := by
  unfold linearPartNorm
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [map_neg, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.untiltNorm_neg Vp hξ]

theorem linearPartNorm_sub_le {n : ℕ} {ξ : (WittVector p O)} (hξ : IsDistinguished Vp ξ) (F G : MvPowerSeries (Fin n) (WittVector p O)) :
    linearPartNorm Vp ξ (F - G) ≤ max (linearPartNorm Vp ξ F) (linearPartNorm Vp ξ G) := by
  rw [sub_eq_add_neg]
  exact (linearPartNorm_add_le hξ F (-G)).trans (by rw [linearPartNorm_neg hξ])

theorem linearPartNorm_mul_le {n : ℕ} {ξ : (WittVector p O)} (hξ : IsDistinguished Vp ξ) (F G : MvPowerSeries (Fin n) (WittVector p O)) :
    linearPartNorm Vp ξ (F * G) ≤
      max (untiltNorm Vp ξ (constantCoeff F) * linearPartNorm Vp ξ G) (linearPartNorm Vp ξ F * untiltNorm Vp ξ (constantCoeff G)) :=
  linearPartNorm_le_of_forall_coeff_single_le fun i => by
    have hN := ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ
    rw [SchwarzLemmaLinearPart.coeff_single_one_mul]
    refine (hN.2.2.1 _ _).trans (max_le_max ?_ ?_)
    · rw [hN.2.1]; gcongr; exact untiltNorm_coeff_single_le_linearPartNorm ξ G i
    · rw [hN.2.1]; gcongr; exact untiltNorm_coeff_single_le_linearPartNorm ξ F i

theorem prod_chartUnits_zpow_mem_boundaryMonoid {x : Subalgebra Λ K} (C : LogCoordinates x (π x)) (hπx : π x ⊆ x) {a : Fin C.r → ℤ} (ha : a ∈ C.Q) :
    ((∏ i, C.e i ^ a i : Kˣ) : K) ∈ boundaryMonoid π x := by
  refine ⟨C.mem a ha, Units.ne_zero _, fun f hf => ?_⟩
  obtain ⟨a₀, -, hn, hrad⟩ := C.bdry
  have hfr : f ∈ radicalIn x (π x) := ⟨hπx hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  rw [hrad] at hfr
  obtain ⟨hfx, n, hfn⟩ := hfr
  obtain ⟨N, hN⟩ := hn a ha
  have key : ((∏ i, C.e i ^ a₀ i : Kˣ) : K) ^ N =
      ((∏ i, C.e i ^ a i : Kˣ) : K) * ((∏ i, C.e i ^ (N • a₀ - a) i : Kˣ) : K) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have e : (N • a₀ - a) i = a₀ i * (N : ℤ) - a i := by
      simp [Pi.sub_apply, nsmul_eq_mul, mul_comm]
    rw [e, zpow_sub, zpow_mul, zpow_natCast]
    group
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hfn
  rw [Subalgebra.smul_def, smul_eq_mul] at hr
  refine ⟨hfx, n * N, ?_⟩
  rw [pow_mul, ← hr, mul_pow, key]
  refine Submodule.mem_span_singleton.2 ⟨r ^ N * ⟨_, C.mem _ hN⟩, ?_⟩
  rw [Subalgebra.smul_def, smul_eq_mul]
  simp only [Subalgebra.coe_mul, Subalgebra.coe_pow]
  ring

theorem prod_chartUnits_zpow_mem_nonUnitsIn {x : Subalgebra Λ K} (C : LogCoordinates x (π x)) {a : Fin C.r → ℤ} (ha : a ∈ C.Q) (hne : a ≠ 0) :
    ((∏ i, C.e i ^ a i : Kˣ) : K) ∈ nonUnitsIn x := by
  rw [C.maxl]
  exact Submodule.subset_span (Or.inl ⟨a, ha, hne, rfl⟩)

theorem linearPartNorm_algebraMap {n : ℕ} {ξ : (WittVector p O)} (hξ : IsDistinguished Vp ξ) (a : (WittVector p O)) :
    linearPartNorm Vp ξ (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) a) = 0 := by
  refine le_antisymm (linearPartNorm_le_of_forall_coeff_single_le fun i => ?_) zero_le
  rw [← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.coeff_C, if_neg (by simp),
    ((ChartDistanceProperties.untiltNormIsValuation Vp _ hξ).2.2.2.2.1 0).2 (Ideal.zero_mem _)]

theorem linearPartNorm_distinguishedPowerSeries_le {n : ℕ} {ξ : (WittVector p O)} (hξ : IsDistinguished Vp ξ) (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O)) :
    linearPartNorm Vp ξ (distinguishedPowerSeries π₀ h) ≤ Vp.v π₀ := by
  unfold distinguishedPowerSeries
  refine (linearPartNorm_sub_le hξ _ _).trans (max_le ?_ ?_)
  · rw [linearPartNorm_algebraMap hξ]; exact zero_le
  · refine (linearPartNorm_mul_le hξ _ _).trans (max_le ?_ ?_)
    · rw [SchwarzLemmaLinearPart.constantCoeff_algebraMap, (ChartDistanceProperties.untiltNormIsValuation Vp _ hξ).1]
      exact mul_le_of_le_one_right zero_le (linearPartNorm_le_one hξ _)
    · rw [linearPartNorm_algebraMap hξ, zero_mul]; exact zero_le

theorem linearPartNorm_sub_algebraMap_mul_le {n : ℕ} {ξ : WittVector p O} (hξ : IsDistinguished Vp ξ) (F G : MvPowerSeries (Fin n) (WittVector p O))
    (a : WittVector p O) :
    linearPartNorm Vp ξ (F - algebraMap (WittVector p O) _ a * G) ≤ max (linearPartNorm Vp ξ F) (linearPartNorm Vp ξ G) := by
  refine (linearPartNorm_sub_le hξ _ _).trans (max_le_max le_rfl ?_)
  refine (linearPartNorm_mul_le hξ _ _).trans (max_le ?_ ?_)
  · rw [SchwarzLemmaLinearPart.constantCoeff_algebraMap]; exact mul_le_of_le_one_left zero_le ((ChartDistanceProperties.untiltNormIsValuation Vp _ hξ).2.2.2.2.2.1 _)
  · rw [linearPartNorm_algebraMap hξ, zero_mul]; exact zero_le

theorem mem_of_mem_spanIn {R : Subalgebra Λ K} {S : Set K} (hS : S ⊆ R) {x : K} (hx : x ∈ spanIn R S) : x ∈ R := by
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul r y _ hy =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      exact R.mul_mem r.2 hy

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.LinearPartNorm

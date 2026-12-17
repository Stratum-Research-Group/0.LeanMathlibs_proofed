import Desingularization.FunctorialResolution.JetTubes.JetSetup.SubchartProperties
import Desingularization.FunctorialResolution.JetTubes.JetSetup.FrameChartsInNormalization
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra algebraTubeChartAlgebra algebraFrameChartAlgebra

theorem normal_range_scalarTower {k R F : Type u} [Field k] [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field F]
    [Algebra R F] [IsFractionRing R F] [Algebra k R] [Algebra k F] [IsScalarTower k R F] :
    Desingularization.SemistableReduction.BirationalAlgebra.IsNormal (IsScalarTower.toAlgHom k R F).range := by
  intro x hx
  obtain ⟨p, hpm, hp⟩ := hx
  let f : R →+* (IsScalarTower.toAlgHom k R F).range :=
    ((IsScalarTower.toAlgHom k R F).rangeRestrict : R →+* (IsScalarTower.toAlgHom k R F).range)
  have hf : Function.Surjective f := AlgHom.rangeRestrict_surjective _
  have hl : p ∈ Polynomial.lifts f := (Polynomial.lifts_iff_coeff_lifts p).mpr fun n => hf _
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hpm
  have hcomp : (algebraMap (IsScalarTower.toAlgHom k R F).range F).comp f = algebraMap R F := by
    ext r; rfl
  have hxR : IsIntegral R x := by
    refine ⟨q, hqm, ?_⟩
    rw [← hq, Polynomial.eval₂_map, hcomp] at hp
    exact hp
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hxR
  exact ⟨y, rfl⟩

theorem inv_pow_mul_inv {F : Type u} [Field F] (u t : F) (n : ℕ) : (u ^ n * t⁻¹)⁻¹ = u⁻¹ ^ n * t := by
  rw [mul_inv, inv_inv, inv_pow]

private theorem away_le_of_le_of_inv_mem {k L : Type u} [Field k] [Field L] [Algebra k L]
    {A B : Subalgebra k L} {f : L} (hA : A ≤ B) (hf : f⁻¹ ∈ B) :
    Desingularization.SemistableReduction.BirationalAlgebra.away A f ≤ B :=
  Algebra.adjoin_le (Set.union_subset hA (Set.singleton_subset_iff.mpr hf))

theorem chart_smoothness_hypothesis : S.ChartSmoothness := by
  have : Desingularization.PerfectBaseField k := ⟨S.perfectField⟩
  intro i j a' b' h₁ h₂ TA g Jm hg _ hIC D hD i' Ψ X' hSub hPM hpar hd s hs hX' hAff hcinv hu φ hφ
  have := hIC
  obtain ⟨hFG, hSpan, ⟨hXX, hsm⟩, hTube, hVar, hDet, -⟩ := hSub
  obtain ⟨hTP, hj₀, hn₀, hII, hJac, hNNN, hpJ, hpN, hpj, hpn⟩ := hPM
  have hdJ : TA.embeddingData.jacobianDet g Jm ∈ TA.embeddingData.jacobianIdeal S.tubeLevel :=
    Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span ⟨g, hg, Jm, rfl⟩))
  have hgen := SmoothRestriction.ChartFamilies.generators_mem_chartSubalgebra hD i' Ψ hFG hSpan
      (S.tubeToFraction TA g Jm) hTube (TA.embeddingData.jacobianDet g Jm) hd
      (↑(TA.embeddingData.vanishingIdeal S.innerBound)) (↑(TA.embeddingData.jacobianIdeal S.tubeLevel))
      (↑(TA.embeddingData.newtonIdeal S.tubeLevel)) hdJ hTP hII hj₀ hn₀ hJac hNNN hpJ hpN hpj hpn
  obtain ⟨hc, hc0, hcII, hcJac, hcN⟩ := hgen
  have hRn : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal
      (S.frameChartToField TA g Jm).range := normal_range_scalarTower
  have hR'n := ChartSubalgebras.normal_away hRn (AlgHom.mem_range_self (S.frameChartToField TA g Jm) s)
  have hCn := (SmoothRestriction.ChartFamilies.chartSubalgebra_isChart hD i' Ψ hFG hSpan).2.2
  have hCcn := ChartSubalgebras.normal_away hCn hc
  have hCle := SmoothRestriction.ChartFamilies.chartSubalgebra_le D Ψ X' i' hR'n hX' hAff
  have hsub : SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' i' ≤
      Desingularization.SemistableReduction.BirationalAlgebra.away
        (SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' i')
        (SmoothRestriction.ChartFamilies.chartParameter D Ψ i' (S.discriminantInFraction TA g Jm)) :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hXC := (SmoothRestriction.ChartFamilies.le_chartSubalgebra D Ψ X' i').trans hsub
  obtain ⟨u, n, hu', hsu⟩ := hu
  have key := (congrArg (fun y => y⁻¹) hsu).trans (inv_pow_mul_inv u _ n)
  have hsinv : (S.frameChartToField TA g Jm s)⁻¹ ∈ SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' i' :=
    (congrArg (· ∈ SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' i') key).mpr (mul_mem (pow_mem hu' n) hc)
  have hpar0 : S.tubeToFraction TA g Jm (TA.embeddingData.parameter * TA.embeddingData.jacobianDet g Jm) ≠ 0 := by
    have hmul := map_mul (S.tubeToFraction TA g Jm) TA.embeddingData.parameter (TA.embeddingData.jacobianDet g Jm)
    exact (congrArg (· ≠ 0) hmul).mpr
      (mul_ne_zero ((congrArg (· ≠ 0) hpar).mpr ((map_ne_zero Ψ).mpr S.parameter_ne_zero)) hd)
  have hVI : ∀ x ∈ TA.embeddingData.vanishingIdeal S.innerBound,
      S.tubeToFraction TA g Jm x / S.tubeToFraction TA g Jm TA.embeddingData.parameter ^ S.innerBound ∈
      Desingularization.SemistableReduction.BirationalAlgebra.away
        (SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' i')
        (SmoothRestriction.ChartFamilies.chartParameter D Ψ i' (S.discriminantInFraction TA g Jm)) := fun x hx =>
    (congrArg (fun y => S.tubeToFraction TA g Jm x / y ^ S.innerBound ∈
      Desingularization.SemistableReduction.BirationalAlgebra.away
        (SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' i')
        (SmoothRestriction.ChartFamilies.chartParameter D Ψ i' (S.discriminantInFraction TA g Jm))) hpar).mpr (hsub (hcII x hx))
  have hJW : ∀ x ∈ TA.embeddingData.jacobianIdeal S.tubeLevel,
      S.tubeToFraction TA g Jm x / S.tubeToFraction TA g Jm (TA.embeddingData.jacobianDet g Jm) ∈
      Desingularization.SemistableReduction.BirationalAlgebra.away
        (SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' i')
        (SmoothRestriction.ChartFamilies.chartParameter D Ψ i' (S.discriminantInFraction TA g Jm)) := hcJac
  have hNW : ∀ x ∈ TA.embeddingData.newtonIdeal S.tubeLevel,
      S.tubeToFraction TA g Jm x / (S.tubeToFraction TA g Jm TA.embeddingData.parameter ^ S.M * S.tubeToFraction TA g Jm (TA.embeddingData.jacobianDet g Jm)) ∈
      Desingularization.SemistableReduction.BirationalAlgebra.away
        (SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' i')
        (SmoothRestriction.ChartFamilies.chartParameter D Ψ i' (S.discriminantInFraction TA g Jm)) := fun x hx =>
    (congrArg (fun y => S.tubeToFraction TA g Jm x / (y ^ S.M * S.tubeToFraction TA g Jm (TA.embeddingData.jacobianDet g Jm)) ∈
      Desingularization.SemistableReduction.BirationalAlgebra.away
        (SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' i')
        (SmoothRestriction.ChartFamilies.chartParameter D Ψ i' (S.discriminantInFraction TA g Jm))) hpar).mpr (hcN x hx)
  have hle1 : Desingularization.SemistableReduction.BirationalAlgebra.away (S.frameChartToField TA g Jm).range
      (S.frameChartToField TA g Jm s) ≤
      Desingularization.SemistableReduction.BirationalAlgebra.away
        (SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' i')
        (SmoothRestriction.ChartFamilies.chartParameter D Ψ i' (S.discriminantInFraction TA g Jm)) := by
    refine away_le_of_le_of_inv_mem ?_ (hsub hsinv)
    rintro x ⟨y, rfl⟩
    exact S.frameChart_le_normal TA g Jm
      (Desingularization.SemistableReduction.BirationalAlgebra.away
          (SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' i')
          (SmoothRestriction.ChartFamilies.chartParameter D Ψ i' (S.discriminantInFraction TA g Jm))) hCcn (S.tubeToFraction TA g Jm) (fun _ => rfl) hpar0
      (fun e => hXC (hTube e)) hVI hJW hNW (fun z => hXC (hVar z)) (hXC hDet) y
  have hle2 : Desingularization.SemistableReduction.BirationalAlgebra.away
        (SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' i')
        (SmoothRestriction.ChartFamilies.chartParameter D Ψ i' (S.discriminantInFraction TA g Jm)) ≤
      Desingularization.SemistableReduction.BirationalAlgebra.away (S.frameChartToField TA g Jm).range
        (S.frameChartToField TA g Jm s) :=
    away_le_of_le_of_inv_mem hCle hcinv
  exact SmoothRestriction.ChartFamilies.chartSubalgebra_away_smooth hD i' Ψ hSpan hXX hsm hc hc0
    (S.awayToFractionField TA g Jm hs) (S.awayToFractionField_injective TA g Jm hs)
    ((S.awayToFractionField_range_eq TA g Jm hs).trans (le_antisymm hle1 hle2)) φ hφ

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes

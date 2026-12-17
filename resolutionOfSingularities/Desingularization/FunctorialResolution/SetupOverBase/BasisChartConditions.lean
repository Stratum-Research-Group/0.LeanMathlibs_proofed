import Desingularization.FunctorialResolution.SetupOverBase.BasisCharts.IdempotentCharts
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

open Polynomial TensorProduct Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension

namespace Desingularization.FunctorialResolution.SetupOverBase.BasisCharts

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 4000000 in
theorem basisChartConditions_of_pieces : Desingularization.FunctorialResolution.SetupOverBase.BasisChartConditions.{u} := by
  unfold Desingularization.FunctorialResolution.SetupOverBase.BasisChartConditions
  intro k _ _ A C _ _ _ _ _ _ _ _ _ _ M _ 𝔠 IS Q hR hFG h h₃ hB s e he ho hs hd φ hφ QC hRC a b ha hb n n' m₁ m₂ h₁ h₂ hm₁ hm₂
  by_cases hab : a = b
  swap
  · have h0 : m₁ * m₂ = 0 := by
      calc m₁ * m₂ = (m₁ * φ (e a)) * (m₂ * φ (e b)) := by rw [hm₁, hm₂]
        _ = m₁ * m₂ * φ (e a * e b) := by rw [map_mul]; ring
        _ = 0 := by rw [ho a ha b hb hab, map_zero, mul_zero]
    rw [if_neg hab]
    exact chartConditions_of_mul_eq_zero k QC h₁ h₂ h0 h h₃
  subst hab
  rw [if_pos rfl]
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  haveI : Algebra.FiniteType A C := Algebra.FiniteType.of_restrictScalars_finiteType k A C
  haveI : Algebra.FinitePresentation A C := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  haveI : Algebra.FormallySmooth A C := Algebra.FormallySmooth.of_isLocalization M
  haveI : Algebra.Smooth A C := {}
  haveI : Algebra.FormallyUnramified A C := Algebra.FormallyUnramified.of_isLocalization (Rₘ := C) M
  have hα : ∀ x, φ (algebraMap A (FractionRing A) x) = algebraMap C (FractionRing C) (algebraMap A C x) :=
    fun x => RingHom.congr_fun hφ x
  obtain ⟨Φ, hΦ⟩ := rees_baseChange_smooth k A (FractionRing A) C (FractionRing C) φ hφ 𝔠 IS Q QC hR hRC
  have hM : ∀ ν x, x ∈ Q.piece ν → φ x ∈ QC.piece ν := by
    intro ν x hx
    have hx' : x ∈ (Q.piece ν : Set (FractionRing A)) := hx
    rw [hR.2 ν] at hx'
    have hφx : φ x ∈ (QC.piece ν : Set (FractionRing C)) := by
      rw [hRC.2 ν]
      obtain ⟨N, c, hc, hsum⟩ := hx'
      refine ⟨N, fun i => algebraMap A C (c i), fun i => ?_, ?_⟩
      · have hci := Ideal.mem_map_of_mem (algebraMap A C) (hc i)
        simpa only [Ideal.map_pow, Ideal.map_mul] using hci
      · have hφs := congrArg φ hsum
        simpa only [map_add, map_sum, map_mul, map_pow, hα, map_zero] using hφs
    exact hφx
  have he0 := (he a ha).1
  have hei := (he a ha).2
  have hs₁ := mem_span_mapGenerators φ hα hR QC hM Φ hΦ (e a) h₁ hm₁
  have hs₂ := mem_span_mapGenerators φ hα hR QC hM Φ hΦ (e a) h₂ hm₂
  have hsm := good_chart_of_smooth_localization k φ hα Q QC hM Φ hΦ he0 hei (hd a ha) h₁ h₂ hs₁ hs₂
  obtain ⟨H1, H2⟩ := (good_away_chart_iff k QC a h₁ h₂).mp hsm
  haveI hQft : Algebra.FiniteType A Q.bigradedAlgebra := (Subalgebra.fg_iff_finiteType _).mp hFG
  have hCft : Algebra.FiniteType C QC.bigradedAlgebra := by
    haveI : Algebra.FiniteType C (C ⊗[A] Q.bigradedAlgebra) := Algebra.FiniteType.baseChange C
    exact Algebra.FiniteType.equiv inferInstance Φ
  letI : Algebra k (QC.Chart h₁ h₂) := ((algebraMap C (QC.Chart h₁ h₂)).comp (algebraMap k C)).toAlgebra
  have hfgC := finiteType_of_tower_away (k := k) (B := C) inferInstance (finiteType_chart QC hCft h₁ h₂)
    (QC.chartParameter h₁ h₂)
  have hG₁ := mapGenerators_subset Q QC φ hM he0 (n + 1, 0)
  have hG₂ := mapGenerators_subset Q QC φ hM he0 (0, n' + 1)
  have hsC := span_chart_generators_eq_top QC _ _ hG₁ hG₂ h₁ h₂ hs₁ hs₂ (QC.Chart h₁ h₂)
    (IsLocalization.Away.algebraMap_isUnit _)
  refine ⟨H1, H2, ?_, ?_⟩
  · refine fittingIdeal_pow_mem_away (k := k) (QC.chartParameter h₁ h₂) a h hfgC _ hsC ?_
    rintro r ⟨g₁, g₂, k₁, k₂, rfl⟩
    obtain ⟨x₁, hx₁, hg₁⟩ := id k₁
    obtain ⟨x₂, hx₂, hg₂⟩ := id k₂
    subst hg₁ hg₂
    obtain ⟨F1, F2, F3⟩ := chartConditions_of_idempotent k Q hQft h h₃ hB he0 hei (hd a ha) hx₁ hx₂
    exact (chartConditions_of_localization M φ hα Q QC hM Φ hΦ (mul_idempotent_mem_piece Q hx₁ he0)
      (mul_idempotent_mem_piece Q hx₂ he0) h₁ h₂ a h h₃ F1 F2 F3).1
  · intro F hF
    cases F
    subst hF
    unfold AnnihilatesH1Cotangent
    refine cotangentTorsionBound_of_span_eq_top (k := k) (QC.chartParameter h₁ h₂) h₃ _ hsC ?_
    rintro r ⟨g₁, g₂, k₁, k₂, rfl⟩
    obtain ⟨x₁, hx₁, hg₁⟩ := id k₁
    obtain ⟨x₂, hx₂, hg₂⟩ := id k₂
    subst hg₁ hg₂
    obtain ⟨F1, F2, F3⟩ := chartConditions_of_idempotent k Q hQft h h₃ hB he0 hei (hd a ha) hx₁ hx₂
    exact (chartConditions_of_localization M φ hα Q QC hM Φ hΦ (mul_idempotent_mem_piece Q hx₁ he0)
      (mul_idempotent_mem_piece Q hx₂ he0) h₁ h₂ a h h₃ F1 F2 F3).2

end Desingularization.FunctorialResolution.SetupOverBase.BasisCharts

namespace Desingularization.FunctorialResolution.SetupOverBase

theorem basisChartConditions : Desingularization.FunctorialResolution.SetupOverBase.BasisChartConditions.{u} := by
  exact BasisCharts.basisChartConditions_of_pieces

end Desingularization.FunctorialResolution.SetupOverBase

import Foliation.AllRanks.Global.Stages.KummerStepChartDatum

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace Foliation.AllRanks.Global.Stages

open Resolution Presentation KummerStep Polynomial

theorem stepOnContactChart : StepOnContactChart.{u, v} := by
  intro E _ A B _ _ _ ρ n δ cT pi b jB hP hj D0 hD D hS r hr ci v hH hF t ht
  subst hr
  obtain ⟨hdat, ⟨hr0, g, hg, hgeq⟩, hft, hsp, hpi, hcomp, hR, halg, ⟨g0, hg0, het⟩, hloc⟩ := hS
  have hw : 1 ≤ ci.denominator := hH.2.1
  have hN : 1 ≤ ci.exponent := hH.2.2.1
  have hwN : ci.denominator * ci.exponent ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hwN1 : 1 ≤ ci.denominator * ci.exponent := Nat.one_le_iff_ne_zero.mpr hwN
  have hu : IsUnit ((ci.denominator * ci.exponent : ℕ) : D.M) := hdat.2.1 _ hwN
  have hSJ : ∀ q ∈ ci.idealGens, 0 < q.2 ∧ ∃ m : ℕ, ci.exponent * ci.denominator = m * q.2 := hH.2.2.2.2.2.2.2.2.2.1
  have hRJ : ∀ f ∈ D.Δ.ideal, f ∈ ci.reesIdeal 1 := hH.2.2.2.2.2.2.2.2.2.2.2.2.1
  haveI : IsNoetherianRing D.M := hdat.1
  refine ⟨kummerChartMap ci D.π t hF hwN ht, kummerChartMap_algebraMap ci D.π t hF hwN ht, kummerChartMap_radicalInChart ci D.π t hF hwN ht,
    fun π1' h1 h2 => kummerChartMap_unique ci D.π t hF hwN ht π1' h1 h2, ?_,
    subset_range_kummerChartMap ci D.π t hF hwN ht hw, kummerChartMap_isIntegral ci D.π t hF hwN ht hw hSJ⟩
  intro Dt hE D1 hC
  have hR1 : D1.ideal = ci.chartIdeal D.Δ := hC.2.2.2
  have hker : D1.ideal ≤ RingHom.ker (kummerChartMap ci D.π t hF hwN ht) := by
    rw [hR1]
    unfold BlowupChartData.chartIdeal
    rw [Ideal.span_le]
    rintro m ⟨f, hf, hm⟩
    show kummerChartMap ci D.π t hF hwN ht m = 0
    rw [kummerChartMap_apply, hm, _root_.map_mul, rootLift_ι, RingHom.mem_ker.mp (hR hf), zero_mul]
  refine ⟨⟨chartDatum_isLieDatum Dt hH hE D1 hC, chartDatum_basis_change_unit hr0 D.σ0 D0 D.rootProduct g hg hgeq Dt hH hE D1 hC,
    ?_, ?_, ?_, ?_, hker, ?_, ?_, ?_⟩, ?_⟩
  · show RingHom.FiniteType ((algebraMap D.M ci.chartRing).comp D.σ0)
    refine RingHom.FiniteType.comp ?_ hft
    rw [RingHom.finiteType_algebraMap]
    exact (Subalgebra.fg_iff_finiteType _).mp fg_chartRing_of_blowupChartData
  · show kummerChartMap ci D.π t hF hwN ht (algebraMap D.M ci.chartRing D.rootProduct * ci.radicalInChart) ≠ 0
    rw [_root_.map_mul, kummerChartMap_algebraMap, kummerChartMap_radicalInChart]; exact mul_ne_zero hsp (root_ne_zero ci D.π t hF hwN ht)
  · intro i f hf
    obtain ⟨h, hD, -, -⟩ := hC
    refine derivation_mapsTo_map_ideal (((algebraMap D.M ci.chartRing).comp D.σ0).comp MvPolynomial.C) pi (D1.derivation i)
      (fun x hx => ?_) f hf
    show D1.derivation i (algebraMap D.M ci.chartRing (D.σ0 (MvPolynomial.C x))) ∈ _
    rw [chartDatum_D_algebraMap Dt hE D1 h hD i]
    refine Ideal.sum_mem _ (fun k _ => Ideal.mul_mem_left _ _ ?_)
    have h1 : D.Δ.derivation k (D.σ0 (MvPolynomial.C x)) ∈ pi.map (D.σ0.comp MvPolynomial.C) :=
      hpi k _ (Ideal.mem_map_of_mem (D.σ0.comp MvPolynomial.C) hx)
    have h2 := Ideal.mem_map_of_mem (algebraMap D.M ci.chartRing) h1
    rw [Ideal.map_map] at h2
    exact h2
  · show (kummerChartMap ci D.π t hF hwN ht).comp ((algebraMap D.M ci.chartRing).comp D.σ0) = _
    rw [← RingHom.comp_assoc, ← hcomp]
    congr 1
    exact RingHom.ext (kummerChartMap_algebraMap ci D.π t hF hwN ht)
  · exact kummerChartMap_isAlgebraic ci D.π t hF hwN ht _ hw hSJ halg
  · refine ⟨ci.radicalInChart * algebraMap D.M ci.chartRing g0, ?_, etale_kummerChart_away ci D.σ0 g0 het hwN1 hu⟩
    rw [RingHom.mem_ker, _root_.map_mul, kummerChartMap_radicalInChart, kummerChartMap_algebraMap]
    exact mul_ne_zero (root_ne_zero ci D.π t hF hwN ht) (fun h => hg0 (RingHom.mem_ker.mpr h))
  · intro y hy
    obtain ⟨u', hu', hu'y⟩ := kummerChartMap_unramified D.π ci t hF hwN ht hu D.Δ.ideal hloc y hy
    exact ⟨u', hu', by rw [hR1]; exact map_R_le_R1 hw hRJ hu'y⟩
  · intro q1 hq1 hkq
    exact AnyUniverse.invariantDropsOnBlowupChart.{v} D.Δ rfl ci v hH Dt hE D1 hC q1 hq1 (le_trans hker hkq)

end Foliation.AllRanks.Global.Stages

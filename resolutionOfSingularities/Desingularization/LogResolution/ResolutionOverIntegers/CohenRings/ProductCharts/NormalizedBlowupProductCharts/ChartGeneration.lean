import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.ProductChartPowerMul
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace BallRepresentatives.RestrictedVariables.ContractionDescent

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.RestrictedVariables.ContractionDescent.chartGeneration_of_powerCondition (hP : UniformizerPowMemIdeal.{u}) : ChartIntegralClosureGenerators.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy I' hSt l
  classical
  have hB := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.subalgebraSpec_properties kb
  obtain ⟨m, hm⟩ := hP p O Vp Λ kb red t KV F eqv V Tv r₀ om hstd yy I' hSt l
  have hchart := yy.D.chart l
  obtain ⟨S, hSf, hSA, -, hSeq⟩ := hSt.1.1 (yy.D.A l) hchart.1 hchart.2
  obtain ⟨P, hPc, hPe, -⟩ := yy.prod.hh_pol l
  obtain ⟨Qh, hQh⟩ : P ∈ Set.range (MvPolynomial.map (yy.prod.tiltChart l).Rb.val.toRingHom) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro x hx
    obtain ⟨d, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hx
    exact ⟨⟨_, hPc d⟩, rfl⟩
  have hQh' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IntegralClosureEqExtendedContraction.evalAt yy.ib yy.prod.β
      (MvPolynomial.map (yy.prod.tiltChart l).Rb.val.toRingHom Qh) = yy.prod.hh l := by
    rw [hQh, ← hPe, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]; rfl
  have hh_in : yy.prod.hh l ∈ yy.D.A l := by
    rw [yy.prod.A_eq l]; unfold productChart
    exact Algebra.adjoin_mono Set.subset_union_left
      (by rw [← hPe]; exact aeval_map_mem_adjoin_image_union_range _ _ _ P hPc)
  have hrep : ∀ s ∈ S, ∃ (n : ℕ) (Q : MvPolynomial (Fin yy.prod.N1) (yy.prod.tiltChart l).Rb),
      (yy.prod.hh l ≠ 0 ∨ n = 0) ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IntegralClosureEqExtendedContraction.evalAt yy.ib yy.prod.β
        (MvPolynomial.map (yy.prod.tiltChart l).Rb.val.toRingHom Q) = yy.prod.hh l ^ n * s := by
    intro s hs
    have h1 := hSA hs
    rw [yy.prod.A_eq l] at h1
    exact exists_pow_mul_eq_eval_of_mem_productChart yy.ib yy.prod.β _ _ Qh hQh' s h1
  choose! n Q hnQ using hrep
  let πm : yy.tiltData.Kb := (((yy.prod.tiltChart l).πRb : (yy.prod.tiltChart l).Rb) : yy.tiltData.Kb) ^ m
  let T : Finset yy.tiltData.Kb := insert πm (insert 0 (hSf.toFinset.biUnion fun s =>
    (Q s).support.image fun d => (((Q s).coeff d : (yy.prod.tiltChart l).Rb) : yy.tiltData.Kb)))
  have hTmem : ∀ t ∈ T, t = πm ∨ t = 0 ∨
      ∃ s ∈ S, ∃ d, t = (((Q s).coeff d : (yy.prod.tiltChart l).Rb) : yy.tiltData.Kb) := by
    intro t ht
    rcases Finset.mem_insert.1 ht with h | ht'
    · exact Or.inl h
    rcases Finset.mem_insert.1 ht' with h | h
    · exact Or.inr (Or.inl h)
    obtain ⟨s, hs, hd⟩ := Finset.mem_biUnion.1 h
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hd
    exact Or.inr (Or.inr ⟨s, hSf.mem_toFinset.1 hs, d, rfl⟩)
  have hcoefT : ∀ s ∈ S, ∀ d, (((Q s).coeff d : (yy.prod.tiltChart l).Rb) : yy.tiltData.Kb) ∈ T := by
    intro s hs d
    by_cases hd : (Q s).coeff d = 0
    · rw [hd]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.2 ⟨s, hSf.mem_toFinset.2 hs, ?_⟩))
      exact Finset.mem_image.2 ⟨d, MvPolynomial.mem_support_iff.2 hd, rfl⟩
  refine ⟨T, ?_, ⟨m, Finset.mem_insert_self _ _⟩, ?_⟩
  · intro t ht
    rcases hTmem t ht with rfl | rfl | ⟨s, hs, d, rfl⟩
    · exact Subalgebra.pow_mem _ (yy.prod.tiltChart l).πRb.2 _
    · exact Subalgebra.zero_mem _
    · exact ((Q s).coeff d).2
  intro R'' hR''
  have hIS : I' R'' = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R'' S := hSeq R'' hR''
  have hAR := le_of_mem_spec hR''
  have hβR : ∀ b, yy.prod.β b ∈ R'' := fun b => hAR (by
    rw [yy.prod.A_eq l]; unfold productChart
    exact Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_union_right _ ⟨b, rfl⟩)))
  have hhinv : (yy.prod.hh l)⁻¹ ∈ R'' := hAR (by
    rw [yy.prod.A_eq l]; unfold productChart
    exact Algebra.subset_adjoin (Set.mem_union_right _ rfl))
  apply Set.Subset.antisymm
  · refine Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties.integralClosureIdeal_mono hB le_rfl fun f hf => ?_
    apply (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties.spanIn_integralClosureIdeal_eq_and_idem hB).2.2.1
    rw [hIS] at hf
    refine (Submodule.span_le.2 ?_) hf
    intro s hs
    have hphi := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IntegralClosureEqExtendedContraction.evalAt_mem_spanIn R'' yy.ib yy.prod.β hβR
      (yy.ib '' (T : Set yy.tiltData.Kb))
      (MvPolynomial.map (yy.prod.tiltChart l).Rb.val.toRingHom (Q s))
      (fun d => by rw [MvPolynomial.coeff_map]; exact ⟨_, hcoefT s hs d, rfl⟩)
    have hpre : {x : yy.tiltData.Kb | yy.ib x ∈ yy.ib '' (T : Set yy.tiltData.Kb)} =
        (T : Set yy.tiltData.Kb) :=
      Set.preimage_image_eq _ yy.ib.injective
    rw [hpre, (hnQ s hs).2] at hphi
    have e : s = ((yy.prod.hh l)⁻¹) ^ n s * (yy.prod.hh l ^ n s * s) := by
      rcases (hnQ s hs).1 with h0 | h0
      · rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ h0, one_pow, one_mul]
      · rw [h0, pow_zero, pow_zero, one_mul, one_mul]
    rw [SetLike.mem_coe, e]
    exact Submodule.smul_mem _ (⟨_, R''.pow_mem hhinv _⟩ : R'') hphi
  · refine Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties.integralClosureIdeal_mono hB le_rfl ?_
    rintro _ ⟨t, ht, rfl⟩
    rcases hTmem t ht with rfl | rfl | ⟨s, hs, d, rfl⟩
    · exact mem_integralClosureIdeal_of_mem (hm R'' hR'')
    · rw [map_zero]; exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties.zero_mem_integralClosureIdeal _ _
    · obtain ⟨i, q, e, G, -, he, hι, hβq, hG, hdet, hEq, hst⟩ :=
        exists_stablePresentation_translatingVars p O Vp Λ kb red t KV F eqv V Tv r₀ om hstd yy I' hSt R''
          (hchart.2 hR'')
      obtain ⟨hGG, hGi⟩ :=
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IntegralClosureEqExtendedContraction.mul_inv_eq_one_and_inv_mem R'' G (fun b l => (hG b l).1) hdet
      have hspan := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties.spanIn_integralClosureIdeal_eq_and_idem hB (R := R'') (I := I' R'')).1
      have hM : ∀ x, x ∈ Submodule.span R'' (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R'' (I' R'')) ↔
          x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R'' (I' R'') := by
        intro x
        rw [← SetLike.mem_coe]
        exact Iff.of_eq (congrArg (x ∈ ·) hspan)
      have hcoef : ∀ d', MvPowerSeries.coeff d' (q.τ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IntegralClosureEqExtendedContraction.evalAt yy.ib yy.prod.β
          (MvPolynomial.map (yy.prod.tiltChart l).Rb.val.toRingHom (Q s)))) ∈
          Submodule.span R'' (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R'' (I' R'')) := by
        intro d'
        rw [(hnQ s hs).2, map_mul, MvPowerSeries.coeff_mul]
        refine Submodule.sum_mem _ fun x _ => ?_
        exact Submodule.smul_mem _ (⟨_, hEq _ (R''.pow_mem (hAR hh_in) _) x.1⟩ : R'')
          ((hM _).2 (hst s (by rw [hIS]; exact Submodule.subset_span hs) x.2))
      have hc := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IntegralClosureEqExtendedContraction.coeff_mem_of_expansion_evalAt_coeff_mem R'' _ yy.ib yy.prod.β q he G G⁻¹ hι hβq hGG hGi
        hβR _ hcoef d
      rw [MvPolynomial.coeff_map] at hc
      exact (hM _).1 hc

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallRepresentatives.RestrictedVariables.ContractionDescent.chartGeneration (hP : UniformizerPowMemIdeal.{u}) : ChartIntegralClosureGenerators.{u} := chartGeneration_of_powerCondition hP

end BallRepresentatives.RestrictedVariables.ContractionDescent

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

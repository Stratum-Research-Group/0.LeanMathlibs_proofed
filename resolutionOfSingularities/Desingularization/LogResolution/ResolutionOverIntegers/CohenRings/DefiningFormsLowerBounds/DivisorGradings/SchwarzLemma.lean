import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SchwarzLemmaFormulation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.SchwarzLemmaOnRadiusBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ValuationSubalgebraCenter
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EvaluationAtCenter
universe u

theorem schwarzLemmaOnChart (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : SchwarzLemmaOnChart Λ p κ red s t φ := by
  intro _ K _ _ O _ _ _ V π U fI c P j τ₀ J f a q γ _hUF hVar hP hGG hfa hfI hq hγ
  have hCy : UntiltFieldIsValued V := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V
  intro r hr0 hr1 ε hε
  have hL := hP.2.1
  have hd : IsDistinguished V (j (c.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished V c.n c.S c.C j τ₀ hL
  by_cases hneg : γ * r - ε < 0
  · refine ⟨P, ⟨c, j, j, τ₀, τ₀, hP, hP, ⟨0, by simp, fun s => by simp⟩, ?_⟩,
      lt_of_lt_of_le hneg (untiltIdealNorm_nonneg U fI P)⟩
    rw [if_pos rfl, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.distance_self V c.C j hd]
    exact hr0
  · push_neg at hneg
    set σ : NNReal := ⟨γ * r - ε, hneg⟩ with hσ
    obtain ⟨h, hΦ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.formalExpansionEquationIsDistinguishedSeries V c.C j τ₀ J hL hGG
    set g := J f - algebraMap (WittVector p O) (MvPowerSeries (Fin c.n) (WittVector p O)) q * J (c.C.definingEquation p) with hgdef
    have hg0 : MvPowerSeries.constantCoeff g = 0 := by
      rw [hgdef, map_sub, map_mul, SchwarzLemmaLinearPart.constantCoeff_algebraMap, hGG.1, hGG.1, hq, sub_self]
    have hπ : V.v (∏ i, τ₀ i ^ c.C.α i) < 1 := hL.2.2
    have hlin := ((Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.schwarzLemmaLinearTerm V c.n) _ h g hπ hg0).2 r σ hr0 hr1.le
    have hex : ∃ (ε' : Fin c.n → O) (ψ : MvPowerSeries (Fin c.n) (WittVector p O) →ₐ[WittVector p O] WittVector p O),
        IsOpenUnitBallPoint V ε' ψ ∧ ballRadius V ε' < r ∧ σ < untiltNorm V (ψ (distinguishedPowerSeries (∏ i, τ₀ i ^ c.C.α i) h)) (ψ g) := by
      by_contra hne
      push_neg at hne
      have h3 := hlin (fun ε' ψ hb hr => hne ε' ψ hb hr)
      rw [← hΦ, hGG.1] at h3
      have h1 : γ * (r : ℝ) ≤ (linearPartNorm V (j (c.C.definingEquation p)) g : ℝ) * r := mul_le_mul_of_nonneg_right hγ r.2
      have h2 : ((linearPartNorm V (j (c.C.definingEquation p)) g * r : NNReal) : ℝ) ≤ (σ : ℝ) := by exact_mod_cast h3
      rw [NNReal.coe_mul] at h2
      have h4 : (σ : ℝ) = γ * r - ε := rfl
      linarith
    obtain ⟨ε', ψ, hb, hrad, hsψ⟩ := hex
    obtain ⟨hL', hdV⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ballPointIsLiftWithDistEqRadius V c.n c.S c.C j τ₀ J ε' ψ hL hGG hb
    have hN := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.near_comp_of_isBallPoint V hGG hb
    set j' := ψ.toRingHom.comp J with hj'
    have hd' : IsDistinguished V (j' (c.C.definingEquation p)) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished V c.n c.S c.C j' τ₀ hL'
    obtain ⟨Q, -, hQL, hcen, hQv, -⟩ :=
      exists_untiltPoint_isChartLift_of_lift (t := t) hCy c hL' hd' (untiltFieldNorm_residueOfChart_lt_one_of_hasSameCenter hCy hP (hasSameCenter_of_near hN hd') hd')
    set Rm := localizationAt c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.openUnitBallIdeal hCy hd' c.A (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.ChartResidue.residueOfChart V c j')) with hRm
    have hspec : Rm ∈ spec c.A := ⟨_, inferInstance, rfl⟩
    have hfRm : ((a : c.A) : K) ∈ fI Rm := by
      rw [hfI Rm hspec]
      exact Submodule.subset_span rfl
    have hmem : Q.seminorm ((a : c.A) : K) ∈ {x | ∃ R ∈ U, IsCenter Q R ∧ ∃ g ∈ fI R, x = Q.seminorm g} :=
      ⟨Rm, c.sub hspec, hcen, _, hfRm, rfl⟩
    have hbdd : BddAbove {x | ∃ R ∈ U, IsCenter Q R ∧ ∃ g ∈ fI R, x = Q.seminorm g} := by
      refine ⟨1, ?_⟩
      rintro x ⟨R, hR, hc, g', hg', rfl⟩
      obtain rfl := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra.isCenter_unique hCy hVar Q hR (c.sub hspec) hc hcen
      rw [hfI _ hspec] at hg'
      obtain ⟨b, hb'⟩ := Submodule.mem_span_singleton.1 hg'
      have hgR : g' ∈ Rm := by
        rw [← hb', Subalgebra.smul_def]
        exact Subalgebra.mul_mem _ b.2 (le_localizationAt _ _ a.2)
      exact (hc.2 g' hgR).1
    refine ⟨Q, ⟨c, j, j', τ₀, τ₀, hP, hQL, hN, ?_⟩, ?_⟩
    · rw [if_pos rfl, hdV]
      exact hrad
    · unfold untiltIdealNorm
      refine lt_of_lt_of_le ?_ (le_csSup hbdd hmem)
      rw [hQv a f hfa.symm]
      have e1 : ψ (distinguishedPowerSeries (∏ i, τ₀ i ^ c.C.α i) h) = j' (c.C.definingEquation p) := by
        rw [← hΦ]
        rfl
      have e2 : untiltNorm V (j' (c.C.definingEquation p)) (ψ g) = untiltNorm V (j' (c.C.definingEquation p)) (j' f) := by
        apply (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd').2.2.2.2.2.2.1
        rw [hgdef, map_sub, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
        have : ψ (J f) - q * ψ (J (c.C.definingEquation p)) - j' f = -(q * j' (c.C.definingEquation p)) := by
          show ψ (J f) - q * ψ (J (c.C.definingEquation p)) - ψ (J f) = -(q * ψ (J (c.C.definingEquation p)))
          ring
        rw [this]
        exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
      rw [e1, e2] at hsψ
      have h5 : (σ : ℝ) < (untiltNorm V (j' (c.C.definingEquation p)) (j' f) : ℝ) := by exact_mod_cast hsψ
      have h4 : (σ : ℝ) = γ * r - ε := rfl
      linarith

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound

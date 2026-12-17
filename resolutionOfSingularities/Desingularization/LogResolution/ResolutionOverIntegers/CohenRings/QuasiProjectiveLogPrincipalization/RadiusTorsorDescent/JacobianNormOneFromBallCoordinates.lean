import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianConditionOfPrincipalBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianTowerChartEstimates
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (LiesOver frameBoundaryIdeal IsSncInvariantOpen)
universe u

section
variable {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ}
  {t : Fin m → Λ} {φ : Λ →+* Λ}

set_option maxHeartbeats 800000 in
theorem untiltNorm_jacobian_eq_one_of_ballCoordinates (hAC : MonicPolynomialsHaveRoots Vp) (hB : FrobeniusLiftBase Λ p κ red s t φ) (hRk : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDimAddPDegreeEq Λ) {j : ℕ}
    (F : EquivariantBoundaryVariety Λ K j) (h5 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BallCoordinatesExistWithDistinguishedRelation Vp t F) (U : PointSpace Λ K) (hU : IsSncInvariantOpen F U) (c' c'' : ZariskiChart p (frameBoundaryIdeal F) U)
    (h : c'.n = c''.n) (M : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c'.C c''.C) (D : c''.S) (hA : c'.A ≤ c''.A)
    (hMc : ∀ (a : K) (ha : a ∈ c'.A) (ha' : a ∈ c''.A) (s : c'.S), Ideal.Quotient.mk _ s = c'.fch.ι ⟨a, ha⟩ →
      Ideal.Quotient.mk _ (M.Φ s) = c''.fch.ι ⟨a, ha'⟩) (hD : IsJacobianElement Vp c' c'' h M D)
    (P : UntiltPoint Vp Λ K t) (hP : P ∈ boundaryPoints (Vp := Vp) (t := t) F U) (j'' : c''.S →+* WittVector p O)
    (τ'' : Fin c''.n → O) (hj : IsChartLift c'' (AlgHom.id Λ K) P j'' τ'') :
    (untiltNorm Vp (j'' (c''.C.definingEquation p)) (j'' D) : ℝ) = 1 := by
  classical
  have hFN : FiniteNormalization Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB
  have hBs : ChartAxioms Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB
  have hV : VarietyProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB
  have hM : ModelProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN
  have hPt : ValuativePointProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB
  have hN : NormalizedBlowupProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hB hFN
  have hCy : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  have hJa := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.JacobianNorm.isJacobianNormAt_untiltNorm_of_isChartLift Vp F c' c'' h M D hA hMc hD P j'' τ'' hj
  obtain ⟨⟨U0, hU0m, hUU0⟩, -, -, -⟩ := id hU
  have hvar := hM.var hU0m
  obtain ⟨⟨-, -, ⟨R₀, hR₀U, hc⟩, hlt⟩, -⟩ := id hP
  have hUv : IsNormalVariety U := hV.openVar K U U0 hvar.1 hUU0 ⟨R₀, hR₀U⟩
  have hWo : IsOpenSubspace U (normalizedBlowup U unitIdeal) := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.SimplicialReduction.normalizedBlowup_unitIdeal hN hBs hUv]; exact ⟨subset_rfl, hUU0.2⟩
  obtain ⟨R, hRc, hcR⟩ := hPt.cen_ex (w := UntiltPointSubalgebra.toLocalSeminorm hCy P) (A := c''.A) (fun a ha => (hj.1 a ha).1)
    (fun a ha => (hj.1 a ha).2)
  have hRU : R ∈ U := c''.sub hRc
  have e0 : R = R₀ := hPt.cen_uniq hUv hRU hR₀U hcR hc
  subst e0
  have h1 : (1 : K) ∉ pullback F.X F.π R := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.JacobianElements.one_not_mem_pullback_of_isCenter F hM hU0m P hlt (hUU0.1 hRU) hcR
  have hp0 : (p : K) ≠ 0 := by
    rw [← map_natCast (algebraMap Λ K)]
    exact fun h0 => hB.p_ne_zero ((FaithfulSMul.algebraMap_injective Λ K) (h0.trans (map_zero _).symm))
  have hδ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p R c''.n := hRk p κ red e m s t φ hB K hp0 (frameBoundaryIdeal F) U c'' R hRc (by exact h1)
  have hone : ∀ Q : UntiltPoint Vp Λ K t, (∃ R1 ∈ U, IsCenter Q R1) → untiltIdealNorm U unitIdeal Q = 1 := by
    rintro Q ⟨R1, hR1, hc1⟩
    have hQ1 : Q.seminorm 1 = 1 := (UntiltPointSubalgebra.toLocalSeminorm hCy Q).one
    have hbdd : BddAbove {r | ∃ R2 ∈ U, IsCenter Q R2 ∧ ∃ f ∈ (unitIdeal : IdealSheaf Λ K) R2, r = Q.seminorm f} :=
      ⟨1, by rintro r ⟨R2, -, hc2, f, hf, rfl⟩; exact (hc2.2 f hf).1⟩
    apply le_antisymm
    · exact csSup_le ⟨Q.seminorm 1, R1, hR1, hc1, 1, R1.one_mem, rfl⟩ fun r ⟨R2, _, hc2, f, hf, hr⟩ => hr ▸ (hc2.2 f hf).1
    · have := le_csSup hbdd ⟨R1, hR1, hc1, 1, R1.one_mem, rfl⟩
      rw [hQ1] at this
      exact this
  have hball : ∀ Q, InBall (p := p) (π := frameBoundaryIdeal F) (U := U) (AlgHom.id Λ K) P Q (1 : ℝ).toNNReal true →
      untiltIdealNorm U unitIdeal Q = untiltIdealNorm U unitIdeal P := by
    rintro Q ⟨c, jP, jQ, τP, τQ, -, hQl, -⟩
    obtain ⟨R1, hR1c, hcR1⟩ := hPt.cen_ex (w := UntiltPointSubalgebra.toLocalSeminorm hCy Q) (A := c.A) (fun a ha => (hQl.1 a ha).1)
      (fun a ha => (hQl.1 a ha).2)
    rw [hone Q ⟨R1, c.sub hR1c, hcR1⟩, hone P ⟨R, hRU, hcR⟩]
  have hcl := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.JacobianDeterminant.pow_le_of_isJacobianNormAt_of_dimAddPDegreeEq_le Vp t F hB hM hRk h5 hAC U U unitIdeal hU hU (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.SimplicialReduction.isCoherentIdeal_unitIdeal U) hWo P hP 1 one_pos le_rfl hball c''.n
    ⟨R, hRU, hcR, c''.n, le_rfl, hδ⟩ _ hJa
  rw [one_pow] at hcl
  exact le_antisymm (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.JacobianElements.untiltNorm_le_one Vp _ _) hcl

end

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem jacobianNormEqOneOfBaseGerm_of_ballCoordinates (hRk : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDimAddPDegreeEq Λ)
    (h5 : FrobeniusLiftBase Λ p κ red s t φ → ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p]
      [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K) (T : CubeTower B.F), BaseGermAxioms V t B T →
      IsGoodPerfectValuation Λ p κ t V B → IsAdmissibleBase Λ p t B → ∀ i, ∀ (_ : FaithfulSMul Λ (T.Kf i)), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BallCoordinatesExistWithDistinguishedRelation V t (T.X' i).F) :
    JacobianNormEqOneOfBaseGerm Λ p κ red s t φ := by
  intro hB K _ _ _ O _ _ _ V B T hG hGood hOK i hF hAC U P hP hU c' c'' h M D j'' τ'' hA hMc hD hj
  exact untiltNorm_jacobian_eq_one_of_ballCoordinates V hAC hB hRk _ (h5 hB K O V B T hG hGood hOK i hF) U hU c' c'' h M D hA hMc hD P hP j'' τ'' hj

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization

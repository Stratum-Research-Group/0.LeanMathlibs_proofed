import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianNormBounds
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.UntiltPointsOverBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianTowerChartEstimates
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization (IsJacobianElement)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (LiesOver frameBoundaryIdeal IsSncInvariantOpen)
universe u

namespace JacobianNorm
section
variable {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ}
  {t : Fin m → Λ} {φ : Λ →+* Λ}

set_option maxHeartbeats 1600000 in
theorem exists_boundaryGenerator_pow_le_norm_jacobian (hAC : MonicPolynomialsHaveRoots Vp) (hB : FrobeniusLiftBase Λ p κ red s t φ) (hRk : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDimAddPDegreeEq Λ) {j : ℕ}
    (F : EquivariantBoundaryVariety Λ K j) (h5 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BallCoordinatesExistWithDistinguishedRelation Vp t F) {V W : PointSpace Λ K} (hVs : IsSncInvariantOpen F V) (hWs : IsSncInvariantOpen F W)
    (hWV : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.LiesOver W V) (c : ZariskiChart p (frameBoundaryIdeal F) V) (c' : ZariskiChart p (frameBoundaryIdeal F) W) (h : c.n = c'.n)
    (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c'.C) (D : c'.S) (R' : Subalgebra Λ K) (hR'W : R' ∈ W) (hR'c : R' ∈ spec c'.A)
    (hR'Z : (1 : K) ∉ frameBoundaryIdeal F R') (hA : c.A ≤ c'.A)
    (hσ : ∀ (a : K) (ha : a ∈ c.A) (ha' : a ∈ c'.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι ⟨a, ha⟩ →
      Ideal.Quotient.mk _ (L.Φ s) = c'.fch.ι ⟨a, ha'⟩) (hJ : IsJacobianElement Vp c c' h L D) :
    ∃ N : ℕ, ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F W, IsCenter P R' → ∀ (j' : c'.S →+* WittVector p O) (τ' : Fin c'.n → O),
      IsChartLift c' (AlgHom.id Λ K) P j' τ' →
      0 < P.seminorm (((∏ i, c'.xA i ^ c'.C.α i : c'.A) : K) ^ N) ∧
      P.seminorm (((∏ i, c'.xA i ^ c'.C.α i : c'.A) : K) ^ N) ≤ (untiltNorm Vp (j' (c'.C.definingEquation p)) (j' D) : ℝ) := by
  classical
  have hFN : FiniteNormalization Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hB
  have hBs : ChartAxioms Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB
  have hV : VarietyProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB
  have hM : ModelProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN
  have hPt : ValuativePointProperties Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB
  have hCy : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  obtain ⟨I, hIdl, hCo, hWo⟩ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.NormalizedBlowupOpenSubspace.exists_isOpenSubspace_normalizedBlowup hBs hV hM F hVs hWs hWV
  obtain ⟨R₀, hR₀V, hdom⟩ := hWV R' hR'W
  obtain ⟨⟨Wt, hWtm, hVWt⟩, -, -, -⟩ := id hVs
  have hvarWt := hM.var hWtm
  have hVv : IsNormalVariety V := hV.openVar K V Wt hvarWt.1 hVWt ⟨R₀, hR₀V⟩
  have hπV : IsCoherentIdeal V (pullback F.X F.π) := fun A2 hA2 hAV => hvarWt.2.2.2.1.1 A2 hA2 (hAV.trans hVWt.1)
  obtain ⟨A, hAc, hR₀A, hAV⟩ := hVWt.2 R₀ hR₀V
  obtain ⟨T, hTf, hTA, ⟨t1, ht1T, -⟩, hTπ⟩ := hπV A hAc hAV
  obtain ⟨S, -, -, -, hSI⟩ := hIdl A hAc hAV
  have hAR₀ : A ≤ R₀ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.le_of_mem_spec hR₀A
  have hTR₀ : T ⊆ R₀ := fun x hx => hAR₀ (hTA hx)
  have hπR₀ : pullback F.X F.π R₀ = spanIn R₀ T := hTπ R₀ hR₀A
  have hIR₀ : I R₀ = spanIn R₀ S := hSI R₀ hR₀A
  have hsub : ∀ R ∈ V, I R ⊆ R := fun R hR f hf => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.mem_of_mem_coherentIdeal_of_chartCover hVWt.2 hIdl hR hf
  have hex : ∀ x ∈ T, ∃ n : ℕ, x ^ n ∈ spanIn R₀ S := by
    intro x hx
    have hxπ : x ∈ frameBoundaryIdeal F R₀ := by
      change x ∈ pullback F.X F.π R₀; rw [hπR₀]; exact Submodule.subset_span hx
    obtain ⟨-, n, hn⟩ := hCo R₀ hR₀V hxπ
    rw [hIR₀, spanIn_idem] at hn
    exact ⟨n, hn⟩
  choose! nf hnf using hex
  set M := hTf.toFinset.sup nf with hMdef
  have hTM : ∀ x ∈ T, x ^ M ∈ I R₀ := by
    intro x hx
    rw [hIR₀]
    exact pow_mem_spanIn_of_le (hTR₀ hx) (Finset.le_sup (f := nf) (hTf.mem_toFinset.2 hx)) (hnf x hx)
  have hp0 : (p : K) ≠ 0 := by
    rw [← map_natCast (algebraMap Λ K)]
    exact fun h0 => hB.p_ne_zero ((FaithfulSMul.algebraMap_injective Λ K) (h0.trans (map_zero _).symm))
  have hδ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p R' c'.n := hRk p κ red e m s t φ hB K hp0 (frameBoundaryIdeal F) W c' R' hR'c hR'Z
  refine ⟨(M + 1) * c'.n, fun P hP hc j' τ' hj => ?_⟩
  set g' : K := ((∏ i, c'.xA i ^ c'.C.α i : c'.A) : K) with hg'
  have hc₀ : IsCenter P R₀ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealValueSet.isCenter_of_dominates hc hdom
  let w := UntiltPointSubalgebra.toLocalSeminorm hCy P
  obtain ⟨⟨W1, hW1m, hWW1⟩, -, -, -⟩ := id hWs
  have hvarW1 := hM.var hW1m
  have hWv : IsNormalVariety W := hV.openVar K W W1 hvarW1.1 hWW1 ⟨R', hR'W⟩
  have hg'R : g' ∈ R' := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.le_of_mem_spec hR'c (Subtype.property _)
  obtain ⟨⟨hPX, hP1, -, -⟩, -⟩ := id hP
  have hpi : pullback F.X F.π R' = spanIn R' {g'} := c'.pi R' hR'c
  have hg'π : g' ∈ pullback F.X F.π R' := by rw [hpi]; exact Submodule.subset_span rfl
  have ha1 : P.seminorm g' < 1 := (hc.2 g' hg'R).2.2 fun hu => hR'Z (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.one_mem_spanIn_of_isUnitIn hg'π hu)
  have hIW : IsCoherentIdeal W1 (pullback F.X F.π) := hvarW1.2.2.2.1.1
  have hIV : IsCoherentIdeal W (pullback F.X F.π) := fun A2 hA2 hAV => hIW A2 hA2 (hAV.trans hWW1.1)
  have hCo' : IsCosupportedIn W (pullback F.X F.π) (pullback F.X F.π) := by
    intro R₂ hR₂ f hf
    exact ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BallChartLift.mem_of_mem_coherentIdeal_of_chartCover hWW1.2 hIV hR₂ hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  have hwV : w ∈ F.tube W := ⟨hPX, hP1, R', hR'W, hc⟩
  have hwX : w ∈ F.tube F.X := by rw [← hvarW1.2.2.2.2.1]; exact ⟨hPX, hP1, R', hWW1.1 hR'W, hc⟩
  have hpos0 := hM.pos hW1m hWW1 hIV hCo' hwV
  have ha0 : 0 < P.seminorm g' := by
    rcases (w.nonneg g').lt_or_eq with h' | h'
    · exact h'
    exfalso
    obtain ⟨R₃, -, huniq⟩ := hM.centre hW1m hwX
    have hle : idealNorm W (pullback F.X F.π) w ≤ 0 := by
      refine csSup_le ⟨w.v 0, R', hR'W, hc, 0, zero_mem _, rfl⟩ ?_
      rintro r ⟨R₁, hR₁, hc₁, f, hf, rfl⟩
      have e' : R₁ = R' := (huniq R₁ ⟨hWW1.1 hR₁, hc₁⟩).trans (huniq R' ⟨hWW1.1 hR'W, hc⟩).symm
      subst e'
      rw [hpi] at hf
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf
      rw [show r • g' = (r : K) * g' from rfl, w.mul _ (hc.1 r.2) _ (hc.1 hg'R), ← h', mul_zero]
    linarith
  obtain ⟨⟨g, hg, eW⟩, -⟩ := hPt.norm (W := W) (J := pullback F.X F.π) (w := w) (T := {g'}) hWv hR'W hc
    (Set.finite_singleton _) (Set.singleton_nonempty _) (Set.singleton_subset_iff.mpr hg'R) hpi
  rw [Set.mem_singleton_iff.mp hg] at eW
  obtain ⟨⟨t₀, ht₀, eV⟩, -⟩ := hPt.norm (W := V) (J := pullback F.X F.π) (w := w) (T := T) hVv hR₀V hc₀ hTf
    ⟨t1, ht1T⟩ hTR₀ hπR₀
  have hOvV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver V F.X := fun R hR => hvarWt.2.2.1.1 R (hVWt.1 hR)
  have hOvW : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver W F.X := fun R hR => hvarW1.2.2.1.1 R (hWW1.1 hR)
  have e1 : idealNorm V (pullback F.X F.π) w = idealNorm F.X F.π w := hPt.norm_pull F.var hVv hOvV F.idl ⟨R₀, hR₀V, hc₀⟩
  have e2 : idealNorm W (pullback F.X F.π) w = idealNorm F.X F.π w := hPt.norm_pull F.var hWv hOvW F.idl ⟨R', hR'W, hc⟩
  have hat : P.seminorm t₀ = P.seminorm g' := by
    have : w.v t₀ = w.v g' := by rw [← eV, ← eW, e1, e2]
    exact this
  set a := P.seminorm g' with ha
  have hIa : a ^ M ≤ untiltIdealNorm V I P := by
    have hv : P.seminorm (t₀ ^ M) = a ^ M := by
      rw [← hat]; exact toFun_pow w (hc₀.1 (hTR₀ ht₀)) M
    rw [← hv]
    exact seminorm_le_untiltIdealNorm hsub hR₀V hc₀ (hTM t₀ ht₀)
  have haM : 0 < a ^ M := pow_pos ha0 M
  have hr0 : 0 < a ^ (M + 1) := pow_pos ha0 _
  have hr1 : a ^ (M + 1) ≤ 1 := pow_le_one₀ ha0.le ha1.le
  have hrI : a ^ (M + 1) < untiltIdealNorm V I P := by
    have : a ^ (M + 1) < a ^ M := by
      rw [pow_succ]; exact mul_lt_of_lt_one_right haM ha1
    exact this.trans_le hIa
  have hball : ∀ Q, InBall (p := p) (π := frameBoundaryIdeal F) (U := V) (AlgHom.id Λ K) P Q (a ^ (M + 1)).toNNReal true →
      untiltIdealNorm V I Q = untiltIdealNorm V I P := fun Q hQ =>
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UnitBallSubalgebra.idealNormConstantOnBall Vp t F hAC V I hVs hIdl P _ hr1 hrI Q hQ
  have hJa := isJacobianNormAt_untiltNorm_of_isChartLift Vp F c c' h L D hA hσ hJ P j' τ' hj
  have hcl := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.JacobianDeterminant.pow_le_of_isJacobianNormAt_of_dimAddPDegreeEq_le Vp t F hB hM hRk h5 hAC V W I hVs hWs hIdl hWo P hP (a ^ (M + 1)) hr0 hr1 hball c'.n
    ⟨R', hR'W, hc, c'.n, le_rfl, hδ⟩ _ hJa
  have hvN : P.seminorm (g' ^ ((M + 1) * c'.n)) = (a ^ (M + 1)) ^ c'.n := by
    rw [← pow_mul]; exact toFun_pow w (hc.1 hg'R) _
  rw [hvN]
  exact ⟨pow_pos hr0 _, hcl⟩

end
end JacobianNorm
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion

import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.HomogeneousComponentBounds.TwistedSumNormOfTiltFrame
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.IntegralityAtCenters
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ChartGluing.HomogeneousDenominator
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.HomogeneousComponentNorm
namespace IntegralClosureIdealNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (boundaryTube)
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem idealNorm_integralClosureIdeal {W : PointSpace k K} (hW : IsNormalVariety W) {J : IdealSheaf k K} (hJ : IsCoherentIdeal W J) (w : LocalSeminorm k K) :
    idealNorm W (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.integralClosureIdeal J) w = idealNorm W J w := by
  have hB := FrobeniusLiftBase.BlowupFoundations.chartAxioms k
  have hVar := FrobeniusLiftBase.BlowupFoundations.varietyProperties k
  have hI := FrobeniusLiftBase.BlowupFoundations.idealSheafProperties k
  have hC := FrobeniusLiftBase.BlowupFoundations.integralClosureProperties k
  have hWo : IsOpenSubspace W W := ⟨le_rfl, fun R hR => hVar.pt hW hR⟩
  have hJR : ∀ R ∈ W, J R ⊆ R := fun R hR => (hI.at_pt hWo hJ hR).1
  have hsubI : ∀ R ∈ W, J R ⊆ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.integralClosureIdeal J R := fun R _ f hf =>
    (hC.span (R := R) (I := J R)).2.2.1 (Submodule.subset_span hf)
  have hiclR : ∀ R ∈ W, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.integralClosureIdeal J R ⊆ R := by
    intro R hR f hf
    obtain ⟨A, hA, hRA, -⟩ := hVar.pt hW hR
    have hN := (hB.pt ⟨A, hA, hRA⟩).2.1
    exact ((hC.sub hN (hJR R hR)) hf).1
  unfold idealNorm
  set S := {t | ∃ R ∈ W, w.IsCentredAt R ∧ ∃ f ∈ J R, t = w.v f} with hS
  set S' := {t | ∃ R ∈ W, w.IsCentredAt R ∧ ∃ f ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.integralClosureIdeal J R, t = w.v f} with hS'
  by_cases hne : ∃ R ∈ W, w.IsCentredAt R
  · obtain ⟨R₀, hR₀, hc₀⟩ := hne
    have h0 : (0 : K) ∈ J R₀ := by
      obtain ⟨T, -, -, hT⟩ := (hI.at_pt hWo hJ hR₀).2.2
      rw [hT]; exact (Submodule.span R₀ T).zero_mem
    have hSne : S.Nonempty := ⟨_, R₀, hR₀, hc₀, 0, h0, rfl⟩
    have hbdd : BddAbove S := ⟨1, by
      rintro t ⟨R, hR, hc, f, hf, rfl⟩; exact (hc.2 f (hJR R hR hf)).1⟩
    have hbdd' : BddAbove S' := ⟨1, by
      rintro t ⟨R, hR, hc, f, hf, rfl⟩; exact (hc.2 f (hiclR R hR hf)).1⟩
    have hM0 : 0 ≤ sSup S := Real.sSup_nonneg (by rintro t ⟨R, -, -, f, -, rfl⟩; exact w.nonneg f)
    apply le_antisymm
    · refine csSup_le ⟨_, R₀, hR₀, hc₀, 0, hsubI R₀ hR₀ h0, rfl⟩ ?_
      rintro t ⟨R, hR, hc, f, hf, rfl⟩
      exact hC.norm hc (fun g hg => hc.1 (hJR R hR hg)) (hc.1 (hiclR R hR hf)) hf hM0
        (fun g hg => le_csSup hbdd ⟨R, hR, hc, g, hg, rfl⟩)
    · exact csSup_le_csSup hbdd' hSne (by
        rintro t ⟨R, hR, hc, f, hf, rfl⟩; exact ⟨R, hR, hc, f, hsubI R hR hf, rfl⟩)
  · have e1 : S = ∅ := Set.eq_empty_of_forall_notMem (by
      rintro t ⟨R, hR, hc, -⟩; exact hne ⟨R, hR, hc⟩)
    have e2 : S' = ∅ := Set.eq_empty_of_forall_notMem (by
      rintro t ⟨R, hR, hc, -⟩; exact hne ⟨R, hR, hc⟩)
    rw [e1, e2]

theorem isCosupportedIn_integralClosureIdeal {W : PointSpace k K} {J π : IdealSheaf k K} (h : IsCosupportedIn W J π) : IsCosupportedIn W (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.integralClosureIdeal J) π := by
  have hC := FrobeniusLiftBase.BlowupFoundations.integralClosureProperties k
  intro R hR f hf
  obtain ⟨hfR, n, hn⟩ := h R hR hf
  refine ⟨hfR, n, ?_⟩
  have hsub : spanIn R (J R) ⊆ spanIn R (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.integralClosureIdeal J R) := by
    change Submodule.span R (J R) ≤ Submodule.span R (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.integralClosureIdeal J R)
    rw [Submodule.span_le]
    intro g hg
    exact Submodule.subset_span ((hC.span (R := R) (I := J R)).2.2.1 (Submodule.subset_span hg))
  exact hsub hn

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
theorem fractionNorm_add_le_max (z w : FractionRing O) : fractionNorm Vp (z + w) ≤ max (fractionNorm Vp z) (fractionNorm Vp w) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.fractionNorm_add_le_max Vp z w

theorem fractionNorm_one : fractionNorm Vp (1 : FractionRing O) = 1 := by
  have := NormFunctionTransfer.fractionNorm_algebraMap Vp 1
  rw [map_one, map_one] at this
  exact this

theorem fractionNorm_neg (z : FractionRing O) : fractionNorm Vp (-z) = fractionNorm Vp z := by
  rw [show -z = algebraMap O (FractionRing O) (-1) * z by simp, NormFunctionTransfer.fractionNorm_mul, NormFunctionTransfer.fractionNorm_algebraMap,
    Valuation.map_neg, Valuation.map_one, one_mul]

theorem fractionNorm_eq_one_of_sub_one_lt_one {z : FractionRing O} (hz : fractionNorm Vp (z - 1) < 1) : fractionNorm Vp z = 1 := by
  have h1 : fractionNorm Vp z ≤ 1 := by
    have e : z = (z - 1) + 1 := by ring
    rw [e]; exact (fractionNorm_add_le_max _ _).trans (max_le hz.le fractionNorm_one.le)
  refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
  have e : (1 : FractionRing O) = -(z - 1) + z := by ring
  have := fractionNorm_add_le_max (Vp := Vp) (-(z - 1)) z
  rw [← e, fractionNorm_one, fractionNorm_neg] at this
  exact absurd (lt_of_le_of_lt this (max_lt hz hlt)) (lt_irrefl 1)

theorem exists_unit_algebraMap_eq_of_fractionNorm_sub_one_lt_one (Vp : PerfectCompleteValuation p O) (θ : (FractionRing O)ˣ) (hθ : fractionNorm Vp ((θ : FractionRing O) - 1) < 1) :
    ∃ g : Oˣ, algebraMap O (FractionRing O) (g : O) = θ := by
  have : IsDomain O := ExistsTiltPointOfTubePoint.isDomain Vp
  have h1 : fractionNorm Vp (θ : FractionRing O) = 1 := fractionNorm_eq_one_of_sub_one_lt_one hθ
  have h2 : fractionNorm Vp ((θ⁻¹ : (FractionRing O)ˣ) : FractionRing O) = 1 := by
    have e := NormFunctionTransfer.fractionNorm_mul Vp ((θ⁻¹ : (FractionRing O)ˣ) : FractionRing O) (θ : FractionRing O)
    rw [Units.inv_mul, h1, mul_one, fractionNorm_one] at e
    exact e.symm
  obtain ⟨o, ho⟩ := TiltIntegrality.exists_eq_algebraMap_of_fractionNorm_le_one Vp _ h1.le
  obtain ⟨o', ho'⟩ := TiltIntegrality.exists_eq_algebraMap_of_fractionNorm_le_one Vp _ h2.le
  have hoo : o * o' = 1 := by
    apply IsFractionRing.injective O (FractionRing O)
    rw [map_mul, map_one]
    first | rw [← ho, ← ho', Units.mul_inv] | rw [ho, ho', Units.mul_inv]
  exact ⟨Units.mkOfMulEqOne o o' hoo, by first | exact ho.symm | exact ho⟩

theorem algebraMap_prod_zpow_eq {n : ℕ} (θ : Fin n → (FractionRing O)ˣ) (gg : Fin n → Oˣ)
    (hgg : ∀ k, algebraMap O (FractionRing O) (gg k : O) = θ k) (u : Fin n → ℤ) :
    algebraMap O (FractionRing O) ((∏ k, gg k ^ u k : Oˣ) : O) = ((∏ k, θ k ^ u k : (FractionRing O)ˣ) : FractionRing O) := by
  have h1 : ∀ k, Units.map (algebraMap O (FractionRing O)).toMonoidHom (gg k) = θ k := fun k => Units.ext (hgg k)
  have e : (∏ k, θ k ^ u k : (FractionRing O)ˣ) =
      Units.map (algebraMap O (FractionRing O)).toMonoidHom (∏ k, gg k ^ u k) := by
    simp only [map_prod, map_zpow, h1]
  rw [e]; rfl

variable {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb]
theorem residueMap_mul (τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb Kb) {x y : Kb} (hx : x ∈ τ.R) (hy : y ∈ τ.R) (hxy : x * y ∈ τ.R) :
    τ.η ⟨x * y, hxy⟩ = τ.η ⟨x, hx⟩ * τ.η ⟨y, hy⟩ := by
  rw [← map_mul]; rfl

theorem exists_residueMap_eq_mul_of_mem_localizationAt [FaithfulSMul kb Kb] {n : ℕ} (G : TorusGrading kb Kb n) {A : Subalgebra kb Kb} (hA : G.IsHomogeneous A) {q : Ideal A} (hq : q.IsPrime)
    (τ τ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb Kb) (hτ : localizationAt A q ≤ τ.R) (hτ' : A ≤ τ'.R) (χ : (Fin n → ℤ) → FractionRing O)
    (hχ : ∀ l m, χ (l + m) = χ l * χ m) (hχ0 : ∀ l, χ l ≠ 0)
    (htw : ∀ (l : Fin n → ℤ) (x : Kb) (hx : x ∈ A), x ∈ G.pc l →
      τ'.η ⟨x, hτ' hx⟩ = χ l * τ.η ⟨x, hτ (HomogeneousIdealNorm.le_localizationAt A q hx)⟩)
    (u : Fin n → ℤ) (x : Kb) (hx : x ∈ localizationAt A q) (hxu : x ∈ G.pc u) :
    ∃ hx' : x ∈ τ'.R, τ'.η ⟨x, hx'⟩ = χ u * τ.η ⟨x, hτ hx⟩ := by
  have : IsDomain O := ExistsTiltPointOfTubePoint.isDomain Vp
  obtain ⟨b, w, hbw, hbq, hxb⟩ := Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates.HomogeneousCommonDenominator.exists_homogeneous_denominator G A hA q hq hxu hx
  have hU := Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates.HomogeneousCommonDenominator.isUnitIn_localizationAt_of_not_mem A q hbq
  have hb0 : τ.η ⟨b, hτ hU.1⟩ ≠ 0 := fun h0 => ((τ.ker ⟨b, hτ hU.1⟩).1 h0) ⟨hτ hU.1, hU.2.1, hτ hU.2.2⟩
  have e2 := htw w b b.2 hbw
  have hne : τ'.η ⟨b, hτ' b.2⟩ ≠ 0 := by rw [e2]; exact mul_ne_zero (hχ0 w) hb0
  have hU' : IsUnitIn τ'.R (b : Kb) := by
    by_contra h; exact hne ((τ'.ker ⟨b, hτ' b.2⟩).2 h)
  have hx' : x ∈ τ'.R := by
    have := τ'.R.mul_mem (hτ' hxb) hU'.2.2
    rwa [mul_assoc, mul_inv_cancel₀ hU.2.1, mul_one] at this
  refine ⟨hx', mul_right_cancel₀ hne ?_⟩
  have e1 := htw (u + w) (x * b) hxb (G.mul u w x b hxu hbw)
  rw [residueMap_mul τ' hx' (hτ' b.2), residueMap_mul τ (hτ hx) (hτ hU.1), hχ] at e1
  rw [e1, e2]; ring

theorem exists_twisted_tiltPoint_residueMap_eq_mul (Vp : PerfectCompleteValuation p O) {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {n : ℕ} (Gb : TorusGrading kb Kb n)
    (D : DoubleChart p Λ K kb Kb) (𝒢 : ChartDistance.GradedChart (p := p) D.C n)
    (hGb2 : ∀ g (x : D.Rb), (x : Kb) ∈ Gb.pc g → ∃ s ∈ 𝒢.𝒜 g, Ideal.Quotient.mk _ s = D.ιb x)
    (gg : Fin n → Oˣ) {τP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb Kb} {j jc : D.S →+* WittVector p O} {τ : D.S →+* O}
    (hτ : D.IsChartForm Vp τP τ) (hcorr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds Vp D.C j τ)
    (hjc : ∀ u s, s ∈ 𝒢.𝒜 u → jc s = ((∏ k, (Units.map (WittVector.teichmuller p : O →* WittVector p O) (gg k)) ^ u k :
      (WittVector p O)ˣ) : WittVector p O) * j s) :
    ∃ (τc : D.S →+* O) (τ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb Kb), D.IsChartForm Vp τ' τc ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds Vp D.C jc τc ∧
      ∀ u (x : Kb) (_ : x ∈ D.Rb) (h : x ∈ τP.R) (h' : x ∈ τ'.R), x ∈ Gb.pc u →
        τ'.η ⟨x, h'⟩ = algebraMap O (FractionRing O) ((∏ k, gg k ^ u k : Oˣ) : O) * τP.η ⟨x, h⟩ := by
  obtain ⟨τc, hτc⟩ := GradedTwistRingHom.exists_twist_of_isTiltPoint 𝒢 Vp hcorr.1 gg
  have hcorr' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.Corresponds Vp D.C jc τc := GradedTwistRingHom.corresponds_twist 𝒢 Vp gg j jc τ τc hjc hτc hcorr
  obtain ⟨τ', hτ'⟩ := existsTiltPointOfChartPoint Vp Λ K kb Kb D τc hcorr'.1
  refine ⟨τc, τ', hτ', hcorr', fun u x hx h h' hxu => ?_⟩
  obtain ⟨s, hs, he⟩ := hGb2 u ⟨x, hx⟩ hxu
  rw [hτ'.2.2 ⟨x, hx⟩ s he, hτ.2.2 ⟨x, hx⟩ s he, hτc u s hs, map_mul]
end
end IntegralClosureIdealNorm
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointSupport.HomogeneousComponentNorm

import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.CenterUnderRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent

namespace LiftNormAndSncPrincipalTransfer

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ KV Kh : Type u} [CommRing Λ] [Field KV] [Algebra Λ KV] [Field Kh] [Algebra Λ Kh]
  {m : ℕ} {t : Fin m → Λ}

theorem seminorm_le_of_mem_extendIdealSheaf (hCy : UntiltFieldIsValued Vp) {ι : KV →ₐ[Λ] Kh} {V : PointSpace Λ KV} {J : IdealSheaf Λ KV}
    {P' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ Kh t} {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t} (hr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.UntiltPointRestriction.IsRestriction ι P' P)
    (hspan : ∀ R ∈ V, ∃ S : Set KV, S ⊆ R ∧ J R = spanIn R S) {R : Subalgebra Λ Kh} (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P' R)
    (M : ℝ) (hM0 : 0 ≤ M) (hb : ∀ R₁ ∈ V, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₁ → ∀ g ∈ J R₁, P.seminorm g ≤ M) :
    ∀ f ∈ extendIdealSheaf ι V J R, f ∈ R ∧ P'.seminorm f ≤ M := by
  have hC := isCenter_comap_of_isRestriction hr hc
  have hG : {g | ∃ R₁ ∈ V, Dominates (R.comap ι) R₁ ∧ g ∈ J R₁} ⊆ ((R.comap ι : Subalgebra Λ KV) : Set KV) := by
    rintro g ⟨R₁, hR₁, d, hg⟩
    obtain ⟨S, hS, hJ⟩ := hspan R₁ hR₁
    rw [hJ] at hg
    have c1 := isCenter_of_dominates hC d
    exact d.1 (MoveInvariantSeminorm.seminorm_le_of_mem_spanIn hCy P c1 hS 1 zero_le_one (fun s hs => (c1.2 s (hS hs)).1) g hg).1
  have hpull : ∀ g ∈ pullback V J (R.comap ι), g ∈ R.comap ι ∧ P.seminorm g ≤ M := by
    intro g hg
    refine MoveInvariantSeminorm.seminorm_le_of_mem_spanIn hCy P hC hG M hM0 ?_ g hg
    rintro g ⟨R₁, hR₁, d, hg⟩
    exact hb R₁ hR₁ (isCenter_of_dominates hC d) g hg
  intro f hf
  refine MoveInvariantSeminorm.seminorm_le_of_mem_spanIn hCy P' hc ?_ M hM0 ?_ f hf
  · rintro _ ⟨g, hg, rfl⟩; exact (hpull g hg).1
  · rintro _ ⟨g, hg, rfl⟩; rw [← seminorm_apply_of_isRestriction hr]; exact (hpull g hg).2

theorem untiltIdealNorm_extendIdealSheaf_eq (hCy : UntiltFieldIsValued Vp) (ι : KV →ₐ[Λ] Kh) (V : PointSpace Λ KV) (Xh : PointSpace Λ Kh) (J : IdealSheaf Λ KV)
    (hsep : ∀ R ∈ V, ∀ R' ∈ V, ∀ Ov : Subalgebra Λ KV, (∀ x : KV, x ∈ Ov ∨ x⁻¹ ∈ Ov) → Dominates Ov R →
      Dominates Ov R' → R = R')
    (hspan : ∀ R ∈ V, ∃ S : Set KV, S ⊆ R ∧ J R = spanIn R S)
    (hdown : ∀ R ∈ Xh, ∃ R₀ ∈ V, (∀ x ∈ R₀, ι x ∈ R) ∧ ∀ x ∈ nonUnitsIn R₀, ι x ∈ nonUnitsIn R)
    (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t) (P' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ Kh t) (hr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.UntiltPointRestriction.IsRestriction ι P' P) (hP : ∃ R ∈ V, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R)
    (hP' : ∃ R ∈ Xh, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P' R) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm Xh (extendIdealSheaf ι V J) P' = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J P := by
  have hb1 : ∀ R₁ ∈ V, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₁ → ∀ g ∈ J R₁, P.seminorm g ≤ 1 := by
    intro R₁ hR₁ hc g hg
    obtain ⟨S, hS, hJ⟩ := hspan R₁ hR₁
    rw [hJ] at hg
    exact (hc.2 g (MoveInvariantSeminorm.seminorm_le_of_mem_spanIn hCy P hc hS 1 zero_le_one (fun s hs => (hc.2 s (hS hs)).1) g hg).1).1
  have bddV : BddAbove {t | ∃ R ∈ V, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R ∧ ∃ f ∈ J R, t = P.seminorm f} := by
    refine ⟨1, ?_⟩
    rintro t ⟨R, hR, hc, f, hf, rfl⟩
    exact hb1 R hR hc f hf
  have bddH : BddAbove {t | ∃ R ∈ Xh, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P' R ∧ ∃ f ∈ extendIdealSheaf ι V J R, t = P'.seminorm f} := by
    refine ⟨1, ?_⟩
    rintro t ⟨R, hR, hc, f, hf, rfl⟩
    exact (seminorm_le_of_mem_extendIdealSheaf hCy hr hspan hc 1 zero_le_one hb1 f hf).2
  obtain ⟨R0, hR0, hc0⟩ := hP
  obtain ⟨S0, -, hJ0⟩ := hspan R0 hR0
  have h0 : (0 : KV) ∈ J R0 := by rw [hJ0]; exact (Submodule.span R0 S0).zero_mem
  have hM0 : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J P := by
    have := le_csSup bddV ⟨R0, hR0, hc0, 0, h0, rfl⟩
    rw [MoveInvariantSeminorm.seminorm_zero hCy P] at this
    exact this
  have hb : ∀ R₁ ∈ V, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₁ → ∀ g ∈ J R₁, P.seminorm g ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J P :=
    fun R₁ hR₁ hc g hg => le_csSup bddV ⟨R₁, hR₁, hc, g, hg, rfl⟩
  obtain ⟨R', hR', hc'⟩ := hP'
  apply le_antisymm
  · refine csSup_le ⟨P'.seminorm 0, R', hR', hc', 0, (Submodule.span R' _).zero_mem, rfl⟩ ?_
    rintro t ⟨R, hR, hc, f, hf, rfl⟩
    exact (seminorm_le_of_mem_extendIdealSheaf hCy hr hspan hc _ hM0 hb f hf).2
  · refine csSup_le ⟨P.seminorm 0, R0, hR0, hc0, 0, h0, rfl⟩ ?_
    rintro t ⟨R, hR, hc, f, hf, rfl⟩
    obtain ⟨R₀, hR₀, h1, h2⟩ := hdown R' hR'
    have d := dominates_comap h1 h2
    have c₀ := isCenter_of_dominates (isCenter_comap_of_isRestriction hr hc') d
    obtain rfl := MoveInvariantSeminorm.center_unique hCy hsep P hR₀ hR c₀ hc
    have hfp : f ∈ pullback V J (R'.comap ι) := Submodule.subset_span ⟨R₀, hR₀, d, hf⟩
    have hfu : ι f ∈ extendIdealSheaf ι V J R' := Submodule.subset_span ⟨f, hfp, rfl⟩
    rw [seminorm_apply_of_isRestriction hr f]
    exact le_csSup bddH ⟨R', hR', hc', ι f, hfu, rfl⟩

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] {red : Λ →+* kb} {m : ℕ} {t : Fin m → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {eqv : PointSpace Λ KV → Prop} {V : PointSpace Λ KV}
  {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t}

theorem untiltIdealNorm_liftIdeal_eq (hstd : TiltStandingHypotheses Vp red F eqv V Tv r₀ om om) (yy : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltFrame Vp Λ kb red F V Tv r₀ om)
    {J : IdealSheaf Λ KV} (hJ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsMonomialRadiusStable F om V Tv V J) {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t} {P' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ yy.tiltData.Kh t}
    (hP : P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.boundaryPoints (Vp := Vp) (t := t) F V) (hr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P)
    (hP' : P' ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.boundaryPoints (Vp := Vp) (t := t) yy.tiltData.T.F yy.tiltData.T.F.X) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm yy.tiltData.T.F.X (liftIdeal yy J) P' = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J P := by
  obtain ⟨-, -, -, -, -, -, -, hW, -⟩ := hstd
  obtain ⟨⟨W, hWm, hVW⟩, -⟩ := hW
  have hsep : ∀ R ∈ V, ∀ R' ∈ V, ∀ Ov : Subalgebra Λ KV, (∀ x : KV, x ∈ Ov ∨ x⁻¹ ∈ Ov) → Dominates Ov R →
      Dominates Ov R' → R = R' := fun R hR R' hR' => modelsSeparated Λ KV j F W hWm R (hVW.1 hR) R' (hVW.1 hR')
  have hspan : ∀ R ∈ V, ∃ S : Set KV, S ⊆ R ∧ J R = spanIn R S := by
    intro R hR
    obtain ⟨A, hA, hRA, hAV⟩ := hVW.2 R hR
    obtain ⟨S, -, hSA, -, hJ'⟩ := hJ.1 A hA hAV
    refine ⟨S, ?_, hJ' R hRA⟩
    obtain ⟨q, -, hq⟩ := hRA
    intro s hs
    rw [hq]
    exact Algebra.subset_adjoin (Or.inl (hSA hs))
  have hdown := yy.tiltData.clauses.2.2.2.1
  rw [yy.FV_X] at hdown
  exact untiltIdealNorm_extendIdealSheaf_eq (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) yy.tiltData.ι V _ J hsep hspan hdown P P' hr hP.1.2.2.1 hP'.1.2.2.1

end

end LiftNormAndSncPrincipalTransfer

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

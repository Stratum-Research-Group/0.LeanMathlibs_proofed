import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.RestrictedSeminormPoints
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

namespace ProductPullbackNormAndSncPrincipal

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

section
variable {kb Kb K : Type u} [Field kb] [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K]

def pullbackIdealSheaf (ib : Kb →ₐ[kb] K) (Xb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace kb Kb) (Ib : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf kb Kb) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb K :=
  fun R' => Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R' (ib '' (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback Xb Ib (R'.comap ib) : Set Kb))

theorem exists_finite_nonempty_spanIn_eq (hV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties kb) {Xb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace kb Kb} (hXb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety Xb)
    {Ib : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf kb Kb} (hI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsCoherentIdeal Xb Ib) {R : Subalgebra kb Kb} (hR : R ∈ Xb) :
    ∃ T : Set Kb, T.Finite ∧ T.Nonempty ∧ T ⊆ R ∧ Ib R = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R T := by
  obtain ⟨A, hA, hRA, hAX⟩ := hV.pt hXb hR
  obtain ⟨S, hSf, hSA, ⟨f, hf, -⟩, hS⟩ := hI A hA hAX
  exact ⟨S, hSf, ⟨f, hf⟩, hSA.trans (monomialNormEqLiftValue.le_of_mem_spec hRA), hS R hRA⟩

theorem globalIdealNorm_pullback_eq_idealNorm_restrict (ib : Kb →ₐ[kb] K) (Y : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.BirationalSpace kb K) {Xb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace kb Kb}
    (hXb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety Xb) {Ib : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf kb Kb} (hI : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsCoherentIdeal Xb Ib) (ζ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb K)
    (hY : ∀ R ∈ Y, ζ.HasCenterOn R → R.comap ib ∈ Xb) (hex : ∃ R ∈ Y, ζ.HasCenterOn R) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.idealNorm Y (pullbackIdealSheaf ib Xb Ib) ζ = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm Xb Ib (restrictSeminormPoint ib ζ) := by
  have hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing kb
  have hV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties kb := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.varietyProperties_of_gradingProperties (k := kb) hB (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.gradingProperties_of_chartAxioms (k := kb) hB)
  have hP : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties kb := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.valuativePointProperties (k := kb) (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.integralClosureProperties_of_chartAxioms kb hB)
  obtain ⟨R0, hR0, hc0⟩ := hex
  have hRc0 := hY R0 hR0 hc0
  have hwc0 := hasCenterOn_restrictSeminormPoint_comap ib ζ hc0
  obtain ⟨T0, hT0f, hT0n, hT0R, hT0⟩ := exists_finite_nonempty_spanIn_eq hV hXb hI hRc0
  obtain ⟨⟨g, hgT, hg⟩, -⟩ := hP.norm hXb hRc0 hwc0 hT0f hT0n hT0R hT0
  have hS0 : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm Xb Ib (restrictSeminormPoint ib ζ) := by rw [hg]; exact (restrictSeminormPoint ib ζ).nonneg g
  have hpull : ∀ R ∈ Y, ζ.HasCenterOn R → ∀ g ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback Xb Ib (R.comap ib),
      g ∈ R.comap ib ∧ (restrictSeminormPoint ib ζ).v g ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm Xb Ib (restrictSeminormPoint ib ζ) := by
    intro R hR hc
    have hwc := hasCenterOn_restrictSeminormPoint_comap ib ζ hc
    refine mem_and_localSeminorm_le_of_mem_spanIn (restrictSeminormPoint ib ζ) hwc ?_ _ hS0 ?_
    · rintro f ⟨Rb, hRb, hd, hf⟩
      obtain ⟨T, -, -, hTR, hT⟩ := exists_finite_nonempty_spanIn_eq hV hXb hI hRb
      have hwb := isCentredAt_of_dominates (restrictSeminormPoint ib ζ) hwc hd
      rw [hT] at hf
      exact hd.1 (mem_and_localSeminorm_le_of_mem_spanIn _ hwb hTR 1 zero_le_one (fun s hs => (hwb.2 s (hTR hs)).1) f hf).1
    · rintro f ⟨Rb, hRb, hd, hf⟩
      have hwb := isCentredAt_of_dominates (restrictSeminormPoint ib ζ) hwc hd
      obtain ⟨T, hTf, hTn, hTR, hT⟩ := exists_finite_nonempty_spanIn_eq hV hXb hI hRb
      exact (hP.norm hXb hRb hwb hTf hTn hTR hT).2 f hf
  have hub : ∀ t ∈ {t | ∃ R ∈ Y, ζ.HasCenterOn R ∧ ∃ f ∈ pullbackIdealSheaf ib Xb Ib R, t = ζ.v f},
      t ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm Xb Ib (restrictSeminormPoint ib ζ) := by
    rintro t ⟨R, hR, hc, f, hf, rfl⟩
    refine (mem_and_globalSeminorm_le_of_mem_spanIn ζ hc ?_ _ hS0 ?_ f hf).2
    · rintro _ ⟨g, hg, rfl⟩; exact (hpull R hR hc g hg).1
    · rintro _ ⟨g, hg, rfl⟩; exact (hpull R hR hc g hg).2
  unfold Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.idealNorm
  apply le_antisymm
  · exact csSup_le ⟨_, R0, hR0, hc0, 0, Submodule.zero_mem _, rfl⟩ hub
  · have hgv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm Xb Ib (restrictSeminormPoint ib ζ) = ζ.v (ib g) := hg
    rw [hgv]
    refine le_csSup ⟨_, hub⟩ ⟨R0, hR0, hc0, ib g, Submodule.subset_span ⟨g, ?_, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨_, hRc0, ⟨le_rfl, subset_rfl⟩, by rw [hT0]; exact Submodule.subset_span hgT⟩
end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {m : ℕ} {t : Fin m → Λ}
variable {red : Λ →+* kb} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV}
  {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

theorem globalSeminorm_map_eq_seminorm_of_restriction {Kb K : Type u} [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K] (ib : Kb →ₐ[kb] K)
    {z : TiltPoint Vp kb K} {ζ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb K} {τ : TiltPoint Vp kb Kb} (hzw : LiesOverSeminormPoint z ζ) (hτ : TiltPointRestriction.IsRestriction ib z τ)
    (f : Kb) : ζ.v (ib f) = τ.seminorm f := by
  obtain ⟨-, hzv⟩ := hzw
  obtain ⟨hτR, hτη⟩ := hτ
  rw [hzv]
  unfold TiltPoint.seminorm
  by_cases hgm : f ∈ τ.R
  · have hg' : ib f ∈ z.R := by rw [hτR] at hgm; exact hgm
    rw [dif_pos hg', dif_pos hgm, hτη f hgm hg']
  · have hg' : ib f ∉ z.R := fun h => hgm (by rw [hτR]; exact h)
    rw [dif_neg hg', dif_neg hgm]

theorem liesOver_restrictPoint {Kb K : Type u} [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K] (ib : Kb →ₐ[kb] K)
    {z : TiltPoint Vp kb K} {ζ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb K} {τ : TiltPoint Vp kb Kb} (hzw : LiesOverSeminormPoint z ζ) (hτ : TiltPointRestriction.IsRestriction ib z τ) :
    τ.LiesOver (restrictSeminormPoint ib ζ) := by
  refine ⟨?_, fun f => globalSeminorm_map_eq_seminorm_of_restriction ib hzw hτ f⟩
  show ζ.R.comap ib = τ.R
  rw [hτ.1, hzw.1]

theorem norm_pullbackIdeal_eq_idealNorm_of_liesOver (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) (Ib : IdealSheaf kb yy.tiltData.Kb) (hI : IsCoherentIdeal yy.tiltData.T.Fb.X Ib)
    (ζ : yy.A.Point) (z : TubeTiltPoint Vp yy.A) (τ : TiltPoint Vp kb yy.tiltData.Kb) (hζ : ζ ∈ yy.A.F.tube yy.A.space) (hzw : LiesOverSeminormPoint z.1 ζ)
    (hτ : TiltPointRestriction.IsRestriction yy.ib z.1 τ) (wb : LocalSeminorm kb yy.tiltData.Kb) (hwb : τ.LiesOver wb) :
    yy.A.idealNorm (prodPullbackIdeal yy Ib) ζ = idealNorm yy.tiltData.T.Fb.X Ib wb := by
  obtain ⟨-, -, R0, hR0, hc0⟩ := hζ
  have hY : ∀ R ∈ yy.A.space, ζ.HasCenterOn R → R.comap yy.ib ∈ yy.tiltData.T.Fb.X := fun R hR _ => comap_mem_tiltFrame_space yy hR
  show Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.idealNorm yy.A.F.X (pullbackIdealSheaf yy.ib yy.tiltData.T.Fb.X Ib) ζ = _
  rw [globalIdealNorm_pullback_eq_idealNorm_restrict yy.ib yy.A.F.X yy.tiltData.T.Fb.var hI ζ hY ⟨R0, hR0, hc0⟩]
  have ho := liesOver_restrictPoint yy.ib hzw hτ
  exact idealNorm_congr (ho.1.trans hwb.1.symm) (fun f => (ho.2 f).trans (hwb.2 f).symm)
end

end ProductPullbackNormAndSncPrincipal

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

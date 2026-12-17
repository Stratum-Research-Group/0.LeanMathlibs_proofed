import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.StableIdealOfCube
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.HasGoodCenterAtGaussPoints Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.LogCoordinatesOrCube
universe u

theorem of_existsStableChartOnGaussExtension {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (n : ℕ)
    (hB : SpecLocalizationProperties vk) (hI : IdealSheafProperties vk) (hN : NormalizedBlowupProperties vk) (hPt : ValuationPointProperties vk) (hM : ModelProperties vk) (hVr : VarietyProperties vk)
    (hExistsUniqueGaussPoint : GlobalPrincipalization.ExistsUniqueGaussPoint vk) (hGaussPointSeparation : GlobalPrincipalization.GaussPointSeparation vk) (hGam : GaussPointProperties vk) (hChF : ChainProperties vk) (hCL : ChainLiftsToBlowup vk)
    (hChainDataAtGaussPoint : ChainDataAtGaussPoint vk) (hTS : TorusSplitsByWeights vk) (hStableChart : ExistsStableChartOnGaussExtension vk n) (hTC : TorusOfCubeIsProduct vk) (hKM : ExistsGoodModelOfInvariantChart vk)
    (hG : GaussExtensionProperties vk) (hGC : GaussPointsOfCubes vk) (hCC : CenterMemSpecNormalizationOnCubeAndBlowup vk) (hRho : RhoCharacterization vk) (hFL : CubeFamilyProperties vk) : LogCoordinatesOrCube vk n := by
  intro A hn w hw η hη hηR J hJ
  have hXv : IsSeparatedVariety A.F.X := A.F.var
  have hXm : A.F.IsAdmissibleBlowup A.F.X := (hM.self A.F).1
  have hXo : IsOpenSubspace A.F.X A.F.X := isOpenSubspace_self hXv
  have hwt : w ∈ A.F.tube A.F.X := hw.1
  obtain ⟨-, hGaussPointUnique⟩ := hExistsUniqueGaussPoint A.K A.j A.F A.F.X A.F.X A.c hXm hXo A.F.inv w hwt
  obtain ⟨hηt, hηn, -⟩ := hGaussPointUnique η hη
  have hηG : A.c.IsGaussPoint η η := (hGam.inv A.c hXm hXo A.F.inv w hwt η hη).2.1
  have hWm : A.F.IsAdmissibleBlowup (normalizedBlowup A.F.X J) := hM.isModel_normalizedBlowup hXm hJ.1
  obtain ⟨hWv, hWinv, -, -, -, -⟩ := hM.var hWm
  obtain ⟨R, ⟨hRW, hcen⟩, -⟩ := hM.centre hWm hηt
  have hRW' := hRW
  obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd1⟩ := hRW'
  have hRloc : IsLocalSubalgebra R := hPt.cen_loc hcen
  have hJpr : IsPrincipalAt (pullback A.F.X J) R := (hN.var hXv hJ.1.1).2.2.1 R hRW
  by_cases hU : ∃ m ∈ A.c.M, ∃ q ∈ m.presentationsAt R, IsUnitIn R q.T
  · obtain ⟨m, hm, q, hq, hqU⟩ := hU
    have hGc := (hCL A.c hXm hXo A.F.inv J (normalizedBlowup A.F.X J) hJ (isOpenSubspace_self hWv)).1 R hRW m hm q hq hqU
    exact Or.inl ⟨J, hJ, R, hRW, hcen, hGc, hJpr⟩
  push Not at hU
  obtain ⟨l, hl⟩ := hChF.word_ex A.c hXv hR₁
  obtain ⟨l', rfl, hl'⟩ := hl
  have hl'R : List.Forall₂ (fun (m : PresentationFamily A.F.X) q => q ∈ m.presentationsAt R) A.c.M l' :=
    hl'.imp fun m q h => by rwa [hChF.at_dom m hXv hR₁ hRloc hd1]
  have hwR : A.c.IsPresentationWordAt R (A.c.tor :: l') := ⟨l', rfl, hl'R⟩
  have hTunit : ∀ q ∈ l', ¬ IsUnitIn R q.T := by
    intro q hq
    obtain ⟨m, hm, hqm⟩ := exists_mem_of_forall₂_of_mem hl'R hq
    exact hU m hm q hqm
  obtain ⟨p, hp⟩ := A.pp R₁ hR₁
  have hπR : A.boundaryIdeal R = span R {p} := pullback_eq_span_singleton_of_dominates hI hXv hR₁ hRloc hd1 hp
  have hIsG : IsGaussPoint A η := ⟨hηt, hηG⟩
  have hnm : A.idealNorm A.F.π η < 1 := by
    show idealNorm A.F.X A.F.π η < 1
    rw [hηn, hw.2]; exact Real.exp_lt_one_iff.2 (by norm_num)
  obtain ⟨hRpt, hRloc', hpR, hpU, ⟨hfixtor, hktor, -⟩, hl'd⟩ :=
    hChainDataAtGaussPoint A J η R l' p hJ hIsG hnm ⟨hRW, hcen⟩ hwR hπR hTunit
  obtain ⟨O, hOch, hOinv, hRO, -⟩ := hWinv R hRW
  have hOR : O ≤ R := (hB.spec_iff.1 hRO).2.1
  obtain ⟨r, χ, t, hvars, ht, htlast⟩ := hTS A.F.G A.c.tor A.c.isTor
  have hp0 : p ≠ 0 := hpU.2.1
  have hvp : η.v p < 1 := (hcen.2 p hpR.1).2.2 hpR.2
  have hground : ∀ c : k, η.v (algebraMap k A.K c) = vk c := by
    rcases η.triv with h | h
    · exact h
    · exfalso
      have hϖ0 : A.F.ϖ ≠ 0 := by
        intro h0
        have h1 := A.F.nrm
        rw [h0, map_zero, NNReal.coe_zero] at h1
        exact (Real.exp_pos _).ne h1
      have h1 : algebraMap k A.K A.F.ϖ ∈ span R₁ {p} := by
        rw [← hp, A.F.const R₁ hR₁]; exact Submodule.subset_span rfl
      obtain ⟨r, hr, hrp⟩ := mem_span_singleton.1 h1
      have h2 := h A.F.ϖ hϖ0
      rw [← hrp, η.mul r (by rw [hηR]; trivial) p (by rw [hηR]; trivial)] at h2
      have h3 : η.v r ≤ 1 := ((hasCenter_of_dominates hcen hd1).2 r hr).1
      have h4 : η.v r * η.v p ≤ 1 * η.v p := mul_le_mul_of_nonneg_right h3 (η.nonneg p)
      linarith
  have hfam_t : ∀ a, IsFamilyAt η R O (t a) := fun a => by
    obtain ⟨-, hg, hT1, hfx, hcar, -⟩ := ht a
    exact { grp := hg, T_le := by rw [hT1, η.one], isInvariantUnderUnitPolydisc := hfx η hηR hfixtor, frac := hOch.2.1,
            car := hcar O R hOinv hOR hRloc }
  have hfam_tor : IsFamilyAt η R O A.c.tor :=
    { grp := (hChF.mapsCoeffsInto_of_isMember A.c hXv A.F.inv hR₁ (Or.inl rfl)).2.2, T_le := by rw [A.c.isTor.1, η.one],
      isInvariantUnderUnitPolydisc := hfixtor, frac := hOch.2.1, car := hTC.1 A.F.G A.c.tor O R A.c.isTor hOinv hOR hRloc }
  have hsetup : TorusInvariantSetup (IntermediateField.adjoin k (A.F.G.pc 0 : Set A.K)) χ η O R (List.ofFn t ++ (A.c.tor :: l')) :=
    { val := hηR, nt := ⟨p, hp0, hvp⟩, ground := hground, fg := hOch.1, frac := hOch.2.1, mem := hRO, cen := hcen, vars := hvars,
      exists_isTorusPresentation := fun i => ⟨t i, by simp [List.mem_ofFn], (ht i).1⟩,
      fam := fun q hq => by
        rcases List.mem_append.1 hq with hq | hq
        · obtain ⟨a, rfl⟩ := (List.mem_ofFn' _ _).1 hq
          exact ⟨O, hfam_t a⟩
        · rcases List.mem_cons.1 hq with rfl | hq
          · exact ⟨O, hfam_tor⟩
          · exact (hl'd q hq).1 }
  have htr : Algebra.trdeg k (IntermediateField.adjoin k (A.F.G.pc 0 : Set A.K)) ≤ n := by
    obtain ⟨Lc⟩ := A.F.reg η.R hηt.1 hηt.2.1
    have h1 := trdeg_le_of_injective (IntermediateField.adjoin k (A.F.G.pc 0 : Set A.K)).val
      (IntermediateField.adjoin k (A.F.G.pc 0 : Set A.K)).val.toRingHom.injective
    have hlt : Algebra.trdeg k (IntermediateField.adjoin k (A.F.G.pc 0 : Set A.K)) < Cardinal.aleph0 :=
      lt_of_le_of_lt h1 (by rw [Lc.dim]; exact Cardinal.natCast_lt_aleph0)
    have hn' : (Algebra.trdeg k (IntermediateField.adjoin k (A.F.G.pc 0 : Set A.K))).toNat ≤ n := hn
    rw [← Cardinal.cast_toNat_of_lt_aleph0 hlt]
    exact_mod_cast hn'
  have hcen₁ : η.HasCenter R₁ := hasCenter_of_dominates hcen hd1
  have hpR₁ : p ∈ R₁ := (hI.at_pt (isOpenSubspace_self hXv) A.F.idl hR₁).1 (by rw [hp]; exact Submodule.subset_span rfl)
  have hnm : A.idealNorm A.F.π η = η.v p := by
    obtain ⟨⟨g, hg, hgv⟩, -⟩ := hPt.norm (J := A.F.π) hXv hR₁ hcen₁ (Set.finite_singleton p)
      (Set.singleton_nonempty p) (Set.singleton_subset_iff.2 hpR₁) hp
    rw [Set.mem_singleton_iff.1 hg] at hgv; exact hgv
  have hvp1 : η.v p = Real.exp (-1) := by
    rw [← hnm]; show idealNorm A.F.X A.F.π η = _; rw [hηn, hw.2]
  obtain ⟨s, N, c, hN0, hc, hK⟩ := hStableChart _ χ η O R (List.ofFn t ++ (A.c.tor :: l')) hsetup htr p hp0 hvp
  refine Or.inr ⟨s, N, c, hN0, fun a => ⟨?_, (hc a).2⟩, ?_⟩
  · have h1 : Real.exp (-(N : ℝ)) = η.v p ^ N := by
      rw [hvp1, ← Real.exp_nat_mul]; congr 1; ring
    rw [h1]; exact (hc a).1
  · intro B i ι _ v e hcube
    exact exists_isStableIdeal_sees_pullback_of_isCube hB hI hN hPt hM hVr hChF hG hGC hCC hRho hExistsUniqueGaussPoint hGaussPointSeparation hFL hTC hKM A w hw η hη hηR hηt J hJ
      R R₁ O hRW hcen hR₁ hd1 hRO l' hl'R p hπR hnm _ (fun q hq => List.mem_append_right _ hq) s N c hc hK
      B i ι v e hcube

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups

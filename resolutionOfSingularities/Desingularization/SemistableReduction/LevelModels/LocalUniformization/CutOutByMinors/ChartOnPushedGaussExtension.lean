import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.MonomialsUnderMaps
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.SeeingModelsOfCubes
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogTranslation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.TorusPresentationChart Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsChartOnPushedGaussExtension Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.MonomialColonSubalgebra
universe u

theorem existsChartOnPushedGaussExtension {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (n : ℕ) (hToricRefinement : ExistsChartAfterGaussExtension vk n) (hTo : ToricRefinement vk) (hG : GaussExtensionProperties vk)
    (hA : SeparableAlgebraicityOfWords vk) (hPowerSeriesExtensionProperties : PowerSeriesExtensionProperties vk) (hB : SpecLocalizationProperties vk) (hLE : ExistsFieldOfDefinition vk) : ExistsChartOnPushedGaussExtension vk n := by
  intro K K' _ _ _ _ j K₀ χ η A P Ψ A' R₀' Am C N x B h H i u m η₁ η' η₁' R' ψ hP hU hn
  classical
  have hV := hU.vars
  obtain ⟨_, _, _, _, _, _, _, hh0, _⟩ := hP.std
  obtain ⟨Nh, hHN⟩ := hU.H_pow
  have hH : H ∈ Am := hHN ▸ pow_mem hP.h_mem _
  have hH0 : H ≠ 0 := hHN ▸ pow_ne_zero _ hh0
  have hiH : i H ≠ 0 := (map_ne_zero i).2 hH0
  have hu0 : u ≠ 0 := by simpa using hV.1.ne_zero 0
  set S := Algebra.adjoin vk.integer (i '' (Am : Set K) ∪ {u / i H}) with hSdef
  have hSR : S ≤ R' := (hB.spec_iff.1 hU.loc).2.1
  have hRloc : IsLocalSubalgebra R' := (hB.pt hU.pt).1
  have huS : u ∈ S := by
    have e : u = i H * (u / i H) := by field_simp
    rw [e]
    exact S.mul_mem (Algebra.subset_adjoin (Or.inl ⟨H, hH, rfl⟩)) (Algebra.subset_adjoin (Or.inr rfl))
  have huR : u ∈ R' := hSR huS
  have hSfrac : IsFractionSubalgebra S := isFractionSubalgebra_of_isPurelyTranscendentalBy i ![u] hV Am hP.ch.2.1 S
    (fun f hf => Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩)) (fun a => by fin_cases a; exact huS)
  have hAmC : Am ≤ C.R := (hB.spec_iff.1 hP.mem).2.1
  have hdom0 : Dominates C.R R₀' := dominates_of_hasCenter hB hP.setup.mem hP.setup.cen C.cen (hP.le'.trans hAmC)
  have hdomR : Dominates R' (R₀'.map (i.restrictScalars vk.integer)) := dominates_trans hU.dom (dominates_map i hdom0)
  have hc0 : ∀ a, 0 ≤ (![m] : Fin 1 → ℝ) a := fun a => by fin_cases a; exact hU.m_pos.le
  have hvR : ∀ a, (![u] : Fin 1 → K') a ∈ R' := fun a => by fin_cases a; exact huR
  choose ext hInd hGrp using (hG.extM hV).2
  obtain ⟨τu, hτm, hτ1, hτ2⟩ := exists_isDeformationMap_torus hPowerSeriesExtensionProperties (0 : Fin 1) hV
  have hτl : MapsFieldOfDefinitionToPowerSeries vk τu := mapsFieldOfDefinitionToPowerSeries_of_torus (hLE (CubeTowers.essFiniteType_of_isPoint C.pt)) hV hτm hτ1 hτ2
  have hfg : S.FG := by
    have e : S = Am.map (i.restrictScalars vk.integer) ⊔ Algebra.adjoin vk.integer {u / i H} := by
      rw [hSdef, Algebra.adjoin_union, show (i '' (Am : Set K)) = (i.restrictScalars vk.integer) '' (Am : Set K) from rfl,
        Algebra.adjoin_image, Algebra.adjoin_eq]
    rw [e]
    exact (hP.ch.1.map (i.restrictScalars vk.integer)).sup (Subalgebra.fg_adjoin_finset {u / i H} |> fun h => by simpa using h)
  have hSetup : TorusInvariantSetup (K₀.map i) (snocCoords i χ u) η₁' S R' (ψ :: torusPresentation τu hτm hτl :: P.map ext) := by
    refine ⟨hU.top.2.2, ⟨u / i H, div_ne_zero hu0 hiH, (hU.cen₁.2 _ hU.u_mem.1).2.2 hU.u_mem.2⟩, hU.ground₁, hfg, hSfrac,
      hU.loc, hU.cen₁, isPurelyTranscendentalBy_map_snocCoords hG hP.setup.vars hV, fun l => ?_, fun p hp => ?_⟩
    · refine Fin.lastCases ?_ (fun a => ?_) l
      · exact ⟨torusPresentation τu hτm hτl, List.mem_cons_of_mem _ List.mem_cons_self, isTorusPresentation_torusPresentation_last hτm hτl hτ1 hτ2⟩
      · obtain ⟨q, hq, ht⟩ := hP.setup.exists_isTorusPresentation a
        exact ⟨ext q, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hq)),
          isTorusPresentation_map_castSucc (hInd q) ht⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨S, hU.fam⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨S, isFamilyAt_torusPresentation hPowerSeriesExtensionProperties hG hV hτm hτl hτ1 hτ2 hP.ball.2.1 hU.gext₁ hc0 hSR hSfrac (torus_mem_polynomialSubalgebra_adjoin hH hH0 hτ1 hτ2)⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      obtain ⟨Sq, hFq⟩ := hP.setup.fam q hq
      have hTq : η₁'.v (i q.T) ≤ 1 :=
        (hU.cen₁.2 _ (hU.dom.1 (Subalgebra.mem_map.2 ⟨q.T, hP.T_mem q hq, rfl⟩))).1
      exact ⟨_, isFamilyAt_adjoin_of_isGaussExtension hG hA (hInd q) (hGrp q) hV hU.gext₁ hc0 hFq (hU.fixes q hq) hRloc hdomR hvR hTq⟩
  have htr : Algebra.trdeg k (K₀.map i) ≤ n := by rw [trdeg_map]; exact hn
  set Ψ' : Finset K' := insert u (Finset.univ.image fun l => i (C.x l)) with hΨ'def
  have hΨ' : (0 : K') ∉ Ψ' := by
    rw [Finset.mem_insert, Finset.mem_image]
    rintro (h0 | ⟨l, -, hl⟩)
    · exact hu0 h0.symm
    · exact C.x_ne l ((map_eq_zero i).1 hl)
  obtain ⟨s, c, ℓ, hc, -, hSpec⟩ := hToricRefinement (K₀.map i) (snocCoords i χ u) η₁' S R' _ hSetup htr hU.ball Ψ' hΨ' Empty
    (fun a => a.elim) (fun a => a.elim) (fun a => a.elim) (1 / 2) 2 (fun a => a.elim) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨s, c, hc, fun K'' _ _ i' v η₁'' hV' hGE Φ hΦ => ?_⟩
  obtain ⟨C0, hch, hden, hsees, hsv, hkP, hkT, -⟩ := hSpec K'' i' v η₁'' hV' hGE
  have hres : ∀ f, η₁'.v f = η₁''.v (i' f) := hGE.1.2
  have hR'C0 : ∀ f ∈ R', i' f ∈ C0.R := map_mem_of_mem_spec_of_hasCenter hB hU.loc hU.cen₁ i' hres C0.cen
    (fun f hf => hden.1 (Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩)))
  have hvC0 : ∀ b, v b ∈ C0.R := fun b => hden.1 (Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩))
  have htop : η₁''.R = ⊤ := ((hG.top hV' hGE (fun b => (hc b).1)).1).2 hU.top.2.2
  have hunit : ∀ e, IsUnitIn C.R e → IsUnitIn C0.R ((i'.comp i) e) := fun e he =>
    isUnitIn_map i' (R := R') (fun y hy => by obtain ⟨z, hz, rfl⟩ := Subalgebra.mem_map.1 hy; exact hR'C0 z hz)
      (isUnitIn_map i hU.dom.1 he)
  have hmonx : ∀ l, C0.IsMonomial ((i'.comp i) (C.x l)) := fun l =>
    (hsees _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩))).1
  have hmonx' : ∀ l, C0.IsMonomial ((i'.comp i) (C.x' l)) := fun l =>
    absurd (hP.chart.2.2.2.2 ▸ l.2 : (l : ℕ) < 0) (Nat.not_lt_zero _)
  have hmonu : C0.IsMonomial (i' u) := (hsees u (Finset.mem_insert_self _ _)).1
  have hΦ0 : ∀ g ∈ Φ, C0.IsMonomial g := by
    intro g hg
    obtain ⟨f, hf, a, e, rfl⟩ := hΦ g hg
    exact Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsChartOnPushedGaussExtension.isMonomial_mul C0 (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsChartOnPushedGaussExtension.isMonomial_mul C0 (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsChartOnPushedGaussExtension.isMonomial_map C C0 (i'.comp i) hmonx hmonx' hunit hf) (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsChartOnPushedGaussExtension.isMonomial_zpow C0 hmonu a))
      (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsChartOnPushedGaussExtension.isMonomial_prod_zpow C0 Finset.univ v e (fun b _ => (hsv b).1))
  obtain ⟨C1, hch1, hsees1, -, hle, -, -, hden1, hkept1⟩ := hTo η₁'' C0 Φ htop hch hΦ0
  have hd := hden1 _ hden
  refine ⟨C1, ⟨?_, fun f hf => ?_⟩, hsees1, fun τ hτ => ?_, ⟨fun q hq τ' hτ' => ?_, fun b τ' hτ' => ?_⟩,
    hch1.2.2.2.2⟩
  · rw [Algebra.adjoin_le_iff]
    rintro _ (⟨f, hf, rfl⟩ | ⟨b, rfl⟩)
    · exact hle (hR'C0 f hf)
    · exact hle (hvC0 b)
  · obtain ⟨b, hb, hm, hfb⟩ := hd.2 f hf
    have hmono := Algebra.adjoin_mono (R := vk.integer)
      (Set.union_subset_union_left (Set.range v) (Set.image_mono (f := i') (SetLike.coe_subset_coe.2 hSR)))
    exact ⟨b, hmono hb, hm, hmono hfb⟩
  · exact hkept1 τ (isDeformationMap_of_isExtensionFixing hPowerSeriesExtensionProperties hV' ψ.id0 hτ) (hkP ψ List.mem_cons_self τ hτ)
  · obtain ⟨hm, hk⟩ := isDeformationMap_and_preservesCoordinates_of_comp hPowerSeriesExtensionProperties hV hV' (hInd q) hτ'
    exact hkept1 τ' hm (hk C0 fun τ'' h'' =>
      hkP _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hq))) τ'' h'')
  · cases b using Fin.cases with
    | zero =>
      obtain ⟨hm, hk⟩ := isDeformationMap_and_preservesCoordinates_of_torus_zero hPowerSeriesExtensionProperties hV hV' hτm hτ1 hτ2 hτ'
      exact hkept1 τ' hm (hk C0 fun τ'' h'' => hkP _ (List.mem_cons_of_mem _ List.mem_cons_self) τ'' h'')
    | succ b =>
      have h' := isVariableTorus_of_comp_succ hPowerSeriesExtensionProperties hV hτ'
      exact hkept1 τ' (isDeformationMap_of_isVariableTorus hPowerSeriesExtensionProperties hV' h') (hkT b τ' h'.1 h'.2)

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups

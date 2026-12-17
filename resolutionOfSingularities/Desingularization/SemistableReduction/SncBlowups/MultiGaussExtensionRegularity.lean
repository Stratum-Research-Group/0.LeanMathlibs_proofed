import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.MonomialMaps
import Desingularization.SemistableReduction.SncBlowups.CubeLocalUniformization
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.Families Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartAtPushedValuation Desingularization.SemistableReduction.SingularLocusIdeals.ExistsRegularAtMultiGaussExtension Desingularization.SemistableReduction.SingularLocusIdeals.ChartAtGaussExtOfPushedChart
universe u

theorem existsRegularAtMultiGaussExtension {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (n : ℕ) (hVisibleCharts : VisibleCoordinateChartsOnGaussExtension k n) (hTo : ToricRefinementExists k) (hG : GaussExtensionProperties k)
    (hA : CarriedDeformationsSeparablyAlgebraic k) (hDeformationExtension : DeformationExtensionProperties k) (hB : SubalgebraSpectrumProperties k) : ExistsRegularAtMultiGaussExtension k n := by
  intro K K' _ _ _ _ j K₀ χ η A P Ψ A' R₀' Am C N x B h H i u m η₁ η' η₁' R' ψ hP hU hn
  classical
  have hV := hU.vars
  obtain ⟨_, _, _, _, _, _, _, hh0, _⟩ := hP.std
  obtain ⟨Nh, hHN⟩ := hU.H_pow
  have hH : H ∈ Am := hHN ▸ pow_mem hP.h_mem _
  have hH0 : H ≠ 0 := hHN ▸ pow_ne_zero _ hh0
  have hiH : i H ≠ 0 := (map_ne_zero i).2 hH0
  have hu0 : u ≠ 0 := by simpa using hV.1.ne_zero 0
  set S := Algebra.adjoin k (i '' (Am : Set K) ∪ {u / i H}) with hSdef
  have hSR : S ≤ R' := (hB.spec_iff.1 hU.loc).2.1
  have hRloc : IsLocalSubalgebra R' := (hB.pt hU.pt).1
  have huS : u ∈ S := by
    have e : u = i H * (u / i H) := by field_simp
    rw [e]
    exact S.mul_mem (Algebra.subset_adjoin (Or.inl ⟨H, hH, rfl⟩)) (Algebra.subset_adjoin (Or.inr rfl))
  have huR : u ∈ R' := hSR huS
  have hSfrac : SpansFractionField S := spansFractionField_of_isPureTranscendentalExtension i ![u] hV Am hP.ch.2.1 S
    (fun f hf => Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩)) (fun a => by fin_cases a; exact huS)
  have hAmC : Am ≤ C.R := (hB.spec_iff.1 hP.mem).2.1
  have hdom0 : Desingularization.LogRegularModels.Dominates C.R R₀' := dominates_of_hasCenter hB hP.setup.mem hP.setup.cen C.cen (hP.le'.trans hAmC)
  have hdomR : Desingularization.LogRegularModels.Dominates R' (R₀'.map i) := dominates_trans hU.dom (dominates_map i hdom0)
  have hc0 : ∀ a, 0 ≤ (![m] : Fin 1 → ℝ) a := fun a => by fin_cases a; exact hU.m_pos.le
  have hvR : ∀ a, (![u] : Fin 1 → K') a ∈ R' := fun a => by fin_cases a; exact huR
  choose ext hInd hGrp using (hG.extM hV).2
  obtain ⟨τu, hτm, hτ1, hτ2⟩ := exists_isDeformation_mul_one_add_X hDeformationExtension (0 : Fin 1) hV
  have hfg : S.FG := by
    have e : S = Am.map i ⊔ Algebra.adjoin k {u / i H} := by
      rw [hSdef, Algebra.adjoin_union, Algebra.adjoin_image, Algebra.adjoin_eq]
    rw [e]
    exact (hP.ch.1.map i).sup (Subalgebra.fg_adjoin_finset {u / i H} |> fun h => by simpa using h)
  have hSetup : TorusInvariantData (K₀.map i) (snocCoords i χ u) η₁' S R' (ψ :: torusPresentation τu hτm :: P.map ext) := by
    refine ⟨hU.top.2.2, ⟨u / i H, div_ne_zero hu0 hiH, (hU.cen₁.2 _ hU.u_mem.1).2.2 hU.u_mem.2⟩, hfg, hSfrac,
      hU.loc, hU.cen₁, isPureTranscendentalExtension_map_snocCoords hG hP.setup.vars hV, fun l => ?_, fun p hp => ?_⟩
    · refine Fin.lastCases ?_ (fun a => ?_) l
      · exact ⟨torusPresentation τu hτm, List.mem_cons_of_mem _ List.mem_cons_self, isCoordinateTorus_torusPresentation_last hτm hτ1 hτ2⟩
      · obtain ⟨q, hq, ht⟩ := hP.setup.exists_isCoordinateTorus a
        exact ⟨ext q, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hq)),
          isCoordinateTorus_snocCoords_castSucc (hInd q) ht⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨S, hU.fam⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨S, isFamilyAt_torusPresentation hDeformationExtension hG hV hτm hτ1 hτ2 hP.ball.2.1 hU.gext₁ hc0 hSR hSfrac (apply_mem_polynomialSubalgebra_adjoin_div hH hH0 hτ1 hτ2)⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      obtain ⟨Sq, hFq⟩ := hP.setup.fam q hq
      have hTq : η₁'.v (i q.T) ≤ 1 :=
        (hU.cen₁.2 _ (hU.dom.1 (Subalgebra.mem_map.2 ⟨q.T, hP.T_mem q hq, rfl⟩))).1
      exact ⟨_, isFamilyAt_of_inducesFixing hG hA (hInd q) (hGrp q) hV hU.gext₁ hc0 hFq (hU.invariant_of_mem q hq) hRloc hdomR hvR hTq⟩
  have htr : Algebra.trdeg k (K₀.map i) ≤ n := by rw [trdeg_map]; exact hn
  set Ψ' : Finset K' := insert u (Finset.univ.image fun l => i (C.x l)) with hΨ'def
  have hΨ' : (0 : K') ∉ Ψ' := by
    rw [Finset.mem_insert, Finset.mem_image]
    rintro (h0 | ⟨l, -, hl⟩)
    · exact hu0 h0.symm
    · exact C.x_ne l ((map_eq_zero i).1 hl)
  obtain ⟨s, c, ℓ, hc, -, hRepr⟩ := hVisibleCharts (K₀.map i) (snocCoords i χ u) η₁' S R' _ hSetup htr hU.ball Ψ' hΨ' Empty
    (fun a => a.elim) (fun a => a.elim) (fun a => a.elim) (1 / 2) 2 (fun a => a.elim) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨s, c, hc, fun K'' _ _ i' v η₁'' hV' hGE Φ hΦ => ?_⟩
  obtain ⟨C0, hch, hden, hsees, hsv, hkP, hkT, -⟩ := hRepr K'' i' v η₁'' hV' hGE
  have hres : ∀ f, η₁'.v f = η₁''.v (i' f) := hGE.1.2
  have hR'C0 : ∀ f ∈ R', i' f ∈ C0.R := map_mem_of_mem_spec_of_center hB hU.loc hU.cen₁ i' hres C0.cen
    (fun f hf => hden.1 (Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩)))
  have hvC0 : ∀ b, v b ∈ C0.R := fun b => hden.1 (Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩))
  have htop : η₁''.R = ⊤ := ((hG.top hV' hGE (fun b => (hc b).1)).1).2 hU.top.2.2
  have hunit : ∀ e, Desingularization.LogRegularModels.IsUnitIn C.R e → Desingularization.LogRegularModels.IsUnitIn C0.R ((i'.comp i) e) := fun e he =>
    isUnitIn_map i' (R := R') (fun y hy => by obtain ⟨z, hz, rfl⟩ := Subalgebra.mem_map.1 hy; exact hR'C0 z hz)
      (isUnitIn_map i hU.dom.1 he)
  have hmonx : ∀ l, C0.IsMonomial ((i'.comp i) (C.x l)) := fun l =>
    (hsees _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩))).1
  have hmonu : C0.IsMonomial (i' u) := (hsees u (Finset.mem_insert_self _ _)).1
  have hΦ0 : ∀ g ∈ Φ, C0.IsMonomial g := by
    intro g hg
    obtain ⟨f, hf, a, e, rfl⟩ := hΦ g hg
    exact mon_mul C0 (mon_mul C0 (mon_map C C0 (i'.comp i) hmonx hunit hf) (mon_zpow C0 hmonu a))
      (mon_prod C0 Finset.univ v e (fun b _ => (hsv b).1))
  obtain ⟨C1, -, hsees1, -, hle, -, -, hden1, hkept1⟩ := hTo η₁'' C0 Φ htop hch hΦ0
  have hd := hden1 _ hden
  refine ⟨C1, ⟨?_, fun f hf => ?_⟩, hsees1, fun τ hτ => ?_, fun q hq τ' hτ' => ?_, fun b τ' hτ' => ?_⟩
  · rw [Algebra.adjoin_le_iff]
    rintro _ (⟨f, hf, rfl⟩ | ⟨b, rfl⟩)
    · exact hle (hR'C0 f hf)
    · exact hle (hvC0 b)
  · obtain ⟨b, hb, hm, hfb⟩ := hd.2 f hf
    have hmono := Algebra.adjoin_mono (R := k)
      (Set.union_subset_union_left (Set.range v) (Set.image_mono (f := i') (SetLike.coe_subset_coe.2 hSR)))
    exact ⟨b, hmono hb, hm, hmono hfb⟩
  · exact hkept1 τ (isDeformation_of_extendsFixing hDeformationExtension hV' ψ.id0 hτ) (hkP ψ List.mem_cons_self τ hτ)
  · obtain ⟨hm, hk⟩ := isDeformation_and_kept_of_extendsFixing_comp hDeformationExtension hV hV' (hInd q) hτ'
    exact hkept1 τ' hm (hk C0 fun τ'' h'' =>
      hkP _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hq))) τ'' h'')
  · cases b using Fin.cases with
    | zero =>
      obtain ⟨hm, hk⟩ := isDeformation_and_kept_of_isVariableTorus_zero hDeformationExtension hV hV' hτm hτ1 hτ2 hτ'
      exact hkept1 τ' hm (hk C0 fun τ'' h'' => hkP _ (List.mem_cons_of_mem _ List.mem_cons_self) τ'' h'')
    | succ b =>
      have h' := isVariableTorus_of_succ hDeformationExtension hV hτ'
      exact hkept1 τ' (isDeformation_of_isVariableTorus hDeformationExtension hV' h') (hkT b τ' h'.1 h'.2)

end Desingularization.SemistableReduction.SingularLocusIdeals

import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.NormalizationSpreading
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.ComapSubalgebraSpan
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BallFamilies Desingularization.Families Desingularization.SemistableReduction.FamilyLocalUniformization.SingularLocusIdeals Desingularization.NormalCrossings
universe u

def MinorIdealPrincipalAtLocalLevelPoints {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ) (D : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ResidueFrameData A ξ c) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (LT : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g D.K') (B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L)
    (ρs : L.comapSubalgebra ξ →ₐ[kk] LT.formField) (c' : ℕ) (ys : Fin c' → L.formField), A.c.M = [] → (1 : A.K) ∈ A.F.π ξ →
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModel A L B (fun R => (R : Set A.K)) → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsMatchedLevel L LT D.ρ → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ResidueMapsCompatible L LT D.ρ ρs → Desingularization.SemistableReduction.SingularLocusIdeals.IsResidueMap (L.comapSubalgebra ξ) ρs → Desingularization.SemistableReduction.SingularLocusIdeals.IsMinimalGeneratingSystem (L.comapSubalgebra ξ) ys →
    (∀ R ∈ B.F.X, R ≤ L.comapSubalgebra ξ → Desingularization.LogRegularModels.IsUnitIn R L.formUniformizer → Desingularization.SemistableReduction.SingularLocusIdeals.IsCutOutByBoundary B.F.π (L.comapSubalgebra ξ) R 0 c') → Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel LT D.F'.X →
    ∀ R : Subalgebra g.vE.integer D.K', Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver LT R → (∃ R₀ ∈ D.F'.X, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R R₀) →
      (∃ S₀ ∈ Desingularization.SemistableReduction.SingularLocusIdeals.restrictSpace B.F.X ρs, Desingularization.LogRegularModels.Dominates (LT.comapSubalgebra R) S₀) → Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (LT.comapSubalgebra R) → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsPrincipalAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback D.F'.X D.jacobianColonIdeal) R →
      Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (Desingularization.LogRegularModels.pullback (Desingularization.SemistableReduction.SingularLocusIdeals.restrictSpace B.F.X ρs) (Desingularization.SemistableReduction.SingularLocusIdeals.mulInvMinorsIdeal B.F.X ρs ys)) (LT.comapSubalgebra R)

theorem span_eq_span_of_subalgebra_le {k' K' : Type u} [Field k'] [Field K'] [Algebra k' K'] {A R : Subalgebra k' K'} (h : A ≤ R) {a b : Set K'}
    (hab : Submodule.span A a = Submodule.span A b) : Submodule.span R a = Submodule.span R b := by
  apply le_antisymm <;> refine Submodule.span_le.2 fun x hx => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_span_of_subalgebra_le h _ ?_
  · exact hab ▸ Submodule.subset_span hx
  · exact hab ▸ Submodule.subset_span hx

theorem minorIdealPrincipalAtLocalLevelPoints_of_normalizationSpreadsOut (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (hRS : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationSpreadsOut g) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.MinorIdealPrincipalAtLocalLevelPoints g := by
  intro A ξ c D L LT B ρs c' ys hM hπξ hB hmat htie hρs hys _ hlevX R hRv hRl ⟨R₀, hR₀, hd₀⟩ ⟨S₀, hS₀, hdS⟩ hloc ⟨f, hf⟩
  have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0
  have hBa := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties kk p 0 hE
  have hV := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.varietyProperties kk p 0 hE
  have hI := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties kk p 0 hE
  have hN := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.normalizedBlowup_basic_properties kk p 0 hE
  have hRB : Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties kk := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.normalizedClosureProperties kk p 0 hE
  have oB := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.valuation_specLocalization g
  have oV := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizedBlowupCharts.varietyProperties_valuation g
  obtain ⟨sT, hsT⟩ := hRS A ξ c D L LT B ρs hM hπξ hB hmat htie hρs hlevX
  obtain ⟨sp, 𝔰, -, h𝔰I, -, hdn, hBX⟩ := hB.sp
  have hξX : ξ ∈ A.variety := D.res.mem
  have locX : ∀ P ∈ A.variety, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra P := fun P hP => by
    obtain ⟨A1, -, h1, -⟩ := oV.pt A.F.var hP
    exact (oB.spec_iff.1 h1).1
  have inB : ∀ P ∈ A.variety, L.comapSubalgebra P ∈ B.F.X := fun P hP => by
    rw [hBX]
    have hm := sp.sub P hP
    refine (hN.of_princ sp.var h𝔰I hm).2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isPrincipalAt_of_one_mem (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure.subset_of_isCoherentIdeal hV hI sp.var h𝔰I hm) (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure.spanIn_eq_self_of_isCoherentIdeal hV hI sp.var h𝔰I hm) ?_)
    rw [(hdn.1 P hP).2]
    show L.incl 1 ∈ P
    rw [map_one]; exact P.one_mem
  have hξl := locX ξ hξX
  have hρ := D.res.res
  have hEq : L.E = LT.E := hmat.1.symm
  have hy' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isMinimalGeneratingSystem_embedding L LT D.ρ ρs hEq hρ htie sp.cov hξl hξX hys
  obtain ⟨u, hu, hmin⟩ := Desingularization.SemistableReduction.LevelSubrings.CoefficientMinors.exists_minors_eq_image_mul (ρ := D.ρ) hρ D.gen hy'
  have hR₀v := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isVertical_of_dominates hd₀ hRv
  have hR₀l := sT.lev R₀ hR₀ hR₀v
  have hvarT : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.SemistableReduction.SingularLocusIdeals.restrictSpace B.F.X ρs) := by rw [← hsT]; exact sT.var
  have hS₀e : S₀ = LT.comapSubalgebra R₀ := hV.dom_eq hvarT hS₀ (by rw [← hsT]; exact sT.sub R₀ hR₀) hloc hdS (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.dominates_comapSubalgebra LT hd₀)
  subst hS₀e
  obtain ⟨A1, hA1, hS₀A1, -⟩ := hV.pt hvarT hS₀
  have hS₀loc := (hBa.spec_iff.1 hS₀A1).1
  have hS₀noeth := (hBa.pt ⟨A1, hA1, hS₀A1⟩).2.2.2.1
  have hadd : ∀ a ∈ Desingularization.LogRegularModels.nonUnits (LT.comapSubalgebra R), ∀ b ∈ Desingularization.LogRegularModels.nonUnits (LT.comapSubalgebra R), a + b ∈ Desingularization.LogRegularModels.nonUnits (LT.comapSubalgebra R) := fun a ha b hb => by
    rw [← hBa.nonU_add hloc]
    exact Submodule.add_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)
  have hR₀' := hR₀
  rw [D.res.X_eq] at hR₀'
  obtain ⟨P, hbP, -⟩ := hR₀'
  have hPX := hbP.1
  have hbPs := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.liesOverPoint_comapSubalgebra_of_liesOver L LT D.ρ ρs hρ htie hbP (locX P hPX) (inB P hPX)
  have huniq : ∀ Q, Desingularization.SemistableReduction.SingularLocusIdeals.LiesOverPoint B.F.X ρs (LT.comapSubalgebra R₀) Q → Q = L.comapSubalgebra P := fun Q hQ =>
    (hRB B.F.X (L.comapSubalgebra ξ) ρs B.F.var (inB ξ hξX) hρs).2.1 _ Q _ hS₀loc hQ hbPs
  set Is : Set L.formField := Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal (L.comapSubalgebra ξ) (L.comapSubalgebra P) with hIs
  set Δs : Set LT.formField := {δ | ∃ Q, Desingularization.SemistableReduction.SingularLocusIdeals.LiesOverPoint B.F.X ρs (LT.comapSubalgebra R₀) Q ∧ δ ∈ Desingularization.SemistableReduction.SingularLocusIdeals.conormalMinors ρs ys (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal (L.comapSubalgebra ξ) Q)} with hΔs
  have hΔe : Δs = Desingularization.SemistableReduction.SingularLocusIdeals.conormalMinors ρs ys Is := by
    ext δ
    constructor
    · rintro ⟨Q, hQ, h⟩
      rw [huniq Q hQ] at h; exact h
    · exact fun h => ⟨_, hbPs, h⟩
  have hIsN : Is ⊆ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra ξ) := fun x hx => hx.2 hbPs.2.1
  have hIsN' : L.incl '' Is ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ := by
    rintro _ ⟨x, hx, rfl⟩; exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_nonUnits_comapSubalgebra_iff L ξ x).1 (hIsN hx)
  let y' : Fin c' → A.K := fun l => L.incl (ys l)
  let ΔO : Set D.K' := {δ | ∃ P', Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.LiesOver A.variety D.ρ R₀ P' ∧ δ ∈ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.conormalMinors D.ρ y' (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ P')}
  have step1 : D.jacobianColonIdeal R₀ = Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.mulInvSpan R₀ ΔO := by
    have e1 : {δ | ∃ P', Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.LiesOver A.variety D.ρ R₀ P' ∧ δ ∈ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.conormalMinors D.ρ D.y (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ P')} = (fun δ => u * δ) '' ΔO := by
      ext δ
      constructor
      · rintro ⟨P', hb, hδ⟩
        have hδ' : δ ∈ Desingularization.SemistableReduction.LevelSubrings.CoefficientMinors.coefficientMinors D.ρ D.y (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ P') := hδ
        rw [hmin] at hδ'
        obtain ⟨δ', h', rfl⟩ := hδ'
        exact ⟨δ', ⟨P', hb, h'⟩, rfl⟩
      · rintro ⟨δ', ⟨P', hb, h'⟩, rfl⟩
        refine ⟨P', hb, ?_⟩
        show _ ∈ Desingularization.SemistableReduction.LevelSubrings.CoefficientMinors.coefficientMinors D.ρ D.y (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ P')
        rw [hmin]; exact ⟨δ', h', rfl⟩
    show Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.mulInvSpan R₀ _ = _
    rw [e1]
    exact Desingularization.SemistableReduction.LevelSubrings.CoefficientMinors.invProd_image_mul R₀ hu ΔO
  have step2 : Submodule.span R₀ ΔO = Submodule.span R₀ (LT.incl '' Δs) := by
    apply le_antisymm <;> refine Submodule.span_le.2 ?_
    · rintro δ ⟨P', hb', hδ⟩
      have hbs' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.liesOverPoint_comapSubalgebra_of_liesOver L LT D.ρ ρs hρ htie hb' (locX P' hb'.1) (inB P' hb'.1)
      have hP'e : L.comapSubalgebra P' = L.comapSubalgebra P := huniq _ hbs'
      have hcl := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.cl_eq_upIdeal_cl_of_le L LT D.ρ ρs hEq hρ htie sp.cov hξl hb'.1 hb'.2.1
      have h1 := Desingularization.SemistableReduction.LevelSubrings.CoefficientMinors.minors_subset_span (ρ := D.ρ) hρ hy' P' hb'.2.1 R₀ (fun q hq => hb'.2.2.1 ⟨q, hq, rfl⟩) (L.incl '' Is) hIsN'
        (I := Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ P') (by rw [hcl, hP'e]; exact subset_rfl) hδ
      refine Submodule.span_mono ?_ h1
      rw [hΔe]
      exact Desingularization.SemistableReduction.LevelSubrings.CoefficientMinors.minors_map_subset_image_minors (ρ := D.ρ) (ρs := ρs) L.incl LT.incl (fun x => x.2) htie hρ hy' hys hIsN
    · rintro _ ⟨δ, hδ, rfl⟩
      rw [hΔe] at hδ
      have h1 := Desingularization.SemistableReduction.LevelSubrings.CoefficientMinors.image_minors_subset_minors_map (ρ := D.ρ) (ρs := ρs) (ys := ys) L.incl LT.incl (fun x => x.2) htie Is ⟨δ, hδ, rfl⟩
      refine Submodule.subset_span ⟨P, hbP, Desingularization.SemistableReduction.LevelSubrings.CoefficientMinors.minors_mono ?_ h1⟩
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.cl_eq_upIdeal_cl_of_le L LT D.ρ ρs hEq hρ htie sp.cov hξl hPX hbP.2.1]
      exact Submodule.subset_span
  obtain ⟨A2, hA2, hPA2, -⟩ := hV.pt B.F.var (inB P hPX)
  have hPnoeth := (hBa.pt ⟨A2, hA2, hPA2⟩).2.2.2.1
  obtain ⟨T, hTs, hTf, hTspan⟩ := hBa.fin_span hPnoeth (S := Is) (fun x hx => hx.1)
  have hsf : (Desingularization.SemistableReduction.SingularLocusIdeals.conormalMinors ρs ys T).Finite := Desingularization.SemistableReduction.LevelSubrings.CoefficientMinors.minors_finite (ρ := ρs) hρs hys hTf (hTs.trans hIsN)
  have hspan_s : Submodule.span (LT.comapSubalgebra R₀) ((hsf.toFinset : Finset LT.formField) : Set LT.formField) = Submodule.span (LT.comapSubalgebra R₀) Δs := by
    rw [hsf.coe_toFinset, hΔe]
    refine le_antisymm (Submodule.span_mono (Desingularization.SemistableReduction.LevelSubrings.CoefficientMinors.minors_mono hTs)) (Submodule.span_le.2 ?_)
    refine Desingularization.SemistableReduction.LevelSubrings.CoefficientMinors.minors_subset_span (ρ := ρs) hρs hys (L.comapSubalgebra P) hbPs.2.1 (LT.comapSubalgebra R₀) (fun q hq => hbPs.2.2.1 ⟨q, hq, rfl⟩) T (hTs.trans hIsN) ?_
    intro x hx
    have : x ∈ Desingularization.LogRegularModels.spanIn (L.comapSubalgebra P) Is := Submodule.subset_span hx
    rw [← hTspan] at this; exact this
  set Js : Set LT.formField := Desingularization.SemistableReduction.SingularLocusIdeals.mulInvMinorsIdeal B.F.X ρs ys (LT.comapSubalgebra R₀) with hJs
  have hdel : D.jacobianColonIdeal R₀ = LT.spanImage R₀ Js := by
    rw [step1]
    have e2 : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.mulInvSpan R₀ ΔO = Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.mulInvSpan R₀ (LT.incl '' ((hsf.toFinset : Finset LT.formField) : Set LT.formField)) :=
      Desingularization.SemistableReduction.LevelSubrings.CoefficientMinors.invProd_congr R₀ (step2.trans (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.span_image_embedding_eq_of_span_eq LT (S' := LT.comapSubalgebra R₀) (W := R₀) (fun _ h => h) hspan_s.symm))
    rw [e2, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mulInvSpan_image_embedding_eq_spanImage LT hR₀v hR₀l]
    congr 1
    exact Desingularization.SemistableReduction.LevelSubrings.CoefficientMinors.invProd_congr (LT.comapSubalgebra R₀) hspan_s
  have hpullO : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback D.F'.X D.jacobianColonIdeal R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (D.jacobianColonIdeal R₀) := by
    show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R _ = _
    congr 1
    ext x
    constructor
    · rintro ⟨R₁, h1, h2, h3⟩
      rw [Desingularization.SemistableReduction.LevelSubrings.dominatedPointUnique kk g D.K' LT D.F'.X sT (LT.comapSubalgebra R) (LT.formUniformizer_mem_nonUnits_of_isVertical R hRv) hadd R₁ h1 R₀ hR₀ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.dominates_comapSubalgebra LT h2) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.dominates_comapSubalgebra LT hd₀)] at h3
      exact h3
    · exact fun h => ⟨R₀, hR₀, hd₀, h⟩
  have hpullS : Desingularization.LogRegularModels.pullback (Desingularization.SemistableReduction.SingularLocusIdeals.restrictSpace B.F.X ρs) (Desingularization.SemistableReduction.SingularLocusIdeals.mulInvMinorsIdeal B.F.X ρs ys) (LT.comapSubalgebra R) = Desingularization.LogRegularModels.spanIn (LT.comapSubalgebra R) Js := by
    show Desingularization.LogRegularModels.spanIn (LT.comapSubalgebra R) _ = _
    congr 1
    ext x
    constructor
    · rintro ⟨S₁, h1, h2, h3⟩
      rw [hV.dom_eq hvarT h1 hS₀ hloc h2 hdS] at h3
      exact h3
    · exact fun h => ⟨_, hS₀, hdS, h⟩
  obtain ⟨T', hT's, hT'f, hT'span⟩ := hBa.fin_span hS₀noeth (S := Js) (Desingularization.SemistableReduction.LevelSubrings.CoefficientMinors.invProd_subset (LT.comapSubalgebra R₀) Δs)
  have hT'span' : Submodule.span (LT.comapSubalgebra R₀) T' = Submodule.span (LT.comapSubalgebra R₀) Js := SetLike.coe_injective hT'span
  have hup : LT.spanImage R ((hT'f.toFinset : Finset LT.formField) : Set LT.formField) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {f} := by
    rw [← hf, hpullO, hdel, hT'f.coe_toFinset]
    show ((Submodule.span R (LT.incl '' T') : Submodule R D.K') : Set D.K') = ((Submodule.span R _ : Submodule R D.K') : Set D.K')
    rw [show LT.spanImage R₀ Js = ((Submodule.span R₀ (LT.incl '' Js) : Submodule R₀ D.K') : Set D.K') from rfl, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.span_coe_span_eq_span_of_le hd₀.1,
      Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.span_image_embedding_eq_of_span_eq LT (S' := LT.comapSubalgebra R₀) (W := R) (fun _ h => hd₀.1 h) hT'span']
  obtain ⟨f', hf'⟩ := Desingularization.SemistableReduction.LevelSubrings.principalDescent kk g D.K' LT R hRv hRl hadd hT'f.toFinset f hup
  refine ⟨f', ?_⟩
  rw [hpullS, ← hf', hT'f.coe_toFinset]
  exact congrArg (fun M : Submodule (LT.comapSubalgebra R) LT.formField => (M : Set LT.formField)) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.span_eq_span_of_subalgebra_le hdS.1 hT'span').symm

theorem jacobianColonPrincipalDescends_of_normalizationSpreadsOut (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) (hRS : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationSpreadsOut g) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.JacobianColonPrincipalDescends g :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.minorIdealPrincipalAtLocalLevelPoints_of_normalizationSpreadsOut p kk g hRS

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

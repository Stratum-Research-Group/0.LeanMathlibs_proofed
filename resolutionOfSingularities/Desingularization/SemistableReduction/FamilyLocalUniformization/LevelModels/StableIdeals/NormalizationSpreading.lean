import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.ResidueMapDescent
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.SemistableDilatation
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.IdealLevelForm
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.ChartPresentations.VerticalResolution.StabilityAndChainProperties
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BallFamilies Desingularization.Families Desingularization.SemistableReduction.FamilyLocalUniformization.SingularLocusIdeals Desingularization.NormalCrossings
universe u

def NormalizationSpreadsOut {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ) (D : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ResidueFrameData A ξ c) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (LT : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g D.K') (B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L)
    (ρs : L.comapSubalgebra ξ →ₐ[kk] LT.formField), A.c.M = [] → (1 : A.K) ∈ A.F.π ξ → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModel A L B (fun R => (R : Set A.K)) → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsMatchedLevel L LT D.ρ →
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ResidueMapsCompatible L LT D.ρ ρs → Desingularization.SemistableReduction.SingularLocusIdeals.IsResidueMap (L.comapSubalgebra ξ) ρs → Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel LT D.F'.X → ∃ sT : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut LT D.F'.X, sT.𝒳 = Desingularization.SemistableReduction.SingularLocusIdeals.restrictSpace B.F.X ρs

def TorusInvariantIdealOfLevel {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ) (D : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ResidueFrameData A ξ c) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (LT : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g D.K') (B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L)
    (ρs : L.comapSubalgebra ξ →ₐ[kk] LT.formField) (a : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE D.K') (t' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk LT.formField),
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModel A L B (fun R => (R : Set A.K)) → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ResidueMapsCompatible L LT D.ρ ρs → Desingularization.SemistableReduction.SingularLocusIdeals.IsResidueMap (L.comapSubalgebra ξ) ρs →
    D.F'.IsAdmissibleIdeal D.F'.X a → Desingularization.SemistableReduction.BallPresentations.Induces (L.comapSubalgebra ξ) ρs B.c.tor t' →
    ∀ R ∈ D.F'.X, ∀ f : LT.formField, LT.incl f ∈ a R → ∀ d, LT.incl (coeff d (t'.τ f)) ∈ a R

def JacobianColonPrincipalDescends {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ) (D : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ResidueFrameData A ξ c) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (LT : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g D.K') (B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L)
    (ρs : L.comapSubalgebra ξ →ₐ[kk] LT.formField) (c' : ℕ) (ys : Fin c' → L.formField), A.c.M = [] → (1 : A.K) ∈ A.F.π ξ →
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModel A L B (fun R => (R : Set A.K)) → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsMatchedLevel L LT D.ρ → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ResidueMapsCompatible L LT D.ρ ρs → Desingularization.SemistableReduction.SingularLocusIdeals.IsResidueMap (L.comapSubalgebra ξ) ρs → Desingularization.SemistableReduction.SingularLocusIdeals.IsMinimalGeneratingSystem (L.comapSubalgebra ξ) ys →
    (∀ R ∈ B.F.X, R ≤ L.comapSubalgebra ξ → Desingularization.LogRegularModels.IsUnitIn R L.formUniformizer → Desingularization.SemistableReduction.SingularLocusIdeals.IsCutOutByBoundary B.F.π (L.comapSubalgebra ξ) R 0 c') → Desingularization.SemistableReduction.LevelSubrings.SpaceIsOfLevel LT D.F'.X →
    ∀ R : Subalgebra g.vE.integer D.K', Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver LT R → (∃ R₀ ∈ D.F'.X, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R R₀) →
      (∃ S₀ ∈ Desingularization.SemistableReduction.SingularLocusIdeals.restrictSpace B.F.X ρs, Desingularization.LogRegularModels.Dominates (LT.comapSubalgebra R) S₀) → Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (LT.comapSubalgebra R) → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsPrincipalAt (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback D.F'.X D.jacobianColonIdeal) R →
      Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (Desingularization.LogRegularModels.pullback (Desingularization.SemistableReduction.SingularLocusIdeals.restrictSpace B.F.X ρs) (Desingularization.SemistableReduction.SingularLocusIdeals.mulInvMinorsIdeal B.F.X ρs ys)) (LT.comapSubalgebra R)

theorem restriction_boundary_eq_span_map_uniformizer {kk : Type u} [Field kk] [Desingularization.PerfectBaseField kk] (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties kk) (hRB : Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties kk) (A : Desingularization.SemistableReduction.Cubes.LocalizedFrame kk) (ϖ : A.K)
    (hπ : A.F.π = Desingularization.SemistableReduction.Cubes.principalIdeal ϖ) {ξ : Subalgebra kk A.K} {K' : Type u} [Field K'] [Algebra kk K'] {ρ : ξ →ₐ[kk] K'} (hϖ : ϖ ∈ ξ)
    {F' : Desingularization.LogRegularModels.TorusInvariantPair kk K' A.j} {c' : Desingularization.SemistableReduction.BallPresentations.PresentationChain F' F'.X} (hres : Desingularization.SemistableReduction.SingularLocusIdeals.IsRestrictionToClosure A.F F' A.c c' ρ A.F.π) :
    ∀ R' ∈ F'.X, F'.π R' = Desingularization.LogRegularModels.spanIn R' {ρ ⟨ϖ, hϖ⟩} := by
  intro R' hR'
  rw [hres.π_eq R' hR']
  have hR'' := hR'
  rw [hres.X_eq] at hR''
  obtain ⟨R, hb, hs⟩ := hR''
  rw [(hRB A.space ξ ρ A.F.var hres.mem hres.res).2.2.2.2.1 A.F.π R' R (hB.spec_iff.1 hs).1 hb, hπ]
  refine Set.Subset.antisymm (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalCrossingsBlowup.spanIn_subset_spanIn_of_subset ?_) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalCrossingsBlowup.spanIn_subset_spanIn_of_subset ?_)
  · rintro z ⟨f, hf, rfl⟩
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (show (f : A.K) ∈ Submodule.span R {ϖ} from hf)
    have hrξ : (r : A.K) ∈ ξ := hb.2.1 r.2
    have hfe : f = ⟨r, hrξ⟩ * ⟨ϖ, hϖ⟩ := Subtype.ext hr.symm
    rw [hfe, map_mul]
    exact Submodule.mem_span_singleton.2 ⟨⟨ρ ⟨r, hrξ⟩, hb.2.2.1 (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartBlowupSnc.mem_residueImage.2 ⟨_, r.2, rfl⟩)⟩, rfl⟩
  · rintro z rfl
    exact Submodule.subset_span ⟨⟨ϖ, hϖ⟩, Submodule.subset_span rfl, rfl⟩

theorem descent_of_normalizedBlowupSpreadsOutOfSpaceIsOfLevel (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk)
    (hRS : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationSpreadsOut g) (hIL : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.TorusInvariantIdealOfLevel g) (hDL : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.JacobianColonPrincipalDescends g) (hNL : Desingularization.SemistableReduction.LevelSubrings.NormalizedBlowupSpreadsOutOfSpaceIsOfLevel.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DilatationDescent g := by
  intro A ξ c D L LT a c' B hM hc' hne hπξ hsst hcut hB hcutL hmat hout hpr
  have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0
  have hBa := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties kk p 0 hE
  have hV := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.varietyProperties kk p 0 hE
  have hI := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties kk p 0 hE
  have hN := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.normalizedBlowup_basic_properties kk p 0 hE
  have hSO := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.isStableUnderIdealOps kk p 0 hE
  have hRE := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.existsRestrictionToClosure kk p 0 hE
  have hDS := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.deltaIdealStableGeneratedByMinors kk p 0 hE
  have hRB : Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties kk := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.normalizedClosureProperties kk p 0 hE
  have hCB : Desingularization.SemistableReduction.SingularLocusIdeals.ConsequencesOfCut kk := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.consequencesOfCut kk p 0 hE
  have hMonomialIdealProps := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.monomialIdealProperties kk p 0 hE
  have hξX : ξ ∈ A.variety := D.res.mem
  have hpis := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_formUniformizer_of_isUnitIn_uniformizer L (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_uniformizer_of_one_mem_boundaryIdeal A hξX hπξ)
  have hBM : B.c.M = [] := by
    have := hB.lifts; rw [hM] at this; exact List.forall₂_nil_left_iff.1 this
  obtain ⟨sp, 𝔰, -, h𝔰I, -, hdn, hBX⟩ := hB.sp
  have hξB : L.comapSubalgebra ξ ∈ B.F.X := by
    rw [hBX]
    have hm := sp.sub ξ hξX
    exact (hN.of_princ sp.var h𝔰I hm).2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isPrincipalAt_of_one_mem (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure.subset_of_isCoherentIdeal hV hI sp.var h𝔰I hm)
      (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure.spanIn_eq_self_of_isCoherentIdeal hV hI sp.var h𝔰I hm) (hdn.2 _ hm hpis))
  obtain ⟨ρs, hρs, htie⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_isResidueMap_residueMapsCompatible L LT D.ρ D.res.res hmat
  have hρpis := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.apply_formUniformizer_of_residueMapsCompatible L LT D.ρ hmat ρs htie hpis.1
  have hkeepN : Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs B.c.tor.τ (Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra ξ)) := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.preservesCoeffs_nonUnits_comapSubalgebra L hB.tor (fun f hf d =>
    (hsst ξ hξX A.c.tor (Or.inl rfl) f ⟨hf.1, fun _ => hf⟩ d).2 le_rfl)
  have hsstL : Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStrictlyStable B.c (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal (L.comapSubalgebra ξ)) :=
    (Desingularization.SemistableReduction.FamilyLocalUniformization.BlowupFamilies.SemistableHypotheses.StabilityPropertyDerivation.strictStabilityProperties kk p 0 hE B.toTowerFrame).2.2.2.2.2.2.1 (L.comapSubalgebra ξ) hξB (fun q hq => by
      rcases hq with rfl | ⟨m, hm, -⟩
      · exact hkeepN
      · have hm' : m ∈ B.c.M := hm
        rw [hBM] at hm'; cases hm')
  let c₀ : Desingularization.SemistableReduction.BallPresentations.PresentationChain B.F B.F.X :=
    { tor := B.c.tor, isTor := B.c.isTor, M := [], πst := fun m hm => (by cases hm), rad := fun m hm => (by cases hm),
      commT := fun m hm => (by cases hm), comm := List.Pairwise.nil, unit := fun m hm => (by cases hm) }
  let A₀ : Desingularization.SemistableReduction.Cubes.LocalizedFrame kk := ⟨L.formField, B.j, B.F, c₀, B.pp⟩
  have hsst₀ : Desingularization.SemistableReduction.SingularLocusIdeals.IsStrictlyStable A₀.c (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal (L.comapSubalgebra ξ)) := fun R hR q hq => hsstL R hR q (hq.imp id fun ⟨m, hm, _⟩ => by cases hm)
  have hϖmem : ∀ R ∈ B.F.X, L.formUniformizer ∈ R := fun R hR =>
    Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure.subset_of_isCoherentIdeal hV hI B.F.var B.F.idl hR (by rw [B.hπ]; exact Submodule.subset_span rfl)
  have h1U : ∀ R ∈ B.F.X, (1 : L.formField) ∈ B.F.π R → Desingularization.LogRegularModels.IsUnitIn R L.formUniformizer := fun R hR h =>
    Desingularization.SemistableReduction.SingularLocusIdeals.SncOfFiniteCoverBlowup.isUnitIn_of_one_mem_spanIn (hϖmem R hR) (by rw [B.hπ] at h; exact h)
  have hU1 : ∀ R, Desingularization.LogRegularModels.IsUnitIn R L.formUniformizer → (1 : L.formField) ∈ B.F.π R := fun R h => by rw [B.hπ]; exact Desingularization.SemistableReduction.SingularLocusIdeals.SncOfFiniteCoverBlowup.one_mem_spanIn_of_isUnitIn h
  have hcut' : ∀ R ∈ A₀.space, R ≤ L.comapSubalgebra ξ → (1 : L.formField) ∈ A₀.F.π R → Desingularization.SemistableReduction.SingularLocusIdeals.IsCutOutByBoundary A₀.F.π (L.comapSubalgebra ξ) R 0 c' :=
    fun R hR hle h => hcutL R hR hle (h1U R hR h)
  have hφP : Desingularization.SemistableReduction.SingularLocusIdeals.IsStablePrincipal A₀ A₀.F.π := ⟨(hSO L.formField B.j B.F c₀).1, B.pp⟩
  have husnc : Desingularization.SemistableReduction.SingularLocusIdeals.SncWhereRadiusUnit A₀ := fun R _ m hm => by cases hm
  obtain ⟨F', c'', pp, hres⟩ := hRE A₀ (L.comapSubalgebra ξ) LT.formField ρs A₀.F.π 0 c' hξB hρs hsst₀ hφP (hU1 _ hpis) hcut' husnc
  have hXe : F'.X = Desingularization.SemistableReduction.SingularLocusIdeals.restrictSpace B.F.X ρs := hres.X_eq
  have hπ' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.restriction_boundary_eq_span_map_uniformizer hBa hRB A₀ L.formUniformizer B.hπ hpis.1 hres
  obtain ⟨ys, hys⟩ := Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure.exists_isMinimalGeneratingSystem_of_isCutOutByBoundary hBa hV hCB B.F.var hξB hρs (hcutL _ hξB le_rfl hpis)
  have hdel := hDS A₀ LT.formField F' c'' (L.comapSubalgebra ξ) ρs A₀.F.π c' ys hres B.F.idl hsst₀ hys hcut'
  obtain ⟨sT, hsT⟩ := hRS A ξ c D L LT B ρs hM hπξ hB hmat htie hρs hout.levX
  obtain ⟨as, hasI, hasC, hasD⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.idealLevelFormExists kk g D.K' LT D.F'.X sT a D.F'.var hout.q.1 hout.cos hout.levI
  obtain ⟨s', hs'⟩ := hNL kk g D.K' LT D.F'.X sT a as D.F'.var hout.q.1 hasI hasD hout.levN
  rw [hsT] at hasI hasC hs'
  have hvar : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.SemistableReduction.SingularLocusIdeals.restrictSpace B.F.X ρs) := hsT ▸ sT.var
  have hkeep : ∀ R' ∈ Desingularization.SemistableReduction.SingularLocusIdeals.restrictSpace B.F.X ρs, Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs c''.tor.τ (as R') := by
    intro R' hR' f hf d
    have hR's : R' ∈ sT.𝒳 := by rw [hsT]; exact hR'
    by_cases hv : LT.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits R'
    · obtain ⟨R, hR, -, rfl⟩ := sT.vert R' hR's hv
      rw [(hasD.1 R hR).2] at hf ⊢
      exact hIL A ξ c D L LT B ρs a c''.tor hB htie hρs hout.q hres.tor R hR f hf d
    · have hR'U : Desingularization.LogRegularModels.IsUnitIn R' LT.formUniformizer := by
        by_contra h; exact hv ⟨sT.pin R' hR's, h⟩
      have h1 := hasD.2 R' hR's hR'U
      have hk := (Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.hasTorusPresentations kk p 0 hE).keeps_sp c''.isTor F'.inv R' (by rw [hXe]; exact hR') f
        (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure.subset_of_isCoherentIdeal hV hI hvar hasI hR' hf) d
      rw [← Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure.spanIn_eq_self_of_isCoherentIdeal hV hI hvar hasI hR']
      have h2 := Submodule.smul_mem (Submodule.span R' (as R')) (⟨_, hk⟩ : R') (Submodule.subset_span h1)
      rw [Subalgebra.smul_def, smul_eq_mul, mul_one] at h2
      exact h2
  have hnv := (hN.var hvar hasI).1
  refine ⟨ρs, ys, as, c''.tor, hpis.1, hBM, hξB, hpis, hρs, hsstL, hys, hres.tor, hasI, ?_, hkeep, ?_⟩
  · rw [hρpis]; exact hasC
  · intro T hT
    have hT' : T ∈ s'.𝒳 := by rw [hs']; exact hT
    obtain ⟨R', hR', -, -, -, -, -, -, hd⟩ := id hT
    obtain ⟨A1, -, hTA1, -⟩ := hV.pt hnv hT
    have hTl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra T := (hBa.spec_iff.1 hTA1).1
    rw [hρpis]
    by_cases hv : LT.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits T
    · obtain ⟨R, hR, hRv, rfl⟩ := s'.vert T hT' hv
      obtain ⟨hlev, hss⟩ := hout.ss R hR hRv
      obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd₀⟩ := id hR
      exact ⟨hss, hDL A ξ c D L LT B ρs c' ys hM hπξ hB hmat htie hρs hys hcutL hout.levX R hRv hlev ⟨R₀, hR₀, hd₀⟩
        ⟨R', hR', hd⟩ hTl (hpr R hR)⟩
    · have hUniformizerUnit : Desingularization.LogRegularModels.IsUnitIn T LT.formUniformizer := by
        by_contra h; exact hv ⟨s'.pin T hT', h⟩
      have hR's : R' ∈ sT.𝒳 := by rw [hsT]; exact hR'
      have hR'U : Desingularization.LogRegularModels.IsUnitIn R' LT.formUniformizer := by
        by_contra h; exact (hd.2 ⟨sT.pin R' hR's, h⟩).2 hUniformizerUnit
      have hR'n : R' ∈ Desingularization.LogRegularModels.normalizedBlowup (Desingularization.SemistableReduction.SingularLocusIdeals.restrictSpace B.F.X ρs) as := (hN.of_princ hvar hasI hR').2
        (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isPrincipalAt_of_one_mem (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure.subset_of_isCoherentIdeal hV hI hvar hasI hR') (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure.spanIn_eq_self_of_isCoherentIdeal hV hI hvar hasI hR') (hasD.2 R' hR's hR'U))
      have hTR : T = R' := hV.dom_eq hnv hT hR'n hTl ⟨le_rfl, subset_rfl⟩ hd
      subst hTR
      have hTX : T ∈ F'.X := by rw [hXe]; exact hR'
      have hπT : F'.π T = Desingularization.LogRegularModels.spanIn T {LT.formUniformizer} := by rw [hπ' T hTX, hρpis]
      have h1π : (1 : LT.formField) ∈ F'.π T := by rw [hπT]; exact Desingularization.SemistableReduction.SingularLocusIdeals.SncOfFiniteCoverBlowup.one_mem_spanIn_of_isUnitIn hUniformizerUnit
      constructor
      · have hsnc := (hMonomialIdealProps ⟨LT.formField, B.j, F', c'', pp⟩).2.2.2.2.2 T hTX h1π
        obtain ⟨C, hQ⟩ : ∃ C : Desingularization.LogRegularModels.LogCoordinates T (Desingularization.LogRegularModels.spanIn T {LT.formUniformizer}), ∀ x, x ∈ C.Q ↔ ∀ i, 0 ≤ x i := by
          unfold Desingularization.LogRegularModels.IsRegularWithNormalCrossings at hsnc; rw [hπT] at hsnc; exact hsnc
        exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isSemistableAt_of_isUnitIn_of_logCoordinates hUniformizerUnit C hQ
      · have hdI : Desingularization.LogRegularModels.IsCoherentIdeal F'.X (Desingularization.SemistableReduction.SingularLocusIdeals.mulInvMinorsIdeal B.F.X ρs ys) := hdel.1.1.1
        have h1 : (1 : LT.formField) ∈ Desingularization.SemistableReduction.SingularLocusIdeals.mulInvMinorsIdeal B.F.X ρs ys T :=
          Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure.one_mem_of_one_mem_radical (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure.spanIn_eq_self_of_isCoherentIdeal hV hI F'.var hdI hTX)
            (hdel.1.1.2.2 T hTX (by rw [hI.pull_self F'.var F'.idl hTX]; exact h1π))
        obtain ⟨g', hg'⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isPrincipalAt_of_one_mem (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure.subset_of_isCoherentIdeal hV hI F'.var hdI hTX) (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure.spanIn_eq_self_of_isCoherentIdeal hV hI F'.var hdI hTX) h1
        refine ⟨g', ?_⟩
        rw [← hXe, hI.pull_self F'.var hdI hTX]; exact hg'

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.MatchedSemistableRefinement
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.GoodLevelChart
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.ResidueMapDescent
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.LevelFunctionField
import Desingularization.SemistableReduction.FamilyLocalUniformization.PositiveCharacteristicResolution.LogBlowupsAndTaylorMaps
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.EmbeddedLocalUniformization
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.ToricResolution
open scoped BigOperators NNReal
open MvPowerSeries

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

universe u

def JacobianCriterionAtLargeLevels {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ), ξ ∈ A.variety → (1 : A.K) ∈ A.F.π ξ →
    (∀ R ∈ A.variety, R ≤ ξ → (1 : A.K) ∈ A.F.π R → Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ClosureCutOutByCoordinates A.F.π ξ R 0 c) →
    Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms fun L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K => ∀ R ∈ A.variety, (1 : A.K) ∈ A.F.π R → L.comapSubalgebra R ≤ L.comapSubalgebra ξ →
      Desingularization.SemistableReduction.SingularLocusIdeals.SatisfiesJacobianCriterion (L.comapSubalgebra R) (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal (L.comapSubalgebra ξ) (L.comapSubalgebra R)) c

def ResidueFieldTrdegAtLargeLevels {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (ξ : Subalgebra g.vE.integer A.K) (c : ℕ), ξ ∈ A.variety → (1 : A.K) ∈ A.F.π ξ →
    Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ClosureCutOutByCoordinates A.F.π ξ ξ 0 c →
    Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms fun L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K => ∃ (K' : Type u) (_ : Field K') (_ : Algebra kk K') (ρs : L.comapSubalgebra ξ →ₐ[kk] K'),
      Desingularization.SemistableReduction.SingularLocusIdeals.IsResidueMap (L.comapSubalgebra ξ) ρs ∧ Algebra.trdeg kk L.formField = (c : ℕ) + Algebra.trdeg kk K'

def JacobianCriterionOnShrunkCurve {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K) (D : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFrame A L) (ξs : Subalgebra kk L.formField) (c : ℕ),
    (∀ R ∈ A.variety, (1 : A.K) ∈ A.F.π R → L.comapSubalgebra R ≤ ξs → Desingularization.SemistableReduction.SingularLocusIdeals.SatisfiesJacobianCriterion (L.comapSubalgebra R) (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξs (L.comapSubalgebra R)) c) →
    ∃ h : L.formField, h ≠ 0 ∧ h ∈ L.subfieldIntegers ∧ h⁻¹ ∈ L.subfieldIntegers ∧ (∀ S ∈ D.F.X, h ∈ S) ∧
      ∀ S ∈ D.F.X, Desingularization.LogRegularModels.IsUnitIn S h → Desingularization.LogRegularModels.IsUnitIn S L.formUniformizer → S ≤ ξs → Desingularization.SemistableReduction.SingularLocusIdeals.SatisfiesJacobianCriterion S (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξs S) c

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk}

theorem mem_descendedSubalgebra_of_mem_integers {K : Type u} [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) {y : L.formField} (hy : y ∈ L.subfieldIntegers) :
    y ∈ L.comapSubalgebra R := by
  obtain ⟨x, -, hx, he⟩ := hy
  show L.incl y ∈ R
  rw [he]
  exact R.algebraMap_mem (⟨x, hx⟩ : g.vE.integer)

theorem uniformizer_mem_integers {K : Type u} [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) : L.formUniformizer ∈ L.subfieldIntegers :=
  ⟨L.ϖ, L.mem, L.lt.le, L.embedding_formUniformizer_eq_uniformizer⟩

theorem exists_levelFrame_of_levelModel {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K} {B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L} (hB : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModel A L B (fun R => (R : Set A.K))) :
    ∃ D : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFrame A L, D.F.X = B.F.X := by
  obtain ⟨j, F, c, pp, hπ, fx, uv⟩ := B
  obtain ⟨hj, -, gr, tor, ⟨sp, 𝔰, hsp⟩, -⟩ := hB
  dsimp only at hj gr tor hsp
  subst hj
  exact ⟨⟨F, hπ, fun l x => gr l x, c.tor, c.isTor, tor, sp, 𝔰, hsp⟩, rfl⟩

theorem exists_levelModel_of_levelFrame {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g A.K} (hM : A.c.M = []) (hst : A.IsStableIdeal (fun R => (R : Set A.K)))
    (D : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFrame A L) : ∃ B : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelChainFrame L, B.F.X = D.F.X ∧ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelModel A L B (fun R => (R : Set A.K)) := by
  let c : Desingularization.SemistableReduction.BlowupFamilies.PresentationChain.PresentationChain D.F D.F.X :=
    { tor := D.t, isTor := D.isTor, M := [], πst := by simp, rad := by simp, commT := by simp,
      comm := List.Pairwise.nil, vt := by simp }
  have pp : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsPrincipalUniformizer D.F := fun R _ => ⟨L.formUniformizer, by rw [D.hπ]; rfl⟩
  refine ⟨⟨A.j, D.F, c, pp, D.hπ, ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.expand_eq_C_of_mem_subfieldIntegers D.tor (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.uniformizer_mem_integers L), by simp [c]⟩, by simp [c]⟩, rfl, ?_⟩
  exact { j_eq := rfl, st := hst, gr := fun l x => D.gr l x, tor := D.tor, sp := ⟨D.spr, D.𝔰, D.sp⟩,
          lifts := by rw [hM]; exact List.Forall₂.nil }

end

theorem cut_of_isUnitIn_uniformizer (p : ℕ) [Fact p.Prime] {kk : Type u} [Field kk] [IsAlgClosed kk] [CharP kk p] {K K' : Type u} [Field K] [Algebra kk K]
    [Field K'] [Algebra kk K'] {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair kk K j) {ϖ : K} (hπ : F.π = Desingularization.SemistableReduction.Cubes.principalIdeal ϖ) {ξ S : Subalgebra kk K}
    (ρ : ξ →ₐ[kk] K') (c : ℕ) (hξ : ξ ∈ F.X) (hS : S ∈ F.X) (hle : S ≤ ξ) (hU : Desingularization.LogRegularModels.IsUnitIn S ϖ) (hρ : Desingularization.SemistableReduction.SingularLocusIdeals.IsResidueMap ξ ρ)
    (htr : Algebra.trdeg kk K = (c : ℕ) + Algebra.trdeg kk K') (hJ : Desingularization.SemistableReduction.SingularLocusIdeals.SatisfiesJacobianCriterion S (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ S) c) :
    Desingularization.SemistableReduction.SingularLocusIdeals.IsCutOutByBoundary F.π ξ S 0 c := by
  have hV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk
  obtain ⟨A₀, hA₀, hSA, -⟩ := hV.pt F.var hS
  have h1 : (1 : K) ∈ F.π S := by
    rw [hπ]
    have := Submodule.smul_mem (Submodule.span S {ϖ}) (⟨ϖ⁻¹, hU.2.2⟩ : S) (Submodule.subset_span rfl)
    rwa [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel₀ hU.2.1] at this
  exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.jacobianCriterionIffCut kk p 0 (Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0) F.π ξ S ρ c ⟨A₀, hA₀.1, hA₀.2.1, hSA⟩
    ((hV.gen F.var hS).2 ⟨hξ, hle⟩) hρ h1 (F.reg S hS h1) htr).1 hJ

theorem existsLevelCut_of_levelFrameShrink (p : ℕ) [Fact p.Prime] {kk : Type u} [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb]
    (hJ : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.JacobianCriterionOffBoundary g.vE → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.JacobianCriterionAtLargeLevels g) (hR : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ResidueFieldTrdegAtLargeLevels g) (hS : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.JacobianCriterionOnShrunkCurve g) (hF : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LevelFrameRestrictsToUnitLocus g) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyLevelCutOfJacobian g := by
  intro _ hLE hJC A ξ c hM hξ _ h1 _ hc hCut
  have hne := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelFractionField g A
  have hd := (Desingularization.SemistableReduction.LevelSubrings.formsDirected.{u} kk g A.K).1
  obtain ⟨L₀, h⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForAllLargeForms.and hd (hLE A hne) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForAllLargeForms.and hd (hJ hJC A ξ c hξ h1 hCut) (hR A ξ c hξ h1 (hCut ξ hξ le_rfl h1)))
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨⟨B, hB⟩, hjac, K', _, _, ρs, hρs, htr⟩ := h L hL
  obtain ⟨D, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_levelFrame_of_levelModel hB
  obtain ⟨h, h0, hO, hO', hreg, hsh⟩ := hS A L D (L.comapSubalgebra ξ) c hjac
  obtain ⟨D', hD'⟩ := hF A L D h h0 hO hO' hreg
  obtain ⟨B', hX, hB'⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_levelModel_of_levelFrame hM hB.st D'
  have hDX := D.space_eq_spreadOut (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties kk) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms kk) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription kk)
  have hξs : L.comapSubalgebra ξ ∈ B'.F.X := by
    rw [hX, hD']
    exact ⟨hDX ▸ D.spr.sub ξ hξ, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_descendedSubalgebra_of_mem_integers L ξ hO, h0, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_descendedSubalgebra_of_mem_integers L ξ hO'⟩
  refine ⟨c, B', hc, hB', fun S hS hle hU => ?_⟩
  have hS' : S ∈ D.F.X ∧ Desingularization.LogRegularModels.IsUnitIn S h := by
    rw [hX, hD'] at hS
    exact hS
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.cut_of_isUnitIn_uniformizer p B'.F B'.hπ ρs c hξs hS hle hU hρs htr (hsh S hS'.1 hS'.2 hU hle)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

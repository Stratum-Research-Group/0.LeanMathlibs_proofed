import Desingularization.SemistableReduction.SeriesFamilies.CubeFamilyLiftExistence
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.FamilyPrincipalPieces
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CubeFamilyLifts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

variable {k : Type u} [Field k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeFamilyLifts.exists_cube_family_lift (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hKp : CoeffPreservationProperties k) (hSA : CoeffSpanProperties k) (hDeformationExtension : DeformationExtensionProperties k) (hAB : CarrierBaseChange k)
    (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hCubeChartsOverPrincipal : CubeChartsOverPrincipalChart k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {K' : Type u} [Field K'] [Algebra k K'] (i : A.K →ₐ[k] K')
    (ι : Type) [Fintype ι] (v : ι → K') (N : ι → ℕ) {j' : ℕ} (F' : Desingularization.LogRegularModels.TorusInvariantPair k K' j') (hQ : IsCubeVariables i v N)
    (hX : F'.X = cubeExtensionSpace i A.F.X A.F.π v N) (m : PresentationFamily A.F.X) (hm : m ∈ A.c.M) :
    ∃ (m' : PresentationFamily F'.X) (lab : m'.ι → m.ι) (A₁ : m'.ι → Subalgebra k A.K) (gs : m'.ι → A.K),
      (∀ s, m'.p s = liftPresentation hDeformationExtension i v N hQ (m.p (lab s))) ∧
      (∀ s, Desingularization.LogRegularModels.spec (m'.A s) = {R' | R' ∈ cubeExtensionSpace i A.F.X A.F.π v N ∧ ∃ R ∈ Desingularization.LogRegularModels.spec (A₁ s), Desingularization.LogRegularModels.Dominates R' (R.map i)}) ∧
      (∀ s, Desingularization.LogRegularModels.spec (A₁ s) ⊆ Desingularization.LogRegularModels.spec (m.A (lab s))) ∧
      (∀ s, ∀ R ∈ Desingularization.LogRegularModels.spec (A₁ s), A.F.π R = Desingularization.LogRegularModels.spanIn R {gs s}) ∧ (∀ s, gs s ≠ 0) ∧
      (∀ s, MapsToUnitMultiple (A₁ s : Set A.K) (m.p (lab s)).τ (gs s)) ∧
      (∀ s, PreservesCoeffs (m'.p s).τ (m'.A s)) ∧
      (∀ l, ∀ R ∈ Desingularization.LogRegularModels.spec (m.A l), ∃ s, lab s = l ∧ R ∈ Desingularization.LogRegularModels.spec (A₁ s)) := by
  classical
  obtain ⟨J, hJ, lab, hs, gs, hd, hcov⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeFamilyLifts.exists_principal_pieces_of_family hB A m
  have P : ∀ s, Desingularization.LogRegularModels.IsAffineChart (away (m.A (lab s)) (hs s)) ∧
      Desingularization.LogRegularModels.spec (away (m.A (lab s)) (hs s)) = {R ∈ Desingularization.LogRegularModels.spec (m.A (lab s)) | IsUnitIn R (hs s)} ∧
      Desingularization.LogRegularModels.IsAffineChart (cubeChartOfGenerator i (away (m.A (lab s)) (hs s)) (gs s) v N) ∧
      Desingularization.LogRegularModels.spec (cubeChartOfGenerator i (away (m.A (lab s)) (hs s)) (gs s) v N) =
        {R' | R' ∈ cubeExtensionSpace i A.F.X A.F.π v N ∧ ∃ R ∈ Desingularization.LogRegularModels.spec (away (m.A (lab s)) (hs s)), Desingularization.LogRegularModels.Dominates R' (R.map i)} :=
    fun s => isChart_away_and_cubeChart_spec hB hCubeChartsOverPrincipal i v N hQ A.F.var A.F.idl (m.chart (lab s)).1 (m.chart (lab s)).2.1 (hd s).1
      (hd s).2.1 (hd s).2.2.1 (hd s).2.2.2.1 (hd s).2.2.2.2
  have Psub : ∀ s, Desingularization.LogRegularModels.spec (away (m.A (lab s)) (hs s)) ⊆ Desingularization.LogRegularModels.spec (m.A (lab s)) := fun s R hR =>
    ((P s).2.1 ▸ hR : R ∈ {R ∈ Desingularization.LogRegularModels.spec (m.A (lab s)) | IsUnitIn R (hs s)}).1
  have PX : ∀ s, Desingularization.LogRegularModels.spec (away (m.A (lab s)) (hs s)) ⊆ A.F.X := fun s R hR => (m.chart (lab s)).2.1 (Psub s hR)
  have Psc : ∀ s, MapsToUnitMultiple (away (m.A (lab s)) (hs s) : Set A.K) (m.p (lab s)).τ (gs s) := by
    intro s
    refine mapsToUnitMultiple_of_isPrincipal_on_chart hB hV hKp A.F.var (P s).1 (PX s) (hd s).2.2.1 (hd s).2.2.2.1 (hd s).2.2.2.2 ?_
    intro R hR f hf
    exact A.c.πst m hm R (PX s hR) (m.p (lab s)) ⟨lab s, rfl, R, Psub s hR, dominates_refl R⟩ f hf
  have Ploc : ∀ s, IsLocalizationOf (m.A (lab s)) (away (m.A (lab s)) (hs s)) := fun s =>
    isLocalizationOf_away hB (hd s).1 (hd s).2.1
  have Pkp : ∀ s, PreservesCoeffs (m.p (lab s)).τ (away (m.A (lab s)) (hs s) : Set A.K) := fun s =>
    hKp.kloc (m.p (lab s)).τ (m.p (lab s)).id0 (hKp.kalg (m.chart (lab s)).2.2.1).1 (Ploc s)
  have Pkeep : ∀ s, PreservesCoeffs (liftPresentation hDeformationExtension i v N hQ (m.p (lab s))).τ (cubeChartOfGenerator i (away (m.A (lab s)) (hs s)) (gs s) v N) :=
    fun s => preservesCoeffs_liftPresentation_cubeChart hDeformationExtension hKp i v N hQ (m.p (lab s)) (P s).1 (Pkp s) (Psc s)
  let m' : PresentationFamily F'.X :=
    { ι := J
      fin := hJ
      A := fun s => cubeChartOfGenerator i (away (m.A (lab s)) (hs s)) (gs s) v N
      p := fun s => liftPresentation hDeformationExtension i v N hQ (m.p (lab s))
      chart := fun s => ⟨(P s).2.2.1, by rw [(P s).2.2.2, hX]; exact fun R' hR' => hR'.1,
        isAlgebraicOn_liftPresentation_cubeChart hDeformationExtension hAB hKp i v N hQ (m.p (lab s)) (m.chart (lab s)).2.2.1 (m.chart (lab s)).1
          (Ploc s).1 (P s).2.2.1 (Pkeep s),
        isGroupLaw_liftPresentation hSA hDeformationExtension i v N hQ (m.p (lab s)) (m.chart (lab s)).2.2.2⟩
      cover := by
        intro R' hR'
        have hR'c := hR'
        rw [hX] at hR'c
        obtain ⟨R, hRX, hdom, -⟩ := hR'c
        obtain ⟨l, hl⟩ := m.cover R hRX
        obtain ⟨s, rfl, hU⟩ := hcov l R hl
        refine ⟨s, ?_⟩
        show R' ∈ Desingularization.LogRegularModels.spec (cubeChartOfGenerator i (away (m.A (lab s)) (hs s)) (gs s) v N)
        rw [(P s).2.2.2]
        refine ⟨hX ▸ hR', R, ?_, hdom⟩
        rw [(P s).2.1]; exact ⟨hl, hU⟩
      compat := by
        intro s s' R' ⟨h1, h2⟩
        change R' ∈ Desingularization.LogRegularModels.spec (cubeChartOfGenerator i (away (m.A (lab s)) (hs s)) (gs s) v N) at h1
        change R' ∈ Desingularization.LogRegularModels.spec (cubeChartOfGenerator i (away (m.A (lab s')) (hs s')) (gs s') v N) at h2
        have hR'l : IsLocalSubalgebra R' := (hB.spec_iff.mp h1).1
        rw [(P s).2.2.2] at h1
        rw [(P s').2.2.2] at h2
        obtain ⟨-, R₁, hR₁, hd₁⟩ := h1
        obtain ⟨-, R₂, hR₂, hd₂⟩ := h2
        have e12 : R₁ = R₂ := hV.dom_eq A.F.var (PX s hR₁) (PX s' hR₂) (isLocalSubalgebra_comap i hR'l)
          (dominates_comap_of_dominates_map i hd₁) (dominates_comap_of_dominates_map i hd₂)
        subst e12
        obtain ⟨hT, c, hc, hcf⟩ := m.compat (lab s) (lab s') R₁ ⟨Psub s hR₁, Psub s' hR₂⟩
        refine ⟨by show i _ = i _; rw [hT], fun j => mapCoeffs i (c j), isReparametrization_mapCoeffs i hd₁.1 c hc, ?_⟩
        exact extension_eq_subst_mapCoeffs_of_eq_subst hDeformationExtension i v hQ.2.2 (m.p (lab s)).τ (m.p (lab s')).τ (liftPresentation hDeformationExtension i v N hQ (m.p (lab s))).τ
          (liftPresentation hDeformationExtension i v N hQ (m.p (lab s'))).τ c (fun j => (hc.1 j).2) hcf (liftPresentation_expand_map hDeformationExtension i v N hQ _)
          (liftPresentation_expand_map hDeformationExtension i v N hQ _) (liftPresentation_expand_vars hDeformationExtension i v N hQ _) (liftPresentation_expand_vars hDeformationExtension i v N hQ _) }
  refine ⟨m', lab, fun s => away (m.A (lab s)) (hs s), gs, fun s => rfl, fun s => (P s).2.2.2, Psub,
    fun s => (hd s).2.2.2.2, fun s => (hd s).2.2.2.1, Psc, Pkeep, ?_⟩
  intro l R hR
  obtain ⟨s, rfl, hU⟩ := hcov l R hR
  exact ⟨s, rfl, by rw [(P s).2.1]; exact ⟨hR, hU⟩⟩

end Desingularization.SemistableReduction.BallFamilies.CubeFamilyLifts

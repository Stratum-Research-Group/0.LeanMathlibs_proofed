import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ChartAlgebraPrincipalPieces
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeFamilyLifts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k : Type u} [Field k]

theorem exists_presentationFamily_monomialCube (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hKp : PreservationProperties k) (hSA : PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) (hAB : CarrierBaseChange k)
    (hChF : ChainProperties k) (hCubeChartsOverChart : CubeChartsOverChart k) (A : LocalizedFrame k) {K' : Type u} [Field K'] [Algebra k K'] (i : A.K →ₐ[k] K')
    (ι : Type) [Fintype ι] (v : ι → K') (N : ι → ℕ) {j' : ℕ} (F' : TorusVarietyWithBoundary k K' j') (hQ : IsCubeVariables i v N)
    (hX : F'.X = monomialCube i A.F.X A.F.π v N) (m : PresentationFamily A.F.X) (hm : m ∈ A.c.M) :
    ∃ (m' : PresentationFamily F'.X) (lab : m'.ι → m.ι) (A₁ : m'.ι → Subalgebra k A.K) (gs : m'.ι → A.K),
      (∀ s, m'.p s = liftPres hPowerSeriesHomExtensionLaws i v N hQ (m.p (lab s))) ∧
      (∀ s, spec (m'.A s) = {R' | R' ∈ monomialCube i A.F.X A.F.π v N ∧ ∃ R ∈ spec (A₁ s), Dominates R' (R.map i)}) ∧
      (∀ s, spec (A₁ s) ⊆ spec (m.A (lab s))) ∧
      (∀ s, ∀ R ∈ spec (A₁ s), A.F.π R = spanIn R {gs s}) ∧ (∀ s, gs s ≠ 0) ∧
      (∀ s, IsUnitMultiple (A₁ s : Set A.K) (m.p (lab s)).τ (gs s)) ∧
      (∀ s, Preserves (m'.p s).τ (m'.A s)) ∧
      (∀ l, ∀ R ∈ spec (m.A l), ∃ s, lab s = l ∧ R ∈ spec (A₁ s)) := by
  classical
  obtain ⟨J, hJ, lab, hs, gs, hd, hcov⟩ := exists_finite_principal_pieces_chartAlgebra hB A m
  have P : ∀ s, GlobalPresentations.IsAffineChart (localizationAway (m.A (lab s)) (hs s)) ∧
      spec (localizationAway (m.A (lab s)) (hs s)) = {R ∈ spec (m.A (lab s)) | IsUnitIn R (hs s)} ∧
      GlobalPresentations.IsAffineChart (cubeChartOfGenerator i (localizationAway (m.A (lab s)) (hs s)) (gs s) v N) ∧
      spec (cubeChartOfGenerator i (localizationAway (m.A (lab s)) (hs s)) (gs s) v N) =
        {R' | R' ∈ monomialCube i A.F.X A.F.π v N ∧ ∃ R ∈ spec (localizationAway (m.A (lab s)) (hs s)), Dominates R' (R.map i)} :=
    fun s => isAffineChart_cubeChartOfGenerator_localizationAway hB hCubeChartsOverChart i v N hQ A.F.var A.F.idl (m.chart (lab s)).1 (m.chart (lab s)).2.1 (hd s).1
      (hd s).2.1 (hd s).2.2.1 (hd s).2.2.2.1 (hd s).2.2.2.2
  have Psub : ∀ s, spec (localizationAway (m.A (lab s)) (hs s)) ⊆ spec (m.A (lab s)) := fun s R hR =>
    ((P s).2.1 ▸ hR : R ∈ {R ∈ spec (m.A (lab s)) | IsUnitIn R (hs s)}).1
  have PX : ∀ s, spec (localizationAway (m.A (lab s)) (hs s)) ⊆ A.F.X := fun s R hR => (m.chart (lab s)).2.1 (Psub s hR)
  have Psc : ∀ s, IsUnitMultiple (localizationAway (m.A (lab s)) (hs s) : Set A.K) (m.p (lab s)).τ (gs s) := by
    intro s
    refine isUnitMultiple_of_pullback_hasCoeffsIn hB hV hKp A.F.var (P s).1 (PX s) (hd s).2.2.1 (hd s).2.2.2.1 (hd s).2.2.2.2 ?_
    intro R hR f hf
    exact A.c.πst m hm R (PX s hR) (m.p (lab s)) ⟨lab s, rfl, R, Psub s hR, dominates_refl R⟩ f hf
  have Ploc : ∀ s, IsLocalizationOf (m.A (lab s)) (localizationAway (m.A (lab s)) (hs s)) := fun s =>
    isLocalizationOf_localizationAway hB (hd s).1 (hd s).2.1
  have Pkp : ∀ s, Preserves (m.p (lab s)).τ (localizationAway (m.A (lab s)) (hs s) : Set A.K) := fun s =>
    hKp.kloc (m.p (lab s)).τ (m.p (lab s)).id0 (hKp.kalg (m.chart (lab s)).2.2.1).1 (Ploc s)
  have Pkeep : ∀ s, Preserves (liftPres hPowerSeriesHomExtensionLaws i v N hQ (m.p (lab s))).τ (cubeChartOfGenerator i (localizationAway (m.A (lab s)) (hs s)) (gs s) v N) :=
    fun s => preserves_liftPres_cubeChartOfGenerator hPowerSeriesHomExtensionLaws hKp i v N hQ (m.p (lab s)) (P s).1 (Pkp s) (Psc s)
  let m' : PresentationFamily F'.X :=
    { ι := J
      fin := hJ
      A := fun s => cubeChartOfGenerator i (localizationAway (m.A (lab s)) (hs s)) (gs s) v N
      p := fun s => liftPres hPowerSeriesHomExtensionLaws i v N hQ (m.p (lab s))
      chart := fun s => ⟨(P s).2.2.1, by rw [(P s).2.2.2, hX]; exact fun R' hR' => hR'.1,
        isAdaptedToChart_liftPres_cubeChartOfGenerator hPowerSeriesHomExtensionLaws hAB hKp i v N hQ (m.p (lab s)) (m.chart (lab s)).2.2.1 (m.chart (lab s)).1
          (Ploc s).1 (P s).2.2.1 (Pkeep s),
        isGroupLaw_liftPres hSA hPowerSeriesHomExtensionLaws i v N hQ (m.p (lab s)) (m.chart (lab s)).2.2.2⟩
      cover := by
        intro R' hR'
        have hR'c := hR'
        rw [hX] at hR'c
        obtain ⟨R, hRX, hdom, -⟩ := hR'c
        obtain ⟨l, hl⟩ := m.cover R hRX
        obtain ⟨s, rfl, hU⟩ := hcov l R hl
        refine ⟨s, ?_⟩
        show R' ∈ spec (cubeChartOfGenerator i (localizationAway (m.A (lab s)) (hs s)) (gs s) v N)
        rw [(P s).2.2.2]
        refine ⟨hX ▸ hR', R, ?_, hdom⟩
        rw [(P s).2.1]; exact ⟨hl, hU⟩
      compat := by
        intro s s' R' ⟨h1, h2⟩
        change R' ∈ spec (cubeChartOfGenerator i (localizationAway (m.A (lab s)) (hs s)) (gs s) v N) at h1
        change R' ∈ spec (cubeChartOfGenerator i (localizationAway (m.A (lab s')) (hs s')) (gs s') v N) at h2
        have hR'l : IsLocalSubalgebra R' := (hB.spec_iff.mp h1).1
        rw [(P s).2.2.2] at h1
        rw [(P s').2.2.2] at h2
        obtain ⟨-, R₁, hR₁, hd₁⟩ := h1
        obtain ⟨-, R₂, hR₂, hd₂⟩ := h2
        have e12 : R₁ = R₂ := hV.dom_eq A.F.var (PX s hR₁) (PX s' hR₂) (isLocalSubalgebra_comap i hR'l)
          (dominates_comap i hd₁) (dominates_comap i hd₂)
        subst e12
        obtain ⟨hT, c, hc, hcf⟩ := m.compat (lab s) (lab s') R₁ ⟨Psub s hR₁, Psub s' hR₂⟩
        refine ⟨by show i _ = i _; rw [hT], fun j => mapCoeffs i (c j), isReparametrization_mapCoeffs i hd₁.1 c hc, ?_⟩
        exact eq_subst_mapCoeffs_of_eq_subst hPowerSeriesHomExtensionLaws i v hQ.2.2 (m.p (lab s)).τ (m.p (lab s')).τ (liftPres hPowerSeriesHomExtensionLaws i v N hQ (m.p (lab s))).τ
          (liftPres hPowerSeriesHomExtensionLaws i v N hQ (m.p (lab s'))).τ c (fun j => (hc.1 j).2) hcf (liftPres_expansion_map hPowerSeriesHomExtensionLaws i v N hQ _)
          (liftPres_expansion_map hPowerSeriesHomExtensionLaws i v N hQ _) (liftPres_expansion_var hPowerSeriesHomExtensionLaws i v N hQ _) (liftPres_expansion_var hPowerSeriesHomExtensionLaws i v N hQ _) }
  refine ⟨m', lab, fun s => localizationAway (m.A (lab s)) (hs s), gs, fun s => rfl, fun s => (P s).2.2.2, Psub,
    fun s => (hd s).2.2.2.2, fun s => (hd s).2.2.2.1, Psc, Pkeep, ?_⟩
  intro l R hR
  obtain ⟨s, rfl, hU⟩ := hcov l R hR
  exact ⟨s, rfl, by rw [(P s).2.1]; exact ⟨hR, hU⟩⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeFamilyLifts

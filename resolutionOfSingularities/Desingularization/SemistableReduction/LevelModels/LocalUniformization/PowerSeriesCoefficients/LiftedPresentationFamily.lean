import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FinitePrincipalPieces
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FamilyLiftsToCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem exists_liftedPresentationFamily (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hKp : CoeffPreservationProperties vk) (hSA : CoeffSpanProperties vk) (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (hAB : CarrierBaseChange vk)
    (hChF : ChainProperties vk) (hCubeChartsOverPrincipal : CubeChartsOverPrincipalChart vk) (A : LocalizedFrame vk) {K' : Type u} [Field K'] [Algebra k K'] (i : A.K →ₐ[k] K')
    (ι : Type) [Fintype ι] (v : ι → K') (N : ι → ℕ) {j' : ℕ} (F' : EquivariantVarietyWithBoundary vk K' j') (hQ : IsCubeVariables i v N)
    (hX : F'.X = cubeModelSpace i A.F.X A.F.π v N) (m : PresentationFamily A.F.X) (hm : m ∈ A.c.M) :
    ∃ (m' : PresentationFamily F'.X) (lab : m'.ι → m.ι) (A₁ : m'.ι → Subalgebra vk.integer A.K) (gs : m'.ι → A.K),
      (∀ s, m'.p s = liftPresentation hPowerSeriesExtension i v N hQ (m.p (lab s))) ∧
      (∀ s, spec (m'.A s) = {R' | R' ∈ cubeModelSpace i A.F.X A.F.π v N ∧ ∃ R ∈ spec (A₁ s), Dominates R' (R.map (i.restrictScalars vk.integer))}) ∧
      (∀ s, spec (A₁ s) ⊆ spec (m.A (lab s))) ∧
      (∀ s, ∀ R ∈ spec (A₁ s), A.F.π R = span R {gs s}) ∧ (∀ s, gs s ≠ 0) ∧
      (∀ s, ScalesByUnit (A₁ s : Set A.K) (m.p (lab s)).τ (gs s)) ∧
      (∀ s, MapsCoeffsInto (m'.p s).τ (m'.A s)) ∧
      (∀ l, ∀ R ∈ spec (m.A l), ∃ s, lab s = l ∧ R ∈ spec (A₁ s)) ∧
      (∀ (K₀ : Subfield A.K) (K₀' : Subfield K'), (∀ f ∈ K₀, i f ∈ K₀') → (∀ a, v a ∈ K₀') →
        (∀ a b, ∀ R ∈ spec (m.A a) ∩ spec (m.A b), ∃ c, IsChangeOfParameters R c ∧ (∀ s d, coeff d (c s) ∈ K₀) ∧
          ∀ f, (m.p b).τ f = subst c ((m.p a).τ f)) →
        ∀ a b, ∀ R' ∈ spec (m'.A a) ∩ spec (m'.A b), ∃ c, IsChangeOfParameters R' c ∧ (∀ s d, coeff d (c s) ∈ K₀') ∧
          ∀ f, (m'.p b).τ f = subst c ((m'.p a).τ f)) := by
  classical
  obtain ⟨J, hJ, lab, hs, gs, hd, hcov⟩ := exists_finite_principal_pieces hB A m
  have P : ∀ s, GlobalPrincipalization.IsAffineChart (away (m.A (lab s)) (hs s)) ∧
      spec (away (m.A (lab s)) (hs s)) = {R ∈ spec (m.A (lab s)) | IsUnitIn R (hs s)} ∧
      GlobalPrincipalization.IsAffineChart (cubeChartOfGenerator i (away (m.A (lab s)) (hs s)) (gs s) v N) ∧
      spec (cubeChartOfGenerator i (away (m.A (lab s)) (hs s)) (gs s) v N) =
        {R' | R' ∈ cubeModelSpace i A.F.X A.F.π v N ∧ ∃ R ∈ spec (away (m.A (lab s)) (hs s)), Dominates R' (R.map (i.restrictScalars vk.integer))} :=
    fun s => isAffineChart_cubeChartOfGenerator_away hB hCubeChartsOverPrincipal i v N hQ A.F.var A.F.idl (m.chart (lab s)).1 (m.chart (lab s)).2.1 (hd s).1
      (hd s).2.1 (hd s).2.2.1 (hd s).2.2.2.1 (hd s).2.2.2.2
  have Psub : ∀ s, spec (away (m.A (lab s)) (hs s)) ⊆ spec (m.A (lab s)) := fun s R hR =>
    ((P s).2.1 ▸ hR : R ∈ {R ∈ spec (m.A (lab s)) | IsUnitIn R (hs s)}).1
  have PX : ∀ s, spec (away (m.A (lab s)) (hs s)) ⊆ A.F.X := fun s R hR => (m.chart (lab s)).2.1 (Psub s hR)
  have Psc : ∀ s, ScalesByUnit (away (m.A (lab s)) (hs s) : Set A.K) (m.p (lab s)).τ (gs s) := by
    intro s
    refine scalesByUnit_of_ideal_eq_span hB hV hKp A.F.var (P s).1 (PX s) (hd s).2.2.1 (hd s).2.2.2.1 (hd s).2.2.2.2 ?_
    intro R hR f hf
    exact A.c.πst m hm R (PX s hR) (m.p (lab s)) ⟨lab s, rfl, R, Psub s hR, dominates_refl R⟩ f hf
  have Ploc : ∀ s, IsLocalizationOf (m.A (lab s)) (away (m.A (lab s)) (hs s)) := fun s =>
    isLocalizationOf_away hB (hd s).1 (hd s).2.1
  have Pkp : ∀ s, MapsCoeffsInto (m.p (lab s)).τ (away (m.A (lab s)) (hs s) : Set A.K) := fun s =>
    hKp.kloc (m.p (lab s)).τ (m.p (lab s)).id0 (hKp.kalg (m.chart (lab s)).2.2.1).1 (Ploc s)
  have Pkeep : ∀ s, MapsCoeffsInto (liftPresentation hPowerSeriesExtension i v N hQ (m.p (lab s))).τ (cubeChartOfGenerator i (away (m.A (lab s)) (hs s)) (gs s) v N) :=
    fun s => mapsCoeffsInto_liftPresentation_cubeChart hPowerSeriesExtension hKp i v N hQ (m.p (lab s)) (P s).1 (Pkp s) (Psc s)
  have hpt : ∀ s s' R', R' ∈ spec (cubeChartOfGenerator i (away (m.A (lab s)) (hs s)) (gs s) v N) →
      R' ∈ spec (cubeChartOfGenerator i (away (m.A (lab s')) (hs s')) (gs s') v N) →
      ∃ R₁, R₁ ∈ spec (m.A (lab s)) ∧ R₁ ∈ spec (m.A (lab s')) ∧ R₁.map (i.restrictScalars vk.integer) ≤ R' := by
    intro s s' R' h1 h2
    have hR'l : IsLocalSubalgebra R' := (hB.spec_iff.mp h1).1
    rw [(P s).2.2.2] at h1
    rw [(P s').2.2.2] at h2
    obtain ⟨-, R₁, hR₁, hd₁⟩ := h1
    obtain ⟨-, R₂, hR₂, hd₂⟩ := h2
    have e12 : R₁ = R₂ := hV.dom_eq A.F.var (PX s hR₁) (PX s' hR₂) (isLocalSubalgebra_comap i hR'l)
      (dominates_comap i hd₁) (dominates_comap i hd₂)
    subst e12
    exact ⟨R₁, Psub s hR₁, Psub s' hR₂, hd₁.1⟩
  let m' : PresentationFamily F'.X :=
    { ι := J
      fin := hJ
      A := fun s => cubeChartOfGenerator i (away (m.A (lab s)) (hs s)) (gs s) v N
      p := fun s => liftPresentation hPowerSeriesExtension i v N hQ (m.p (lab s))
      chart := fun s => ⟨(P s).2.2.1, by rw [(P s).2.2.2, hX]; exact fun R' hR' => hR'.1,
        isAlgebraicOn_liftPresentation_cubeChart hPowerSeriesExtension hAB hKp i v N hQ (m.p (lab s)) (m.chart (lab s)).2.2.1 (m.chart (lab s)).1
          (Ploc s).1 (P s).2.2.1 (Pkeep s),
        hasGroupLaw_liftPresentation hSA hPowerSeriesExtension i v N hQ (m.p (lab s)) (m.chart (lab s)).2.2.2⟩
      cover := by
        intro R' hR'
        have hR'c := hR'
        rw [hX] at hR'c
        obtain ⟨R, hRX, hdom, -⟩ := hR'c
        obtain ⟨l, hl⟩ := m.cover R hRX
        obtain ⟨s, rfl, hU⟩ := hcov l R hl
        refine ⟨s, ?_⟩
        show R' ∈ spec (cubeChartOfGenerator i (away (m.A (lab s)) (hs s)) (gs s) v N)
        rw [(P s).2.2.2]
        refine ⟨hX ▸ hR', R, ?_, hdom⟩
        rw [(P s).2.1]; exact ⟨hl, hU⟩
      compat := by
        intro s s' R' ⟨h1, h2⟩
        obtain ⟨R₁, hR₁, hR₂, hle⟩ := hpt s s' R' h1 h2
        obtain ⟨hT, c, hc, hcf⟩ := m.compat (lab s) (lab s') R₁ ⟨hR₁, hR₂⟩
        refine ⟨by show i _ = i _; rw [hT], fun j => mapCoeffs i (c j), isChangeOfParameters_mapCoeffs i v N hQ hle c hc, ?_⟩
        exact expansion_eq_subst_mapCoeffs_of_extends hPowerSeriesExtension i v hQ.2.2 (m.p (lab s)).τ (m.p (lab s')).τ (liftPresentation hPowerSeriesExtension i v N hQ (m.p (lab s))).τ
          (liftPresentation hPowerSeriesExtension i v N hQ (m.p (lab s'))).τ c (fun j => (hc.1 j).2.1) hcf (liftPresentation_expansion_map hPowerSeriesExtension i v N hQ _)
          (liftPresentation_expansion_map hPowerSeriesExtension i v N hQ _) (liftPresentation_expansion_cubeVariable hPowerSeriesExtension i v N hQ _) (liftPresentation_expansion_cubeVariable hPowerSeriesExtension i v N hQ _) }
  refine ⟨m', lab, fun s => away (m.A (lab s)) (hs s), gs, fun s => rfl, fun s => (P s).2.2.2, Psub,
    fun s => (hd s).2.2.2.2, fun s => (hd s).2.2.2.1, Psc, Pkeep, ?_, ?_⟩
  · intro l R hR
    obtain ⟨s, rfl, hU⟩ := hcov l R hR
    exact ⟨s, rfl, by rw [(P s).2.1]; exact ⟨hR, hU⟩⟩
  · intro K₀ K₀' hi _ hc0 s s' R' ⟨h1, h2⟩
    obtain ⟨R₁, hR₁, hR₂, hle⟩ := hpt s s' R' h1 h2
    obtain ⟨c, hc, hcK, hcf⟩ := hc0 (lab s) (lab s') R₁ ⟨hR₁, hR₂⟩
    exact ⟨fun j => mapCoeffs i (c j), isChangeOfParameters_mapCoeffs i v N hQ hle c hc, fun j d => by
        have h := hi _ (hcK j d)
        rw [← coeff_mapCoeffs i (c j) d] at h
        exact h,
      expansion_eq_subst_mapCoeffs_of_extends hPowerSeriesExtension i v hQ.2.2 (m.p (lab s)).τ (m.p (lab s')).τ (liftPresentation hPowerSeriesExtension i v N hQ (m.p (lab s))).τ
        (liftPresentation hPowerSeriesExtension i v N hQ (m.p (lab s'))).τ c (fun j => (hc.1 j).2.1) hcf (liftPresentation_expansion_map hPowerSeriesExtension i v N hQ _)
        (liftPresentation_expansion_map hPowerSeriesExtension i v N hQ _) (liftPresentation_expansion_cubeVariable hPowerSeriesExtension i v N hQ _) (liftPresentation_expansion_cubeVariable hPowerSeriesExtension i v N hQ _)⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.FamilyLiftsToCube

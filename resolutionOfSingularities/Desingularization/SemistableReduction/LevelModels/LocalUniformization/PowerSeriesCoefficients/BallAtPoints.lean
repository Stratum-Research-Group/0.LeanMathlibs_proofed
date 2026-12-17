import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LocalSubalgebraComap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeFractionSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FieldOfDefinitionPreservation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartTrdeg
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsBallFamily
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem essFiniteType_of_isPureTranscendentalGeneratedBy {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') {T : K'}
    (hv : IsPureTranscendentalGeneratedBy i ![T]) {y : Subalgebra vk.integer K} (hPt : IsPoint y) :
    Algebra.EssFiniteType k K ∧ Algebra.EssFiniteType k K' := by
  classical
  obtain ⟨C, ⟨hCfg, hCfrac, -⟩, -⟩ := hPt
  refine ⟨CommutativeAlgebra.LogCharts.JacobianParameters.essFiniteType_of_fg_of_eq_div C hCfg hCfrac, ?_⟩
  obtain ⟨t, ht⟩ := hCfg
  let A' : Subalgebra vk.integer K' := Algebra.adjoin vk.integer (i '' (t : Set K) ∪ {T})
  have hA'fg : A'.FG := ⟨t.image i ∪ {T}, by rw [Finset.coe_union, Finset.coe_image, Finset.coe_singleton]⟩
  have hmap : C.map (i.restrictScalars vk.integer) ≤ A' := by
    rw [← ht, AlgHom.map_adjoin]; exact Algebra.adjoin_mono Set.subset_union_left
  have hfrac' : IsFractionSubalgebra A' := CubeTorusCompat.isFractionSubalgebra_of_adjoin_eq_top i ![T] hv.2 C hCfrac A' (fun f hf => hmap ⟨f, hf, rfl⟩)
    (fun a => by rw [Fin.fin_one_eq_zero a]; exact Algebra.subset_adjoin (Or.inr rfl))
  exact CommutativeAlgebra.LogCharts.JacobianParameters.essFiniteType_of_fg_of_eq_div A' hA'fg hfrac'

theorem exists_isBallPresentation_isChangeOfParameters (hBallPresentationProperties : BallPresentationProperties vk) (hTL : TranslationMapsFieldOfDefinitionToPowerSeries vk) {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
    (i : K →ₐ[k] K') {T : K'} (hv : IsPureTranscendentalGeneratedBy i ![T]) (π : IdealSheaf vk K) {y : Subalgebra vk.integer K} (hgood : HasLogCoordinates π y)
    (hPt : IsPoint y) (hπ : π y ⊆ y) (hne : ∃ f ∈ π y, f ≠ 0) {z : Subalgebra vk.integer K'} (hle : y.map (i.restrictScalars vk.integer) ≤ z) (hT : T ∈ z)
    {σ : Type} [Fintype σ] {x : σ → K} {ε : σ → Bool} {τ₀ : PowerSeriesHom vk K σ} {p : LocalPresentation vk K'} {e : Fin p.N ≃ σ}
    (hL : IsLogCoordSystem π y x ε τ₀) (hb : IsBallTranslation i x ε T p e) :
    ∃ p'', IsBallPresentation i π y ![T] T p'' ∧ ∃ c, IsChangeOfParameters z c ∧ ∀ f, p.τ f = subst c (p''.τ f) := by
  have cy := hgood.some
  obtain ⟨τ₀', hL'⟩ := (hBallPresentationProperties.pt π y cy hPt hπ hne).1
  obtain ⟨hEK, hEK'⟩ := essFiniteType_of_isPureTranscendentalGeneratedBy i hv hPt
  obtain ⟨p'', e'', hb'', -, -⟩ := hBallPresentationProperties.ex i T _ _ τ₀' hv hL'.move hL'.tr hL'.sep
    (hTL _ _ τ₀' hL'.move hL'.tr hL'.sep hEK) hEK hEK'
  refine ⟨p'', (hBallPresentationProperties.pres_iff i T π y p'').2 ⟨cy, e'', hb''⟩, ?_⟩
  exact hBallPresentationProperties.rel i T π y z _ _ τ₀' x ε τ₀ p'' p e'' e hv hEK hEK' hL' hL hb'' hb hle hT

section
variable {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf vk A.K} {V : ModelSpace vk A.K}
  {C : EquivariantVarietyWithBoundary vk B.K B.j} {c : PresentationChain C C.X} {J' : IdealSheaf vk B.K}

theorem T_mem_of_mem_variety (h : IsBallLocalization A B i T N s V C c J') (hCubeProperties : CubeProperties vk) {z} (hz : z ∈ C.X) : T ∈ z := by
  obtain ⟨R, hR, -, -, -, -, -, -, hdom⟩ := h.loc.op.1 hz
  exact hdom.1 (((hCubeProperties A B i Unit (fun _ => T) (fun _ => N) h.cube).2.2.2.2.2.1 ()).2 R hR).1

theorem isSeparatedVariety_normalizedBlowup (h : IsBallLocalization A B i T N s V C c J') (hNormalizedBlowupProperties : NormalizedBlowupProperties vk) : IsSeparatedVariety (normalizedBlowup A.variety s) :=
  (hNormalizedBlowupProperties.var A.F.var h.st.1.1).1

theorem isOpenSubspace_self (h : IsBallLocalization A B i T N s V C c J') : IsOpenSubspace V V :=
  ⟨subset_rfl, fun R hR => let ⟨affineChart, h1, h2, h3⟩ := h.op.2 R hR; ⟨affineChart, h1, h2, h3⟩⟩

theorem isOver_variety (h : IsBallLocalization A B i T N s V C c J') : IsOver V A.variety := fun R hR => by
  obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := h.op.1 hR
  exact ⟨R0, hR0, hdom⟩

theorem isCoherentIdealSheaf_boundaryIdeal (h : IsBallLocalization A B i T N s V C c J') (hIdealSheafProperties : IdealSheafProperties vk) : IsCoherentIdealSheaf V A.boundaryIdeal :=
  (hIdealSheafProperties.pull_idl A.F.var (isOpenSubspace_self h) (isOver_variety h) A.F.idl).1

theorem isPoint_and_boundaryIdeal_subset_of_mem (h : IsBallLocalization A B i T N s V C c J') (hIdealSheafProperties : IdealSheafProperties vk) {y} (hy : y ∈ V) :
    IsPoint y ∧ A.boundaryIdeal y ⊆ y ∧ ∃ f ∈ A.boundaryIdeal y, f ≠ 0 := by
  obtain ⟨h1, -, T0, -, ⟨f, hf, hf0⟩, hT⟩ := hIdealSheafProperties.at_pt (isOpenSubspace_self h) (isCoherentIdealSheaf_boundaryIdeal h hIdealSheafProperties) hy
  refine ⟨?_, h1, f, ?_, hf0⟩
  · obtain ⟨affineChart, hA0, hyA0, -⟩ := h.op.2 y hy; exact ⟨affineChart, hA0, hyA0⟩
  · rw [hT]; exact Submodule.subset_span hf

theorem isLocalSubalgebra_of_mem_variety (hB : SpecLocalizationProperties vk) (hVar : VarietyProperties vk) {z} (hz : z ∈ C.X) : CommutativeAlgebra.IsLocalSubalgebra z := by
  obtain ⟨A1, -, hzA1, -⟩ := hVar.pt C.var hz
  exact isLocalSubalgebra_of_mem_spec hB hzA1

def IsBallAtPoints (i : A.K →ₐ[k] B.K) (T : B.K) (V : ModelSpace vk A.K) (A' : Subalgebra vk.integer B.K) (p : LocalPresentation vk B.K) : Prop :=
  ∀ R' ∈ spec A', ∀ y' ∈ V, Dominates R' (y'.map (i.restrictScalars vk.integer)) → ∃ (σ : Type) (_ : Fintype σ) (x : σ → A.K) (ε : σ → Bool)
    (τ₀ : PowerSeriesHom vk A.K σ) (e : Fin p.N ≃ σ), IsLogCoordSystem A.boundaryIdeal y' x ε τ₀ ∧ IsBallTranslation i x ε T p e

theorem mapsCoeffsInto_of_isBallAtPoints (h : IsBallLocalization A B i T N s V C c J') (hB : SpecLocalizationProperties vk) (hIdealSheafProperties : IdealSheafProperties vk) (hBallPresentationProperties : BallPresentationProperties vk) (hTL : TranslationMapsFieldOfDefinitionToPowerSeries vk)
    (hSA : CoeffSpanProperties vk) (hCubeProperties : CubeProperties vk)
    (H : ∀ z ∈ C.X, ∀ y ∈ V, Dominates z (y.map (i.restrictScalars vk.integer)) → ∀ p, IsBallPresentation i A.boundaryIdeal y ![T] T p → MapsCoeffsInto p.τ z)
    {A' : Subalgebra vk.integer B.K} (hA'X : spec A' ⊆ C.X) {p : LocalPresentation vk B.K} (hP : IsBallAtPoints i T V A' p) :
    MapsCoeffsInto p.τ A' := by
  intro f hf d
  refine hB.mem_local.2 fun R' hR' => ?_
  obtain ⟨y', hy', hdom⟩ := h.ov R' (hA'X hR')
  obtain ⟨σ, _, x, ε, τ₀, e, hL, hb⟩ := hP R' hR' y' hy' hdom
  obtain ⟨hPt, hπ, hne⟩ := isPoint_and_boundaryIdeal_subset_of_mem h hIdealSheafProperties hy'
  obtain ⟨p'', hbp, c, hc, heq⟩ := exists_isBallPresentation_isChangeOfParameters hBallPresentationProperties hTL i (isPureTranscendentalGeneratedBy_of_isCubeInOneVariable h.cube) A.boundaryIdeal (h.good y' hy') hPt hπ hne
    hdom.1 (T_mem_of_mem_variety h hCubeProperties (hA'X hR')) hL hb
  have hk := H R' (hA'X hR') y' hy' hdom p'' hbp f (le_of_mem_spec hB hR' hf)
  rw [heq]
  have : HasCoeffsIn (span R' {1}) (p''.τ f) := fun d => mem_span_singleton_one_iff.2 (hk d)
  exact mem_span_singleton_one_iff.1 (hSA.coefIn_subst (fun l => ⟨(hc.1 l).1, (hc.1 l).2.1⟩) this d)
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsBallFamily

import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ShiftedDynamics
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdmissibleEvalPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianFunctionRing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselizationSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.DistinguishedVarRatio
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.ChartTwoPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GoodOpenLocus.GaussVariableRatio
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushMapsBall
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

namespace SpecializationNorms

theorem norm_secondScale_mul_evalConstantsAtRatio_div_le_one (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k)
    (hc1 : ∀ i n, ‖algebraMap k Ω ((c i).coeff n)‖ ≤ 1) (i : Fin X.e) : ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂) X.ν₂ * (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.evalConstantsAtRatio Z j c i / Y.u)‖ ≤ 1 := by
  have hcn : ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.evalConstantsAtRatio Z j c i‖ ≤ 1 := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.norm_evalConstantsAtRatio_le_one Z hj c hc1 i
  have h1 : ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.evalConstantsAtRatio Z j c i / Y.u‖₊ ≤ X.ρ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.nnnorm_div_le_radius Y _ _ hcn rfl
  have h2 : X.ρ * ‖((X.ν₂ : K) : Ω)‖₊ ≤ 1 := X.ν_le.1
  have h3 : ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂) X.ν₂ * (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.evalConstantsAtRatio Z j c i / Y.u)‖₊ ≤ 1 := by
    rw [nnnorm_mul]
    calc ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂) X.ν₂‖₊ * ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.evalConstantsAtRatio Z j c i / Y.u‖₊
        ≤ ‖((X.ν₂ : K) : Ω)‖₊ * X.ρ := mul_le_mul_of_nonneg_left h1 zero_le
      _ ≤ 1 := by rw [mul_comm]; exact h2
  exact_mod_cast h3

theorem norm_apply_eq_one_of_isSpecialization (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) [CompleteSpace Ω]
    {c : Fin X.e → Polynomial k} {ϑ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω} (hT : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.IsSpecialization Z j c ϑ) (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b)
    (hf : (f : Ω) ∈ X.C₁.R) (h1 : ‖(f : Ω)‖ = 1) : ‖ϑ f‖ = 1 := by
  have hK : (f : Ω) ∈ K := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_of_mem_chart_ring X.C₁ hf
  let b : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₁ := ⟨⟨f, hK⟩, hf⟩
  have e := hT.2.2.1 (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂)) (fun _ => rfl) b f rfl
  have hfm := (X.h₂ true).hf b (Subring.inclusion ((fun _ hf => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_secondChart_ring X hf : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₁ ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂)) b) rfl
  have hadm := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding.isAdmissiblePoint_evalPoint_of_norm_le_one X.C₂ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.SpecializationNorms.norm_secondScale_mul_evalConstantsAtRatio_div_le_one Z hj c hT.1)
  have hb := (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one hfm _ hadm).1
  have ev : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂)) (fun i => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂) X.ν₂ * (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.evalConstantsAtRatio Z j c i / Y.u))
      (MvPolynomial.C (Subring.inclusion ((fun _ hf => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_secondChart_ring X hf : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₁ ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂)) b)) = (f : Ω) := by
    simp [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint]; rfl
  rw [ev, ← e] at hb
  have : ϑ f = (f : Ω) + (ϑ f - (f : Ω)) := by ring
  rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h1]; exact hb.ne'), h1]
  exact max_eq_left hb.le

theorem adjoin_image_eq_map {L : IntermediateField k Ω} (s : Set L) (φ : L →ₐ[k] Ω) :
    Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) ((fun f => φ f) '' s) = (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) s).map (φ.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))) :=
  (AlgHom.map_adjoin (φ.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))) _).symm

theorem exists_finset_map_affineModel_mem_centerSubalgebra (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (H₀ : Finset (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b))
    (hH₀ : (Z.R₁.R : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) ((fun f => Z.Qb f) '' (H₀ : Set _)))) :
    ∃ H : Finset (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b), ∀ ϑ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω, (∀ h ∈ H, ‖ϑ h‖ = ‖Z.Qb h‖) →
      ∀ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b, (f : Ω) ∈ Z.A₁ →
        ϑ f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) ((fun f => ϑ f) '' (H₀ : Set _))) := by
  classical
  obtain ⟨G, hG⟩ := Z.hA₁.1.1
  have memF : ∀ γ ∈ (G : Set Ω), γ ∈ X.C₃.R := fun γ hγ => by
    have hA : γ ∈ Z.A₁ := hG ▸ Algebra.subset_adjoin hγ
    have h1 : γ ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Z.A₁ := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.le_centerSubalgebra Z.A₁ hA
    rw [← Z.hA₁.2] at h1
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_thirdChart_ring X (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_secondChart_ring X h1)
  have key : ∀ γ ∈ (G : Set Ω), ∃ g' h' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b, g' ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (H₀ : Set _) ∧
      h' ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (H₀ : Set _) ∧ ‖Z.Qb h'‖ = 1 ∧
      ∀ x : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b, (x : Ω) = γ → x * h' = g' := by
    intro γ hγ
    have hR := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.extensionEmbedding_mem_chart_ring Z (memF γ hγ)
    have hc : Z.Qb ⟨γ, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_adjoinParams_of_mem_thirdChart Z (memF γ hγ)⟩ ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)
        (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) ((fun f => Z.Qb f) '' (H₀ : Set _))) := by rw [← hH₀]; exact hR
    obtain ⟨g, hg, h, hh, hw, he⟩ := hc
    have e : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) ((fun f => Z.Qb f) '' (H₀ : Set _)) =
        (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (H₀ : Set (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b))).map (Z.Qb.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))) :=
      Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.SpecializationNorms.adjoin_image_eq_map _ Z.Qb
    rw [e] at hg hh
    obtain ⟨g', hg', rfl⟩ := hg
    obtain ⟨h', hh', rfl⟩ := hh
    have hn : ‖Z.Qb h'‖ = 1 := by
      have h2 : ‖Z.Qb h'‖₊ = 1 := hw
      have h3 := congrArg (fun r : ℝ≥0 => (r : ℝ)) h2
      simpa using h3
    refine ⟨g', h', hg', hh', hn, fun x hx => ?_⟩
    have hx' : x = ⟨γ, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_adjoinParams_of_mem_thirdChart Z (memF γ hγ)⟩ := Subtype.ext hx
    subst hx'
    have h0 : Z.Qb h' ≠ 0 := fun h0 => by rw [h0, norm_zero] at hn; exact zero_ne_one hn
    apply Z.Qb.toRingHom.injective
    show Z.Qb (_ * h') = Z.Qb g'
    rw [map_mul, he]
    exact div_mul_cancel₀ (Z.Qb g') h0
  choose! gf hf hgm hhm hn hrel using key
  refine ⟨G.image hf, fun ϑ hϑ f hfA => ?_⟩
  set B := Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) ((fun f => ϑ f) '' (H₀ : Set (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b))) with hB
  have eB : B = (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (H₀ : Set (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b))).map (ϑ.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))) :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.SpecializationNorms.adjoin_image_eq_map _ ϑ
  have memB : ∀ y ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (H₀ : Set (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b)), ϑ y ∈ B := fun y hy => by
    rw [eB]; exact ⟨y, hy, rfl⟩
  have hgen : ∀ x : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b, (x : Ω) ∈ G → ϑ x ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B := by
    intro x hx
    have e := hrel _ hx x rfl
    have hn1 : ‖ϑ (hf (x : Ω))‖ = 1 := (hϑ _ (Finset.mem_image_of_mem _ hx)).trans (hn _ hx)
    have h0 : ϑ (hf (x : Ω)) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hn1; exact zero_ne_one hn1
    refine ⟨ϑ (gf (x : Ω)), memB _ (hgm _ hx), ϑ (hf (x : Ω)), memB _ (hhm _ hx), ?_, ?_⟩
    · have : ‖ϑ (hf (x : Ω))‖₊ = 1 := NNReal.eq (by simpa using hn1)
      exact this
    · rw [eq_div_iff h0, ← map_mul, e]
  let T : Set (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) := {x | (x : Ω) ∈ G}
  have hT : (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) T).map ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b).val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))) = Z.A₁ := by
    rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.SpecializationNorms.adjoin_image_eq_map, ← hG]
    congr 1
    ext γ
    refine ⟨?_, fun hγ => ⟨⟨γ, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_adjoinParams_of_mem_thirdChart Z (memF γ hγ)⟩, hγ, rfl⟩⟩
    rintro ⟨x, hx, rfl⟩; exact hx
  have hfT : f ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) T := by
    rw [← hT] at hfA
    obtain ⟨y, hy, hye⟩ := hfA
    have : y = f := Subtype.ext hye
    exact this ▸ hy
  have hle : (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) T).map (ϑ.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))) ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B := by
    rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.SpecializationNorms.adjoin_image_eq_map]
    exact Algebra.adjoin_le (by rintro _ ⟨x, hx, rfl⟩; exact hgen x hx)
  exact hle ⟨f, hfT, rfl⟩

theorem div_mem_of_norm_eq_one {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} {x y : Ω} (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B) (hy : y ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B)
    (h1 : ‖y‖ = 1) : x / y ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B := by
  obtain ⟨g₁, hg₁, h₁, hh₁, hw₁, rfl⟩ := hx
  obtain ⟨g₂, hg₂, h₂, hh₂, hw₂, rfl⟩ := hy
  have n1 : ‖h₁‖ = 1 := by
    have h3 := congrArg (fun r : ℝ≥0 => (r : ℝ)) (show ‖h₁‖₊ = 1 from hw₁); simpa using h3
  have n2 : ‖h₂‖ = 1 := by
    have h3 := congrArg (fun r : ℝ≥0 => (r : ℝ)) (show ‖h₂‖₊ = 1 from hw₂); simpa using h3
  have ng : ‖g₂‖ = 1 := by rw [norm_div, n2, div_one] at h1; exact h1
  refine ⟨g₁ * h₂, mul_mem hg₁ hh₂, h₁ * g₂, mul_mem hh₁ hg₂, ?_, div_div_div_eq _ _ _ _⟩
  show ‖h₁ * g₂‖₊ = 1
  exact NNReal.eq (by simp [n1, ng])

end SpecializationNorms

open Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.SpecializationNorms in
theorem chartRingMapsIntoHenselization : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.ChartRingMapsIntoHenselization (X := X) (Y := Y) := by
  intro Z j hj D H₀ hc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hB, hC, -, -, -, -, -, -, hH₀⟩ := hc
  obtain ⟨H, hH⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.SpecializationNorms.exists_finset_map_affineModel_mem_centerSubalgebra Z H₀ hH₀
  refine ⟨H, fun c ϑ C' S hG hn f hf => ?_⟩
  obtain ⟨hT, hCR, -, -, -, -, -, hS⟩ := hG
  have hgen := hH ϑ hn
  have h1 : (f : Ω) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Z.A₁ := by rw [← Z.hA₁.2]; exact hf
  obtain ⟨g, hg, h, hh, hw, he⟩ := h1
  have hC1 : ∀ y ∈ Z.A₁, y ∈ X.C₁.R := fun y hy => by
    have : y ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Z.A₁ := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.le_centerSubalgebra Z.A₁ hy
    rw [← Z.hA₁.2] at this; exact this
  let g' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b := ⟨g, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_adjoinParams_of_mem_thirdChart Z (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_thirdChart_ring X (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_secondChart_ring X (hC1 g hg)))⟩
  let h' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b := ⟨h, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_adjoinParams_of_mem_thirdChart Z (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_thirdChart_ring X (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_secondChart_ring X (hC1 h hh)))⟩
  have nh : ‖h‖ = 1 := by
    have h3 := congrArg (fun r : ℝ≥0 => (r : ℝ)) (show ‖h‖₊ = 1 from hw); simpa using h3
  have h0 : h ≠ 0 := fun h0 => by rw [h0, norm_zero] at nh; exact zero_ne_one nh
  have nth : ‖ϑ h'‖ = 1 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.SpecializationNorms.norm_apply_eq_one_of_isSpecialization Z hj hT h' (hC1 h hh) nh
  have hrel : f * h' = g' := Subtype.ext (by
    show (f : Ω) * h = g
    rw [he, div_mul_cancel₀ _ h0])
  have ef : ϑ f = ϑ g' / ϑ h' := by
    have h0'' : ϑ h' ≠ 0 := fun e => by rw [e, norm_zero] at nth; exact zero_ne_one nth
    rw [eq_div_iff h0'', ← map_mul, hrel]
  have hm : ϑ f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) ((fun f => ϑ f) '' (H₀ : Set _))) := by
    rw [ef]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.SpecializationNorms.div_mem_of_norm_eq_one (hgen g' hg) (hgen h' hh) nth
  have hR : ϑ f ∈ C'.R := by
    have : ϑ f ∈ (C'.R : Set Ω) := by rw [hCR]; exact hm
    exact this
  rw [← SetLike.mem_coe, hS]
  exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra.mem_localHenselization hR

end PushMapsBall
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases

import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.ShiftedParameters.MonomialNormEstimates
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.ChartRingIntoHenselization
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.CenteredPointLyingOverTheta
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ExtensionEmbeddingVariables
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsOnto
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.NormOneElements

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem exists_finset_mem_centerSubalgebra_of_isSpecialization [CompleteSpace Ω] (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (H₀ : Finset (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b))
    (hH₀ : (Z.R₁.R : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) ((fun f => Z.Qb f) '' (H₀ : Set _))))
    (hvR : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i ∈ Z.R₁.R) :
    ∃ H : Finset (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b), ∀ (c : Fin X.e → Polynomial k) (ϑ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω),
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.IsSpecialization Z j c ϑ → (∀ h ∈ H, ‖ϑ h‖ = ‖Z.Qb h‖) →
      (∀ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R →
        ϑ f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) ((fun f => ϑ f) '' (H₀ : Set _)))) ∧
      ∀ i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) ((fun f => ϑ f) '' (H₀ : Set _))) := by
  classical
  obtain ⟨H1, hH1⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.SpecializationNorms.exists_finset_map_affineModel_mem_centerSubalgebra Z H₀ hH₀
  have keyv : ∀ i : Fin (Z.m + 1), ∃ g' h' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b, g' ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (H₀ : Set _) ∧
      h' ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (H₀ : Set _) ∧ ‖Z.Qb h'‖ = 1 ∧
      (⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility.variables_mem_adjoinParams Z i⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) * h' = g' := by
    intro i
    have hc : Z.Qb ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility.variables_mem_adjoinParams Z i⟩ ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)
        (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) ((fun f => Z.Qb f) '' (H₀ : Set _))) := by
      rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility.extensionEmbedding_variables Z i _ rfl, ← hH₀]; exact hvR i
    obtain ⟨g, hg, h, hh, hw, he⟩ := hc
    have e : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) ((fun f => Z.Qb f) '' (H₀ : Set _)) =
        (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (H₀ : Set (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b))).map (Z.Qb.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))) :=
      (AlgHom.map_adjoin (Z.Qb.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))) _).symm
    rw [e] at hg hh
    obtain ⟨g', hg', (rfl : Z.Qb g' = g)⟩ := hg
    obtain ⟨h', hh', (rfl : Z.Qb h' = h)⟩ := hh
    have hn : ‖Z.Qb h'‖ = 1 := by
      have h2 : ‖Z.Qb h'‖₊ = 1 := hw
      have h3 := congrArg (fun r : ℝ≥0 => (r : ℝ)) h2
      simpa using h3
    refine ⟨g', h', hg', hh', hn, ?_⟩
    have h0 : Z.Qb h' ≠ 0 := fun h0 => by rw [h0, norm_zero] at hn; exact zero_ne_one hn
    apply Z.Qb.toRingHom.injective
    show Z.Qb (_ * h') = Z.Qb g'
    rw [map_mul, he]
    exact div_mul_cancel₀ (Z.Qb g') h0
  choose gv hv hgv hhv hnv hrelv using keyv
  refine ⟨H1 ∪ Finset.univ.image hv, fun c ϑ hT hn => ?_⟩
  have hn1 : ∀ h ∈ H1, ‖ϑ h‖ = ‖Z.Qb h‖ := fun h hh => hn h (Finset.mem_union_left _ hh)
  have hgen := hH1 ϑ hn1
  set B := Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) ((fun f => ϑ f) '' (H₀ : Set (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b))) with hBdef
  have eB : B = (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (H₀ : Set (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b))).map (ϑ.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))) :=
    (AlgHom.map_adjoin (ϑ.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))) _).symm
  have memB : ∀ y ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (H₀ : Set (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b)), ϑ y ∈ B := fun y hy => by
    rw [eB]; exact ⟨y, hy, rfl⟩
  refine ⟨fun f hf => ?_, fun i => ?_⟩
  · have h1 : (f : Ω) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Z.A₁ := by rw [← Z.hA₁.2]; exact hf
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
    rw [ef]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.SpecializationNorms.div_mem_of_norm_eq_one (hgen g' hg) (hgen h' hh) nth
  · have hvϑ : ϑ ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility.variables_mem_adjoinParams Z i⟩ = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i := hT.2.2.2 i _ rfl
    have hn2 : ‖ϑ (hv i)‖ = 1 :=
      (hn _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).trans (hnv i)
    have h0 : ϑ (hv i) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hn2; exact zero_ne_one hn2
    refine ⟨ϑ (gv i), memB _ (hgv i), ϑ (hv i), memB _ (hhv i), ?_, ?_⟩
    · have : ‖ϑ (hv i)‖₊ = 1 := NNReal.eq (by simpa using hn2)
      exact this
    · rw [← hvϑ, eq_div_iff h0, ← map_mul, hrelv i]

theorem isInUnitBall_val {L : IntermediateField k Ω} (C' : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsInUnitBall (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) S C'.x S.val := by
  refine ⟨fun f => ?_, fun i f _ => ?_⟩
  · simp
  · simp only [Subalgebra.coe_val, sub_self, map_zero]
    exact (Valuation.pos_iff _).2 (C'.boundaryCoord_ne_zero i)

theorem mem_level_two_of_dynamicsHypotheses (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (D : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ThetaDynamics (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) (Fin X.e → Ω)) (H₀ : Finset (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b))
    (hC : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.DynamicsHypotheses Z D H₀) (c : Fin X.e → Polynomial k) (hc1 : ∀ i n, ‖algebraMap k Ω ((c i).coeff n)‖ ≤ 1) (ϑ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω)
    (hϑS : ∀ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → ϑ f ∈ S) (hvS : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i ∈ S)
    (hid : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.IsPointOver Z ϑ S S.val (D.Θ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.specializedParam Z j c (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z)) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z)))
    (P₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) (hP₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.IsPointOver Z ϑ S S.val P₀) (hR2 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.IsRestrictionOfPoint X P₀.1)
    (hP₀a : ∀ i (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a), (f : Ω) = a i → P₀.1 f = a i)
    (Q'' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) (hb : D.b1 (D.Θ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.shiftedParameter Z j c) P₀) Q'') :
    Q''.1 ∈ X.Lev 2 ∧ P₀.1 ∈ X.Lev 2 ∧ (∀ i, ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.shiftedParameter Z j c i‖₊ ≤ X.ρ) ∧ P₀.2 = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z := by
  obtain ⟨hLev, hΘ, -, -, hE0, hE1, hGen, hb1, hsmall, -, hB, -⟩ := hC
  have hE : D.E0 (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z) := hE0 ▸ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility.isConjugateOfIdentity_identityPoint Z
  have hG : D.Gen (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.baseParam Y) := hGen ▸ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.isGenericParameter_identityPoint Z
  have h6 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z ∈ D.Lev 6 := D.E0_lev _ hE
  have h3 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z ∈ D.Lev 3 := D.lev_anti _ (D.lev_anti _ (D.lev_anti _ h6))
  have h1 : (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z).1 ∈ X.Lev 1 := by
    have h1' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z ∈ D.Lev 1 := D.lev_anti _ (D.lev_anti _ h3)
    rw [hLev] at h1'; exact h1'.1
  have hlc : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.specializedParam Z j c (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z) ∈ D.small := (hsmall _).2 (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.SpecializedParamRadius.nnnorm_specializedParam_identityPoint_le_radius Z hj c hc1)
  have hs0 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.baseParam Y ∈ D.small := D.gen_small _ _ hG
  have hcpr : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.shiftedParameter Z j c ∈ D.small := D.small.sub_mem hs0 hlc
  have heq : D.Θ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.specializedParam Z j c (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z)) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z) = P₀ := by
    apply Prod.ext
    · apply Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.productChartRing_algHom_ext X.C₁ a
      · intro f hf
        have hfK : (f : Ω) ∈ K := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_of_mem_chart_ring X.C₁ hf
        let F : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b := ⟨f, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.le_adjoinParams_adjoinParams Z hfK⟩
        let z : S := ⟨ϑ F, hϑS F hf⟩
        rw [hid.1 F f z hf rfl rfl, hP₀.1 F f z hf rfl rfl]
      · intro i f hf
        rw [hP₀a i f hf, hΘ]
        show X.mΘ true (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.specializedParam Z j c (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z)) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z).1 f = a i
        rw [(X.map_apply_eq_of_eq_param _ h1 i f hf).1 true _ ((hsmall _).1 hlc)]
        exact hf
    · funext i
      rw [hΘ]
      exact (hP₀.2.2 i ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i, hvS i⟩ rfl).symm
  have hcl : D.Close (D.Θ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.shiftedParameter Z j c) P₀) (D.Θ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.baseParam Y) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z)) := by
    have := D.close_add _ hlc _ hcpr _ h3
    rwa [heq, show Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.specializedParam Z j c (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z) + Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.shiftedParameter Z j c = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.baseParam Y by simp [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.shiftedParameter]] at this
  have hQ : D.E1 (D.Θ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.baseParam Y) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z)) := D.gen_E1 _ _ hE hG
  have hbb := D.b1_ball _ _ _ hQ (D.b1_equiv.refl _) (D.close_symm _ _ hcl)
  have hb' : D.b1 (D.Θ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.baseParam Y) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z)) Q'' := D.b1_equiv.trans hbb hb
  have hQ6 : Q'' ∈ D.Lev 6 := D.b1_lev _ _ hQ hb'
  rw [hLev] at hQ6
  refine ⟨X.lev_anti _ (X.lev_anti _ (X.lev_anti _ (X.lev_anti _ hQ6.1))),
    X.lev_anti _ (X.lev_anti _ (X.lev_anti _ (X.lev_anti _ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.mem_level_six_of_isRestrictionOfPoint hR2)))),
    (hsmall _).1 hcpr, ?_⟩
  funext i
  exact hP₀.2.2 i ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i, hvS i⟩ rfl

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsOnto

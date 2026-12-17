import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.GaussTuples.ValueField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GenericPushProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AppendedGaussTuples
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleAppend
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleOfNear
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace GenericPush
namespace GenericParameterValueField
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem isGaussTuple_of_le {F L : IntermediateField k Ω} (h : F ≤ L) {m : ℕ} {x : Fin m → Ω} {r : Fin m → ℝ≥0}
    (hG : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L.val x r) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) F.val x r := by
  refine ⟨hG.1, fun p d => ?_⟩
  have h1 := hG.2 (MvPolynomial.map ((IntermediateField.inclusion h : F →ₐ[k] L) : F →+* L) p) d
  rw [coeff_map, eval₂_map] at h1
  exact h1

theorem append_one_one (m : ℕ) : (Fin.append (1 : Fin m → ℝ≥0) (1 : Fin m → ℝ≥0)) = 1 := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]; rfl
  · rw [Fin.append_right]; rfl

theorem append_comp_finAddFlip {m : ℕ} (x y : Fin m → Ω) : Fin.append x y ∘ finAddFlip = Fin.append y x := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Function.comp_apply, finAddFlip_apply_castAdd, Fin.append_right, Fin.append_left]
  · rw [Function.comp_apply, finAddFlip_apply_natAdd, Fin.append_left, Fin.append_right]

theorem adjoin_range_fg {m : ℕ} (x : Fin m → Ω) : (adjoin k (Set.range x)).FG :=
  fg_adjoin_of_finite (Set.finite_range _)

theorem isGaussTuple_sub_of_mem_of_norm_le_one {L : IntermediateField k Ω} {m : ℕ} {y z : Fin m → Ω} (hy : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L.val y 1)
    (hz : ∀ i, z i ∈ L) (hz1 : ∀ i, ‖z i‖ ≤ 1) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L.val (fun i => y i - z i) 1 := by
  have h := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart.isGaussTuple_add hy (fun i => (⟨-(z i), neg_mem (hz i)⟩ : L)) (fun i => by
    simpa using hz1 i)
  have e : (fun i => y i - z i) = fun i => y i + (((⟨-(z i), neg_mem (hz i)⟩ : L)) : Ω) := by
    funext i; simp [sub_eq_add_neg]
  rw [e]; exact h

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem isGenericParameter_sub_theta (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (P : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) (s t : Fin X.e → Ω) (hs : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.IsGenericParameter Z P s) (L : IntermediateField k Ω)
    (hF : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.valueField Z (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.theta Z true s P) ≤ L) (hsL : ∀ i, s i * P.2 0 ∈ L) (hy : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L.val (fun i => t i * P.2 0) 1) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.IsGenericParameter Z (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.theta Z true s P) (t - s) := by
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.isGenericParameter_of_isGaussTuple Z (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.theta Z true s P) L hF hs.1 (t - s) ?_
  have h := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.isGaussTuple_sub_of_mem_of_norm_le_one hy hsL hs.2.1
  have e : (fun i => (t - s) i * (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.theta Z true s P).2 0) = fun i => t i * P.2 0 - s i * P.2 0 := by
    funext i; simp only [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.theta, Pi.sub_apply]; ring
  rw [e]; exact h

theorem exists_isometric_aut_swap_gaussTuple (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (P : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) (s : Fin X.e → Ω) (hs : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.IsGenericParameter Z P s) (y : Fin X.e → Ω)
    (L : IntermediateField k Ω) (hL : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.valueField Z P ⊔ adjoin k (Set.range (fun i => s i * P.2 0)) ≤ L)
    (hy : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L.val y 1) :
    ∃ ι : Ω ≃ₐ[k] Ω, (∀ z, ‖ι z‖ = ‖z‖) ∧ (∀ z ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.valueField Z P, ι z = z) ∧ (∀ i, ι (s i * P.2 0) = y i) ∧
      ∀ i, ι (y i) = s i * P.2 0 := by
  have h1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.valueField Z P).val (Fin.append (fun i => s i * P.2 0) y) 1 := by
    have := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.isGaussTuple_append (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.isGaussTuple_of_isGenericParameter Z P s hs) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.isGaussTuple_of_le hL hy)
    rwa [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.append_one_one] at this
  have h2 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.valueField Z P).val (Fin.append y (fun i => s i * P.2 0)) 1 := by
    have := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ApproximableElements.isGaussTuple_comp_perm h1 finAddFlip
    rwa [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.append_comp_finAddFlip] at this
  obtain ⟨ι, hι, hιF, hιx⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.exists_isometry_extending_isGaussTuple hB (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.trdeg_valueField_lt_alephZero Z P) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.valueField Z P).val (fun _ => rfl) _ _ h1 h2
  refine ⟨ι, hι, fun z hz => hιF ⟨z, hz⟩, fun i => ?_, fun i => ?_⟩
  · have := hιx (Fin.castAdd X.e i); rwa [Fin.append_left, Fin.append_left] at this
  · have := hιx (Fin.natAdd X.e i); rwa [Fin.append_right, Fin.append_right] at this

end
end GenericParameterValueField
noncomputable section
open Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem existsCommonGenericParam_of_isLargeExtension [CompleteSpace Ω] [IsAlgClosed Ω] (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ExistsCommonGenericParam Z := by
  intro P s s' hP hs hs'
  obtain ⟨j, hj, -, hP1, -⟩ := hP
  have hC2 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.PointsUnderAutomorphisms.IsRestrictionOfPoint X P.1 :=
    ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.productChartRing_firstChart_le_secondChart, _, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.isCentredPoint_of_isometry hB Y X.C₂ j hj, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.eq_comp_inclusion_of_apply_eq Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.productChartRing_firstChart_le_secondChart P.1 (j : Ω →ₐ[k] Ω) hP1⟩
  set L := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.valueField Z P ⊔ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.valueField Z (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.theta Z true s P) ⊔ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.valueField Z (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.theta Z true s' P) ⊔ adjoin k (Set.range (fun i => s i * P.2 0)) ⊔
    adjoin k (Set.range (fun i => s' i * P.2 0)) with hLdef
  have htr : Algebra.trdeg k L < Cardinal.aleph0 :=
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding.trdeg_sup_finite_of_fg _ _ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding.trdeg_sup_finite_of_fg _ _ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding.trdeg_sup_finite_of_fg _ _ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding.trdeg_sup_finite_of_fg _ _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.trdeg_valueField_lt_alephZero Z P)
      (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.valueField_fg Z _)) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.valueField_fg Z _)) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.adjoin_range_fg _)) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.adjoin_range_fg _)
  obtain ⟨y, hy⟩ := hB.gauss L htr X.e 1 (fun _ => one_pos)
  have hF0 : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.valueField Z P ≤ L := le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))
  have hF1 : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.valueField Z (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.theta Z true s P) ≤ L := le_sup_right.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))
  have hF2 : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.valueField Z (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.theta Z true s' P) ≤ L := le_sup_right.trans (le_sup_left.trans le_sup_left)
  have hSL : adjoin k (Set.range (fun i => s i * P.2 0)) ≤ L := le_sup_right.trans le_sup_left
  have hS'L : adjoin k (Set.range (fun i => s' i * P.2 0)) ≤ L := le_sup_right
  have hsL : ∀ i, s i * P.2 0 ∈ L := fun i => hSL (subset_adjoin k _ ⟨i, rfl⟩)
  have hs'L : ∀ i, s' i * P.2 0 ∈ L := fun i => hS'L (subset_adjoin k _ ⟨i, rfl⟩)
  have hu : ∀ i : Fin X.e, P.2 0 ≠ 0 := fun i h0 => by
    have := (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.norm_le_norm_eval₂_of_isGaussTuple (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.isGaussTuple_of_isGenericParameter Z P s hs)).1 i
    rw [h0, mul_zero, norm_zero] at this
    simp at this
  have htu : (fun i => y i / P.2 0 * P.2 0) = y := funext fun i => div_mul_cancel₀ _ (hu i)
  have hyt : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L.val (fun i => (fun i => y i / P.2 0) i * P.2 0) 1 := by
    show Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L.val (fun i => y i / P.2 0 * P.2 0) 1
    rw [htu]; exact hy
  refine ⟨fun i => y i / P.2 0, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.isGenericParameter_of_isGaussTuple Z P L hF0 hs.1 _ hyt, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.isGenericParameter_sub_theta Z P s _ hs L hF1 hsL hyt,
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.isGenericParameter_sub_theta Z P s' _ hs' L hF2 hs'L hyt, ?_⟩
  obtain ⟨ι, hι, hιF, hιs, hιy⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.exists_isometric_aut_swap_gaussTuple hB Z P s hs y L (sup_le hF0 hSL) hy
  have hιu : ι (P.2 0) = P.2 0 := hιF _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.snd_apply_mem_valueField Z P 0)
  have hιs' : ∀ i, ι (s i) = y i / P.2 0 := fun i => by
    have := hιs i; rw [map_mul, hιu] at this; exact eq_div_of_mul_eq (hu i) this
  have hιt : ∀ i, ι (y i / P.2 0) = s i := fun i => by
    rw [map_div₀, hιy, hιu]; exact mul_div_cancel_right₀ _ (hu i)
  have hsρ : ∀ i, ‖s i‖₊ ≤ X.ρ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_closedBallSubgroup_of_isGenericParameter Z P s hs
  have e := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.PointsUnderAutomorphisms.aut_comp_letterMove ι hι P.1 hC2 true s hsρ
  have hP1' : ((ι : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comp P.1 = P.1 :=
    AlgHom.ext fun f => hιF _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.fst_apply_mem_valueField Z P f)
  have hst : (fun i => ι (s i)) = fun i => y i / P.2 0 := funext hιs'
  rw [hP1', hst] at e
  have hg : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.PointsUnderAutomorphisms.mapPointByAut Z ι (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.theta Z true s P) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.theta Z true (fun i => y i / P.2 0) P := by
    show (((ι : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comp (X.mΘ true s P.1),
      fun i => ι (P.2 i)) = (X.mΘ true _ P.1, P.2)
    exact Prod.ext e (funext fun i => hιF _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.snd_apply_mem_valueField Z P i))
  have h4 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.isGenericParameter_mapPointByAut Z _ ι hι _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.isGenericParameter_sub_theta Z P s _ hs L hF1 hsL hyt)
  rw [hg] at h4
  have e4 : (fun i => ι (((fun i => y i / P.2 0) - s) i)) = s - fun i => y i / P.2 0 := funext fun i => by
    simp only [Pi.sub_apply, map_sub, hιt, hιs']
  rw [e4] at h4
  exact h4

end
end GenericPush
end BallDynamics
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases

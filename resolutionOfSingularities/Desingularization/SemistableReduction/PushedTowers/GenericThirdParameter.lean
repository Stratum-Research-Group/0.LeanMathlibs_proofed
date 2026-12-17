import Desingularization.SemistableReduction.PushedTowers.ValueField
import Desingularization.SemistableReduction.StableCharts.GenericDynamicsAxioms
import Desingularization.SemistableReduction.StableCharts.ApproximableAppend
import Desingularization.SemistableReduction.StableCharts.AppendExponents
import Desingularization.SemistableReduction.StableCharts.NearExtensionGaussTuple
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace GenericShiftDynamics
namespace GenericParameterValueField
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem isGaussTuple_of_le {F L : IntermediateField k Ω} (h : F ≤ L) {m : ℕ} {x : Fin m → Ω} {r : Fin m → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) L.val x r) : IsGaussTuple (normValuation Ω) F.val x r := by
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

theorem isGaussTuple_sub {L : IntermediateField k Ω} {m : ℕ} {y z : Fin m → Ω} (hy : IsGaussTuple (normValuation Ω) L.val y 1)
    (hz : ∀ i, z i ∈ L) (hz1 : ∀ i, ‖z i‖ ≤ 1) : IsGaussTuple (normValuation Ω) L.val (fun i => y i - z i) 1 := by
  have h := ProductChartPushforward.ThetaPushExtension.isGaussTuple_add_of_norm_le hy (fun i => (⟨-(z i), neg_mem (hz i)⟩ : L)) (fun i => by
    simpa using hz1 i)
  have e : (fun i => y i - z i) = fun i => y i + (((⟨-(z i), neg_mem (hz i)⟩ : L)) : Ω) := by
    funext i; simp [sub_eq_add_neg]
  rw [e]; exact h

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem isGenericParameter_actParameter_sub (Z : LaterGaussExtension Y) (P : Point Z) (s t : Fin X.e → Ω) (hs : IsGenericParameter Z P s) (L : IntermediateField k Ω)
    (hF : valueField Z (actParameter Z true s P) ≤ L) (hsL : ∀ i, s i * P.2 0 ∈ L) (hy : IsGaussTuple (normValuation Ω) L.val (fun i => t i * P.2 0) 1) :
    IsGenericParameter Z (actParameter Z true s P) (t - s) := by
  refine isGenericParameter_of_isGaussTuple Z (actParameter Z true s P) L hF hs.1 (t - s) ?_
  have h := isGaussTuple_sub hy hsL hs.2.1
  have e : (fun i => (t - s) i * (actParameter Z true s P).2 0) = fun i => t i * P.2 0 - s i * P.2 0 := by
    funext i; simp only [actParameter, Pi.sub_apply]; ring
  rw [e]; exact h

theorem exists_isometric_algEquiv_swap (hB : LargeField k Ω) (Z : LaterGaussExtension Y) (P : Point Z) (s : Fin X.e → Ω) (hs : IsGenericParameter Z P s) (y : Fin X.e → Ω)
    (L : IntermediateField k Ω) (hL : valueField Z P ⊔ adjoin k (Set.range (fun i => s i * P.2 0)) ≤ L)
    (hy : IsGaussTuple (normValuation Ω) L.val y 1) :
    ∃ ι : Ω ≃ₐ[k] Ω, (∀ z, ‖ι z‖ = ‖z‖) ∧ (∀ z ∈ valueField Z P, ι z = z) ∧ (∀ i, ι (s i * P.2 0) = y i) ∧
      ∀ i, ι (y i) = s i * P.2 0 := by
  have h1 : IsGaussTuple (normValuation Ω) (valueField Z P).val (Fin.append (fun i => s i * P.2 0) y) 1 := by
    have := ProductChartPushforward.isGaussTuple_append (isGaussTuple_of_isGenericParameter Z P s hs) (isGaussTuple_of_le hL hy)
    rwa [append_one_one] at this
  have h2 : IsGaussTuple (normValuation Ω) (valueField Z P).val (Fin.append y (fun i => s i * P.2 0)) 1 := by
    have := ApproximableElements.isGaussTuple_comp_perm h1 finAddFlip
    rwa [append_comp_finAddFlip] at this
  obtain ⟨ι, hι, hιF, hιx⟩ := exists_isometry_extend_of_isGaussTuple hB (trdeg_valueField_finite Z P) (valueField Z P).val (fun _ => rfl) _ _ h1 h2
  refine ⟨ι, hι, fun z hz => hιF ⟨z, hz⟩, fun i => ?_, fun i => ?_⟩
  · have := hιx (Fin.castAdd X.e i); rwa [Fin.append_left, Fin.append_left] at this
  · have := hιx (Fin.natAdd X.e i); rwa [Fin.append_right, Fin.append_right] at this

end
end GenericParameterValueField
noncomputable section
open Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GenericShiftDynamics.GenericParameterValueField
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem genericThirdParameter_of_largeField [CompleteSpace Ω] [IsAlgClosed Ω] (hB : LargeField k Ω) (Z : LaterGaussExtension Y) : GenericThirdParameter Z := by
  intro P s s' hP hs hs'
  obtain ⟨j, hj, -, hP1, -⟩ := hP
  have hC2 : StableToricRefinement.AutomorphismPoints.IsRestrictionOfSecondChartPoint X P.1 :=
    ⟨productChartRing_firstChart_le_secondChart, _, isCentredPoint_isometry_comp hB Y X.C₂ j hj, eq_comp_inclusion_of_forall_eq productChartRing_firstChart_le_secondChart P.1 (j : Ω →ₐ[k] Ω) hP1⟩
  set L := valueField Z P ⊔ valueField Z (actParameter Z true s P) ⊔ valueField Z (actParameter Z true s' P) ⊔ adjoin k (Set.range (fun i => s i * P.2 0)) ⊔
    adjoin k (Set.range (fun i => s' i * P.2 0)) with hLdef
  have htr : Algebra.trdeg k L < Cardinal.aleph0 :=
    PushedEmbedding.trdeg_sup_finite_of_fg _ _ (PushedEmbedding.trdeg_sup_finite_of_fg _ _ (PushedEmbedding.trdeg_sup_finite_of_fg _ _ (PushedEmbedding.trdeg_sup_finite_of_fg _ _ (trdeg_valueField_finite Z P)
      (valueField_fg Z _)) (valueField_fg Z _)) (adjoin_range_fg _)) (adjoin_range_fg _)
  obtain ⟨y, hy⟩ := hB.gauss L htr X.e 1 (fun _ => one_pos)
  have hF0 : valueField Z P ≤ L := le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))
  have hF1 : valueField Z (actParameter Z true s P) ≤ L := le_sup_right.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))
  have hF2 : valueField Z (actParameter Z true s' P) ≤ L := le_sup_right.trans (le_sup_left.trans le_sup_left)
  have hSL : adjoin k (Set.range (fun i => s i * P.2 0)) ≤ L := le_sup_right.trans le_sup_left
  have hS'L : adjoin k (Set.range (fun i => s' i * P.2 0)) ≤ L := le_sup_right
  have hsL : ∀ i, s i * P.2 0 ∈ L := fun i => hSL (subset_adjoin k _ ⟨i, rfl⟩)
  have hs'L : ∀ i, s' i * P.2 0 ∈ L := fun i => hS'L (subset_adjoin k _ ⟨i, rfl⟩)
  have hu : ∀ i : Fin X.e, P.2 0 ≠ 0 := fun i h0 => by
    have := (Desingularization.SemistableReduction.EquivariantActions.ShiftAction.norm_eq_and_norm_coeff_le_of_isGaussTuple (isGaussTuple_of_isGenericParameter Z P s hs)).1 i
    rw [h0, mul_zero, norm_zero] at this
    simp at this
  have htu : (fun i => y i / P.2 0 * P.2 0) = y := funext fun i => div_mul_cancel₀ _ (hu i)
  have hyt : IsGaussTuple (normValuation Ω) L.val (fun i => (fun i => y i / P.2 0) i * P.2 0) 1 := by
    show IsGaussTuple (normValuation Ω) L.val (fun i => y i / P.2 0 * P.2 0) 1
    rw [htu]; exact hy
  refine ⟨fun i => y i / P.2 0, isGenericParameter_of_isGaussTuple Z P L hF0 hs.1 _ hyt, isGenericParameter_actParameter_sub Z P s _ hs L hF1 hsL hyt,
    isGenericParameter_actParameter_sub Z P s' _ hs' L hF2 hs'L hyt, ?_⟩
  obtain ⟨ι, hι, hιF, hιs, hιy⟩ := exists_isometric_algEquiv_swap hB Z P s hs y L (sup_le hF0 hSL) hy
  have hιu : ι (P.2 0) = P.2 0 := hιF _ (snd_apply_mem_valueField Z P 0)
  have hιs' : ∀ i, ι (s i) = y i / P.2 0 := fun i => by
    have := hιs i; rw [map_mul, hιu] at this; exact eq_div_of_mul_eq (hu i) this
  have hιt : ∀ i, ι (y i / P.2 0) = s i := fun i => by
    rw [map_div₀, hιy, hιu]; exact mul_div_cancel_right₀ _ (hu i)
  have hsρ : ∀ i, ‖s i‖₊ ≤ X.ρ := mem_normBall_of_isGenericParameter Z P s hs
  have e := StableToricRefinement.AutomorphismPoints.comp_letterMove ι hι P.1 hC2 true s hsρ
  have hP1' : (ι : Ω →ₐ[k] Ω).comp P.1 = P.1 := AlgHom.ext fun f => hιF _ (fst_apply_mem_valueField Z P f)
  have hst : (fun i => ι (s i)) = fun i => y i / P.2 0 := funext hιs'
  rw [hP1', hst] at e
  have hg : StableToricRefinement.AutomorphismPoints.autPoint Z ι (actParameter Z true s P) = actParameter Z true (fun i => y i / P.2 0) P := by
    show ((ι : Ω →ₐ[k] Ω).comp (X.mΘ true s P.1), fun i => ι (P.2 i)) = (X.mΘ true _ P.1, P.2)
    exact Prod.ext e (funext fun i => hιF _ (snd_apply_mem_valueField Z P i))
  have h4 := isGenericParameter_autPoint Z _ ι hι _ (isGenericParameter_actParameter_sub Z P s _ hs L hF1 hsL hyt)
  rw [hg] at h4
  have e4 : (fun i => ι (((fun i => y i / P.2 0) - s) i)) = s - fun i => y i / P.2 0 := funext fun i => by
    simp only [Pi.sub_apply, map_sub, hιt, hιs']
  rw [e4] at h4
  exact h4

end
end GenericShiftDynamics
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows

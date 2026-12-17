import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AutomorphismActionOnPoints
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleOfGenericParameter
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleIsometry
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GenericParameters
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.IsometryCentredPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FieldRangeRestrict
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GroupLawEmbeddings
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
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

theorem centerSubalgebra_le_map_comap {T : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} (ψ : T →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (M : IntermediateField k Ω) (B₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω)
    (hT : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B₀ ≤ T) (h : B₀ ≤ ((M.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comap ψ).map T.val) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B₀ ≤ ((M.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comap ψ).map T.val := by
  rintro z ⟨g, hg, l, hl, h1, rfl⟩
  obtain ⟨wg, hwg, rfl⟩ := h hg
  obtain ⟨wl, hwl, rfl⟩ := h hl
  have hne : ((wl : T) : Ω) ≠ 0 := by
    intro h0
    have h3 : (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) ((wl : T) : Ω) = 1 := h1
    rw [h0, map_zero] at h3
    exact zero_ne_one h3
  have hi : ((wl : T) : Ω)⁻¹ ∈ T := hT ⟨1, one_mem _, _, hl, h1, by simp⟩
  let wi : T := ⟨_, hi⟩
  have e1 : wi * wl = 1 := Subtype.ext (by simp [wi, hne])
  have e2 : ψ wi = (ψ wl)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← map_mul, e1, map_one])
  refine ⟨wg * wi, ?_, by simp [wi, div_eq_mul_inv]⟩
  show ψ (wg * wi) ∈ M
  rw [map_mul, e2]
  exact mul_mem hwg (inv_mem hwl)

theorem adjoin_range_productChartRing_fg {K : IntermediateField k Ω} (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) {N : ℕ} (a : Fin N → Ω)
    (ψ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing C a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) : (adjoin k (Set.range ψ)).FG := by
  classical
  obtain ⟨B, hB, hR⟩ := C.aff
  obtain ⟨G, hG⟩ := hB.1
  have hCB : C.R = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B := SetLike.ext' hR
  have hBC : B ≤ C.R := hCB ▸ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.PointsUnderAutomorphisms.le_centerSubalgebra B
  have hCRa : C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range a) ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing C a := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.PointsUnderAutomorphisms.le_centerSubalgebra _
  have hCa : C.R ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing C a := le_sup_left.trans hCRa
  have haa : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range a) ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing C a := le_sup_right.trans hCRa
  let f : Ω → Ω := fun z => if h : z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing C a then ψ ⟨z, h⟩ else 0
  have hf : ∀ z (h : z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing C a), f z = ψ ⟨z, h⟩ := fun z h => dif_pos h
  set M : IntermediateField k Ω := adjoin k (f '' ((G : Set Ω) ∪ Set.range a)) with hM
  have hfin : (f '' ((G : Set Ω) ∪ Set.range a)).Finite :=
    ((G.finite_toSet).union (Set.finite_range a)).image f
  set S₀ := ((M.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comap ψ).map (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing C a).val with hS₀
  have hgen : ∀ z (h : z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing C a), z ∈ (G : Set Ω) ∪ Set.range a → z ∈ S₀ := fun z h hz =>
    ⟨⟨z, h⟩, subset_adjoin k _ ⟨z, hz, hf z h⟩, rfl⟩
  have hBS : B ≤ S₀ := by
    rw [← hG]
    refine Algebra.adjoin_le fun g hg => hgen g ?_ (Or.inl hg)
    exact hCa (hBC (hG ▸ Algebra.subset_adjoin hg))
  have hCS : C.R ≤ S₀ := by
    rw [hCB]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.centerSubalgebra_le_map_comap ψ M B (hCB ▸ hCa) hBS
  have haS : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range a) ≤ S₀ := Algebra.adjoin_le fun z hz =>
    hgen z (haa (Algebra.subset_adjoin hz)) (Or.inr hz)
  have hRS : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing C a ≤ S₀ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.centerSubalgebra_le_map_comap ψ M _ le_rfl (sup_le hCS haS)
  have hall : ∀ z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing C a, ψ z ∈ M := fun z => by
    obtain ⟨w, hw, e⟩ := hRS z.2
    have : w = z := Subtype.ext e
    rw [← this]; exact hw
  have e : adjoin k (Set.range ψ) = M := by
    refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin_le_iff.2 ?_)
    · rintro _ ⟨z, rfl⟩; exact hall z
    · rintro _ ⟨z, hz, rfl⟩
      rcases hz with hz | ⟨i, rfl⟩
      · have h : z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing C a := hCa (hBC (hG ▸ Algebra.subset_adjoin hz))
        rw [hf z h]; exact subset_adjoin k _ ⟨_, rfl⟩
      · rw [hf _ (haa (Algebra.subset_adjoin ⟨i, rfl⟩))]; exact subset_adjoin k _ ⟨_, rfl⟩
  rw [e]
  exact fg_adjoin_of_finite hfin

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

def valueField (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (P : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) : IntermediateField k Ω :=
  adjoin k (Set.range P.1) ⊔ adjoin k (Set.range P.2)

theorem valueField_fg (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (P : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) : (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.valueField Z P).FG :=
  fg_sup (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.adjoin_range_productChartRing_fg X.C₁ a P.1) (fg_adjoin_of_finite (Set.finite_range _))

theorem trdeg_valueField_lt_alephZero (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (P : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) : Algebra.trdeg k (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.valueField Z P) < Cardinal.aleph0 := by
  have hle : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.valueField Z P ≤ K ⊔ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.valueField Z P := le_sup_right
  have hinj : Function.Injective (IntermediateField.inclusion hle) := RingHom.injective _
  have h1 : Algebra.trdeg k (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.valueField Z P) ≤ Algebra.trdeg k (K ⊔ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.valueField Z P : IntermediateField k Ω) :=
    trdeg_le_of_injective _ hinj
  exact h1.trans_lt (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding.trdeg_sup_finite_of_fg K _ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EventuallyOnCharts.trdeg_finite_of_chart X.C₁) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.valueField_fg Z P))

theorem fst_apply_mem_valueField (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (P : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a) : P.1 f ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.valueField Z P :=
  (le_sup_left : _ ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.valueField Z P) (subset_adjoin k _ ⟨f, rfl⟩)

theorem snd_apply_mem_valueField (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (P : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) (i : Fin (Z.m + 1)) : P.2 i ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.valueField Z P :=
  (le_sup_right : _ ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.valueField Z P) (subset_adjoin k _ ⟨i, rfl⟩)

theorem eval₂_mem_valueField (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (P : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) (q : MvPolynomial (Fin (Z.m + 1)) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a)) :
    eval₂ (P.1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a →+* Ω) P.2 q ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.valueField Z P := by
  induction q using MvPolynomial.induction_on with
  | C r => rw [eval₂_C]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.fst_apply_mem_valueField Z P r
  | add p q hp hq => rw [eval₂_add]; exact add_mem hp hq
  | mul_X p i hp => rw [eval₂_mul, eval₂_X]; exact mul_mem hp (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.snd_apply_mem_valueField Z P i)

theorem valueField_le_valueField (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (P : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.valueField Z P ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.valueField Z P :=
  sup_le (adjoin_le_iff.2 (by rintro _ ⟨f, rfl⟩; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.apply_fst_mem_closure_valueRing Z P f))
    (adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.apply_snd_mem_closure_valueRing Z P i))

theorem isGaussTuple_of_isGenericParameter (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (P : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) (s : Fin X.e → Ω) (hgen : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.IsGenericParameter Z P s) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.valueField Z P).val (fun i => s i * P.2 0) 1 :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.isGaussTuple_of_norm_coeff_le _ _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.valueRing Z P) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.ValueRing.norm_coeff_le_norm_eval_valueRing Z P s hgen) hgen.2.1 (fun f => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.valueField_le_valueField Z P f.2)

theorem isGenericParameter_of_isGaussTuple (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (P : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) (M : IntermediateField k Ω) (hM : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.valueField Z P ≤ M)
    (h0 : ‖P.2 0‖ = ‖Y.u‖) (c : Fin X.e → Ω) (hG : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) M.val (fun i => c i * P.2 0) 1) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.IsGenericParameter Z P c := by
  have hn := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.norm_le_norm_eval₂_of_isGaussTuple hG
  have h1 : ∀ i, ‖c i * P.2 0‖ = 1 := fun i => by rw [hn.1 i]; simp
  refine ⟨h0, fun i => (h1 i).le, fun q d => ?_⟩
  let φ : MvPolynomial (Fin (Z.m + 1)) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a) →+* M :=
    (eval₂Hom (P.1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a →+* Ω) P.2).codRestrict M (fun q => hM (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericParameterValueField.eval₂_mem_valueField Z P q))
  have h := hn.2 (q.map φ) d
  have e1 : (M.val : M →+* Ω).comp φ = eval₂Hom (P.1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a →+* Ω) P.2 := RingHom.ext fun _ => rfl
  rw [coeff_map, eval₂_map, e1] at h
  have hp : ‖∏ i, (c i * P.2 0) ^ d i‖ = 1 := by
    rw [norm_prod]; exact Finset.prod_eq_one fun i _ => by rw [norm_pow, h1, one_pow]
  rw [hp, mul_one] at h
  exact h

theorem isGenericParameter_mapPointByAut (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (P : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) (ι : Ω ≃ₐ[k] Ω) (hι : ∀ z, ‖ι z‖ = ‖z‖) (c : Fin X.e → Ω)
    (hgen : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.IsGenericParameter Z P c) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.IsGenericParameter Z (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.PointsUnderAutomorphisms.mapPointByAut Z ι P) (fun i => ι (c i)) := by
  obtain ⟨h0, h1, h2⟩ := hgen
  have e : ((ι : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (eval₂Hom (P.1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a →+* Ω) P.2) =
      eval₂Hom (((((ι : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comp P.1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω)) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a →+* Ω) (fun i => ι (P.2 i)) := by
    ext r <;> simp
  refine ⟨by simp only [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.PointsUnderAutomorphisms.mapPointByAut]; rw [hι]; exact h0, fun i => ?_, fun q d => ?_⟩
  · simp only [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.PointsUnderAutomorphisms.mapPointByAut]; rw [← map_mul, hι]; exact h1 i
  · have h := h2 q d
    have e1 := RingHom.congr_fun e (q.coeff d)
    have e2 : eval₂ (eval₂Hom (((((ι : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comp P.1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω)) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a →+* Ω)
        (fun i => ι (P.2 i))) (fun i => ι (c i) * ι (P.2 0)) q =
        ι (eval₂ (eval₂Hom (P.1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a →+* Ω) P.2) (fun i => c i * P.2 0) q) := by
      have h3 := eval₂_comp_left ((ι : Ω →ₐ[k] Ω) : Ω →+* Ω) (eval₂Hom (P.1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a →+* Ω) P.2)
        (fun i => c i * P.2 0) q
      rw [e] at h3
      refine Eq.trans ?_ h3.symm
      congr 1
      funext i
      simp
    simp only [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.PointsUnderAutomorphisms.mapPointByAut]
    simp only [RingHom.coe_comp, Function.comp_apply, coe_eval₂Hom] at e1
    rw [e2, ← e1]
    exact le_of_eq_of_le (hι _) (le_of_le_of_eq h (hι _).symm)

end
end GenericParameterValueField
end GenericPush
end BallDynamics
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases

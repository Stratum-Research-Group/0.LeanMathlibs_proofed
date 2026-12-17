import Desingularization.SemistableReduction.StableCharts.AutomorphismPoints
import Desingularization.SemistableReduction.StableCharts.GaussTupleOfConjugate
import Desingularization.SemistableReduction.StableCharts.GaussTupleIsometry
import Desingularization.SemistableReduction.StableCharts.GenericParameters
import Desingularization.SemistableReduction.StableCharts.LevelSetOfConjugates
import Desingularization.SemistableReduction.StableCharts.FieldRangeOfGaussTuple
import Desingularization.SemistableReduction.StableCharts.IsometricAlgEquivExtension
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

theorem centerSubalgebra_le_map_comap_of_le {T : Subalgebra k Ω} (ψ : T →ₐ[k] Ω) (M : IntermediateField k Ω) (B₀ : Subalgebra k Ω)
    (hT : localizationAtCenterSubalgebra (normValuation Ω) B₀ ≤ T) (h : B₀ ≤ (M.toSubalgebra.comap ψ).map T.val) :
    localizationAtCenterSubalgebra (normValuation Ω) B₀ ≤ (M.toSubalgebra.comap ψ).map T.val := by
  rintro z ⟨g, hg, l, hl, h1, rfl⟩
  obtain ⟨wg, hwg, rfl⟩ := h hg
  obtain ⟨wl, hwl, rfl⟩ := h hl
  have hne : ((wl : T) : Ω) ≠ 0 := by
    intro h0
    have h3 : (normValuation Ω) ((wl : T) : Ω) = 1 := h1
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

theorem adjoin_range_fg_of_productChartRing {K : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) K) {N : ℕ} (a : Fin N → Ω)
    (ψ : productChartRing C a →ₐ[k] Ω) : (adjoin k (Set.range ψ)).FG := by
  classical
  obtain ⟨B, hB, hR⟩ := C.aff
  obtain ⟨G, hG⟩ := hB.1
  have hCB : C.R = localizationAtCenterSubalgebra (normValuation Ω) B := SetLike.ext' hR
  have hBC : B ≤ C.R := hCB ▸ StableToricRefinement.AutomorphismPoints.le_centerSubalgebra B
  have hCRa : C.R ⊔ Algebra.adjoin k (Set.range a) ≤ productChartRing C a := StableToricRefinement.AutomorphismPoints.le_centerSubalgebra _
  have hCa : C.R ≤ productChartRing C a := le_sup_left.trans hCRa
  have haa : Algebra.adjoin k (Set.range a) ≤ productChartRing C a := le_sup_right.trans hCRa
  let f : Ω → Ω := fun z => if h : z ∈ productChartRing C a then ψ ⟨z, h⟩ else 0
  have hf : ∀ z (h : z ∈ productChartRing C a), f z = ψ ⟨z, h⟩ := fun z h => dif_pos h
  set M : IntermediateField k Ω := adjoin k (f '' ((G : Set Ω) ∪ Set.range a)) with hM
  have hfin : (f '' ((G : Set Ω) ∪ Set.range a)).Finite :=
    ((G.finite_toSet).union (Set.finite_range a)).image f
  set S₀ := (M.toSubalgebra.comap ψ).map (productChartRing C a).val with hS₀
  have hgen : ∀ z (h : z ∈ productChartRing C a), z ∈ (G : Set Ω) ∪ Set.range a → z ∈ S₀ := fun z h hz =>
    ⟨⟨z, h⟩, subset_adjoin k _ ⟨z, hz, hf z h⟩, rfl⟩
  have hBS : B ≤ S₀ := by
    rw [← hG]
    refine Algebra.adjoin_le fun g hg => hgen g ?_ (Or.inl hg)
    exact hCa (hBC (hG ▸ Algebra.subset_adjoin hg))
  have hCS : C.R ≤ S₀ := by
    rw [hCB]
    exact centerSubalgebra_le_map_comap_of_le ψ M B (hCB ▸ hCa) hBS
  have haS : Algebra.adjoin k (Set.range a) ≤ S₀ := Algebra.adjoin_le fun z hz =>
    hgen z (haa (Algebra.subset_adjoin hz)) (Or.inr hz)
  have hRS : productChartRing C a ≤ S₀ := centerSubalgebra_le_map_comap_of_le ψ M _ le_rfl (sup_le hCS haS)
  have hall : ∀ z : productChartRing C a, ψ z ∈ M := fun z => by
    obtain ⟨w, hw, e⟩ := hRS z.2
    have : w = z := Subtype.ext e
    rw [← this]; exact hw
  have e : adjoin k (Set.range ψ) = M := by
    refine le_antisymm (adjoin_le_iff.2 ?_) (adjoin_le_iff.2 ?_)
    · rintro _ ⟨z, rfl⟩; exact hall z
    · rintro _ ⟨z, hz, rfl⟩
      rcases hz with hz | ⟨i, rfl⟩
      · have h : z ∈ productChartRing C a := hCa (hBC (hG ▸ Algebra.subset_adjoin hz))
        rw [hf z h]; exact subset_adjoin k _ ⟨_, rfl⟩
      · rw [hf _ (haa (Algebra.subset_adjoin ⟨i, rfl⟩))]; exact subset_adjoin k _ ⟨_, rfl⟩
  rw [e]
  exact fg_adjoin_of_finite hfin

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

def valueField (Z : LaterGaussExtension Y) (P : Point Z) : IntermediateField k Ω :=
  adjoin k (Set.range P.1) ⊔ adjoin k (Set.range P.2)

theorem valueField_fg (Z : LaterGaussExtension Y) (P : Point Z) : (valueField Z P).FG :=
  fg_sup (adjoin_range_fg_of_productChartRing X.C₁ a P.1) (fg_adjoin_of_finite (Set.finite_range _))

theorem trdeg_valueField_finite (Z : LaterGaussExtension Y) (P : Point Z) : Algebra.trdeg k (valueField Z P) < Cardinal.aleph0 := by
  have hle : valueField Z P ≤ K ⊔ valueField Z P := le_sup_right
  have hinj : Function.Injective (IntermediateField.inclusion hle) := RingHom.injective _
  have h1 : Algebra.trdeg k (valueField Z P) ≤ Algebra.trdeg k (K ⊔ valueField Z P : IntermediateField k Ω) :=
    trdeg_le_of_injective _ hinj
  exact h1.trans_lt (PushedEmbedding.trdeg_sup_finite_of_fg K _ (DominatingCharts.trdeg_finite_of_chart X.C₁) (valueField_fg Z P))

theorem fst_apply_mem_valueField (Z : LaterGaussExtension Y) (P : Point Z) (f : productChartRing X.C₁ a) : P.1 f ∈ valueField Z P :=
  (le_sup_left : _ ≤ valueField Z P) (subset_adjoin k _ ⟨f, rfl⟩)

theorem snd_apply_mem_valueField (Z : LaterGaussExtension Y) (P : Point Z) (i : Fin (Z.m + 1)) : P.2 i ∈ valueField Z P :=
  (le_sup_right : _ ≤ valueField Z P) (subset_adjoin k _ ⟨i, rfl⟩)

theorem eval₂_mem_valueField (Z : LaterGaussExtension Y) (P : Point Z) (q : MvPolynomial (Fin (Z.m + 1)) (productChartRing X.C₁ a)) :
    eval₂ (P.1 : productChartRing X.C₁ a →+* Ω) P.2 q ∈ valueField Z P := by
  induction q using MvPolynomial.induction_on with
  | C r => rw [eval₂_C]; exact fst_apply_mem_valueField Z P r
  | add p q hp hq => rw [eval₂_add]; exact add_mem hp hq
  | mul_X p i hp => rw [eval₂_mul, eval₂_X]; exact mul_mem hp (snd_apply_mem_valueField Z P i)

theorem valueField_le (Z : LaterGaussExtension Y) (P : Point Z) : valueField Z P ≤ ValueRingClosure.valueField Z P :=
  sup_le (adjoin_le_iff.2 (by rintro _ ⟨f, rfl⟩; exact ValueRingClosure.point_fst_mem_closure_valueRing Z P f))
    (adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact ValueRingClosure.point_snd_mem_closure_valueRing Z P i))

theorem isGaussTuple_of_isGenericParameter (Z : LaterGaussExtension Y) (P : Point Z) (s : Fin X.e → Ω) (hgen : IsGenericParameter Z P s) :
    IsGaussTuple (normValuation Ω) (valueField Z P).val (fun i => s i * P.2 0) 1 :=
  ValueRingClosure.isGaussTuple_of_norm_coeff_le _ _ (ValueRingClosure.valueRing Z P) (ValueRingClosure.norm_coeff_le_norm_eval_of_isGenericParameter Z P s hgen) hgen.2.1 (fun f => valueField_le Z P f.2)

theorem isGenericParameter_of_isGaussTuple (Z : LaterGaussExtension Y) (P : Point Z) (M : IntermediateField k Ω) (hM : valueField Z P ≤ M)
    (h0 : ‖P.2 0‖ = ‖Y.u‖) (c : Fin X.e → Ω) (hG : IsGaussTuple (normValuation Ω) M.val (fun i => c i * P.2 0) 1) :
    IsGenericParameter Z P c := by
  have hn := Desingularization.SemistableReduction.EquivariantActions.ShiftAction.norm_eq_and_norm_coeff_le_of_isGaussTuple hG
  have h1 : ∀ i, ‖c i * P.2 0‖ = 1 := fun i => by rw [hn.1 i]; simp
  refine ⟨h0, fun i => (h1 i).le, fun q d => ?_⟩
  let φ : MvPolynomial (Fin (Z.m + 1)) (productChartRing X.C₁ a) →+* M :=
    (eval₂Hom (P.1 : productChartRing X.C₁ a →+* Ω) P.2).codRestrict M (fun q => hM (eval₂_mem_valueField Z P q))
  have h := hn.2 (q.map φ) d
  have e1 : (M.val : M →+* Ω).comp φ = eval₂Hom (P.1 : productChartRing X.C₁ a →+* Ω) P.2 :=
    RingHom.ext fun _ => rfl
  rw [coeff_map, eval₂_map, e1] at h
  have hp : ‖∏ i, (c i * P.2 0) ^ d i‖ = 1 := by
    rw [norm_prod]; exact Finset.prod_eq_one fun i _ => by rw [norm_pow, h1, one_pow]
  rw [hp, mul_one] at h
  exact h

theorem isGenericParameter_autPoint (Z : LaterGaussExtension Y) (P : Point Z) (ι : Ω ≃ₐ[k] Ω) (hι : ∀ z, ‖ι z‖ = ‖z‖) (c : Fin X.e → Ω)
    (hgen : IsGenericParameter Z P c) : IsGenericParameter Z (StableToricRefinement.AutomorphismPoints.autPoint Z ι P) (fun i => ι (c i)) := by
  obtain ⟨h0, h1, h2⟩ := hgen
  have e : ((ι : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (eval₂Hom (P.1 : productChartRing X.C₁ a →+* Ω) P.2) =
      eval₂Hom ((((ι : Ω →ₐ[k] Ω).comp P.1 : productChartRing X.C₁ a →ₐ[k] Ω)) : productChartRing X.C₁ a →+* Ω)
        (fun i => ι (P.2 i)) := by
    ext r <;> simp
  refine ⟨by simp only [StableToricRefinement.AutomorphismPoints.autPoint]; rw [hι]; exact h0, fun i => ?_, fun q d => ?_⟩
  · simp only [StableToricRefinement.AutomorphismPoints.autPoint]; rw [← map_mul, hι]; exact h1 i
  · have h := h2 q d
    have e1 := RingHom.congr_fun e (q.coeff d)
    have e2 : eval₂ (eval₂Hom ((((ι : Ω →ₐ[k] Ω).comp P.1 : productChartRing X.C₁ a →ₐ[k] Ω)) : productChartRing X.C₁ a →+* Ω)
        (fun i => ι (P.2 i))) (fun i => ι (c i) * ι (P.2 0)) q =
        ι (eval₂ (eval₂Hom (P.1 : productChartRing X.C₁ a →+* Ω) P.2) (fun i => c i * P.2 0) q) := by
      have h3 := eval₂_comp_left ((ι : Ω →ₐ[k] Ω) : Ω →+* Ω)
        (eval₂Hom (P.1 : productChartRing X.C₁ a →+* Ω) P.2) (fun i => c i * P.2 0) q
      rw [e] at h3
      refine Eq.trans ?_ h3.symm
      congr 1
      funext i
      simp
    simp only [StableToricRefinement.AutomorphismPoints.autPoint]
    simp only [RingHom.coe_comp, Function.comp_apply, coe_eval₂Hom] at e1
    rw [e2, ← e1]
    exact le_of_eq_of_le (hι _) (le_of_le_of_eq h (hι _).symm)

end
end GenericParameterValueField
end GenericShiftDynamics
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows

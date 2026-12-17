import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.PointEvaluation
import Desingularization.LogResolution.StableChartRefinement.GaussTupleOfVariables
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.DerivationClosure
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace PushedChart
open Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.PushedChart.PointEvaluation
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

namespace ThetaClosure
theorem adjoinTuple_eq_sup_adjoin_variables (Z : GaussExtension Y) : adjoinTuple (adjoinTuple K ![Y.u]) Z.b = K ⊔ adjoin k (Set.range (allGaussVars Z)) := by
  classical
  rw [adjoinTuple_adjoinTuple_eq_sup_adjoin_variables, Finset.coe_image, Finset.coe_univ, Set.image_univ]

theorem variables_mem_adjoinTuple (Z : GaussExtension Y) (i) : allGaussVars Z i ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := by
  rw [adjoinTuple_eq_sup_adjoin_variables]
  exact (le_sup_right : adjoin k _ ≤ _) (subset_adjoin k _ ⟨i, rfl⟩)

theorem paramDivOfElements_constantsAtRatio_mem (Z : GaussExtension Y) (j : Fin Z.m) (c : Fin X.e → Polynomial k) (E : IntermediateField k Ω) (hE : ∀ i, allGaussVars Z i ∈ E)
    (i : Fin X.e) : paramDivOfElements Y (constantsAtRatio Z j c) i ∈ E :=
  div_mem (Polynomial.aeval_mem_adjoin_singleton k _ |> (Algebra.adjoin_le (S := E.toSubalgebra)
    (Set.singleton_subset_iff.2 (E.div_mem (hE j.succ) (hE 0))))) (hE 0)

variable [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω]

theorem apply_mem_closure_of_isHenselianLetterExtension {e : ℕ} {ℓ : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {C C' : ValuationChart (normValuation Ω) K} {ν : centerSubring C'}
    {T : (MvPolynomial (Fin e) (centerSubring C') →+* Ω) → (centerSubring C →+* Ω)} (h : IsHenselianLetterExtension ℓ C C' ν T) (π : MvPolynomial (Fin e) (centerSubring C') →+* Ω)
    (hπ : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring C') e) π) (E : Set Ω) (hE : ∀ x, π x ∈ E) (b : centerSubring C) : T π b ∈ closure E := by
  obtain ⟨q, _, _, hk⟩ := LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  haveI : IsNoetherianRing C'.R := C'.isNoetherianRing_centerRing hk
  let ε : centerSubring C' ≃+* C'.R :=
    { toFun := fun x => ⟨x, x.2⟩, invFun := fun x => ⟨⟨x, C'.mem_of_mem_centerRing x.2⟩, x.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl }
  haveI : IsNoetherianRing (centerSubring C') := isNoetherianRing_of_ringEquiv _ ε.symm
  exact GroundAdjunction.apply_mem_closure_of_isPresentedFunctionWithResidue ((IsPresentedFunction.isGround_groundPolynomial_iff (fun c hc => h.le.1.1 (h.gr_le c hc)) e).2 ℓ.gr_ok.1)
    (h.hf b ⟨b, h.le.1.1 b.2⟩ rfl) π hπ E hE

theorem apply_mem_of_mem_firstChart_of_mem_variables (Z : GaussExtension Y) (φ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (E : IntermediateField k Ω)
    (h1 : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → φ f ∈ E)
    (h2 : ∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = allGaussVars Z i → φ f ∈ E) (f) : φ f ∈ E := by
  have hle : adjoinTuple (adjoinTuple K ![Y.u]) Z.b ≤ (E.comap φ).map (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val := by
    refine (adjoinTuple_eq_sup_adjoin_variables Z).le.trans (sup_le (fun x hx => ?_) (adjoin_le_iff.2 ?_))
    · obtain ⟨g, hg, h, hh, -, rfl⟩ := X.C₁.exists_eq_div hx
      exact div_mem ⟨toAdjoinParamAndTuple Z ⟨g, X.C₁.mem_of_mem_centerRing hg⟩, h1 _ hg, rfl⟩ ⟨toAdjoinParamAndTuple Z ⟨h, X.C₁.mem_of_mem_centerRing hh⟩, h1 _ hh, rfl⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨⟨_, variables_mem_adjoinTuple Z i⟩, h2 i _ rfl, rfl⟩
  obtain ⟨y, hy, e⟩ := hle f.2
  rw [← show y = f from Subtype.ext e]
  exact hy

variable (hB : IsLargeHahnField k Ω) (hTC : ThetaExtensionsCompatible (X := X)) {Z : GaussExtension Y} {j : Fin Z.m} (hj : Z.r j = Y.ru) {c : Fin X.e → Polynomial k}
  {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω} (hϑ : IsSpecialisationAt Z j c ϑ)
include hB hTC hj hϑ

theorem apply_eq_fourthPointMap_of_mem_thirdChart (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : (f : Ω) ∈ X.C₃.R) :
    ϑ f = X.T₄ (pointEvalOfElements Y (constantsAtRatio Z j c)) ⟨⟨f, X.C₃.mem_of_mem_centerRing hf⟩, hf⟩ :=
  apply_eq_fourthPointMap_of_isSpecializationAt hB inferInstance inferInstance inferInstance hTC hj hϑ _ f rfl

theorem theta_mem_closure_adjoinTuple (f) : ϑ f ∈ closure ((adjoinTuple (adjoinTuple K ![Y.u]) Z.b : IntermediateField k Ω) : Set Ω) := by
  refine apply_mem_of_mem_firstChart_of_mem_variables Z ϑ (DerivationClosure.topologicalClosure _) (fun f hf => ?_) (fun i f hf => ?_) f
  · rw [apply_eq_fourthPointMap_of_mem_thirdChart hB hTC hj hϑ f (firstChart_centerRing_le_thirdChart hf)]
    refine apply_mem_closure_of_isHenselianLetterExtension X.h₄ _ (isAdmissible_pointEvalOfElements (norm_constantsAtRatio_le_one hB Z hj c)) _ (fun x => ?_) _
    exact MvPolynomial.eval₂_mem (s := (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).toSubfield.toSubring.toSubsemiring) (fun d _ => (toAdjoinParamAndTuple Z _).2)
      fun i => mul_mem (toAdjoinParamAndTuple Z _).2 (paramDivOfElements_constantsAtRatio_mem Z j c _ (variables_mem_adjoinTuple Z) i)
  · rw [hϑ.2 i f hf]
    exact subset_closure (variables_mem_adjoinTuple Z i)

theorem norm_theta_sub_lt_one_of_mem_centerRing (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : (f : Ω) ∈ X.C₃.R) : ‖ϑ f - f‖ < 1 := by
  rw [apply_eq_fourthPointMap_of_mem_thirdChart hB hTC hj hϑ f hf]
  exact (norm_fourthPointMap_constantsAtRatio_sub_lt_one (Y := Y) hB inferInstance inferInstance hj c _).1

theorem norm_theta_div_sub_one_lt_one_of_isMonomial (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : (f : Ω) ∈ X.C₃.R) (hm : X.C₃.IsMonomial (f : Ω)) (h0 : (f : Ω) ≠ 0) :
    ‖ϑ f / f - 1‖ < 1 := by
  obtain ⟨y, hy, hT⟩ := X.h₄.unit ⟨⟨f, X.C₃.mem_of_mem_centerRing hf⟩, hf⟩ ⟨⟨f, X.C₃.mem_of_mem_centerRing hf⟩, X.h₄.le.1.1 hf⟩ rfl hm
  have hadm := isAdmissible_pointEvalOfElements (Y := Y) (norm_constantsAtRatio_le_one hB Z hj c)
  have h1 := (IsPresentedFunction.norm_sub_lt_one_and_norm_le_one hy _ hadm).1
  rw [map_one] at h1
  rw [apply_eq_fourthPointMap_of_mem_thirdChart hB hTC hj hϑ f hf, hT _ hadm]
  have e : pointEvalOfElements Y (constantsAtRatio Z j c) (MvPolynomial.C ⟨⟨f, X.C₃.mem_of_mem_centerRing hf⟩, X.h₄.le.1.1 hf⟩) = f := by
    simp only [pointEvalOfElements, Desingularization.HenselianFunctions.evalPoint, MvPolynomial.eval₂Hom_C]; rfl
  rw [e, mul_div_cancel_left₀ _ h0]
  exact h1

theorem exists_lt_one_norm_theta_sub_le_on_ground : ∃ ρ : ℝ, ρ < 1 ∧ ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ κg → ‖ϑ f - f‖ ≤ ρ := by
  obtain ⟨θ, h1, h2⟩ := X.h₄.lnk _ (isAdmissible_pointEvalOfElements (Y := Y) (norm_constantsAtRatio_le_one hB Z hj c))
  refine ⟨θ, h1, fun f hf => ?_⟩
  have hf3 := mem_centerRing_of_isCenterOfFiniteType X.thirdChart_isCenterOfFiniteType _ hf
  have := h2 ⟨⟨f, X.C₃.mem_of_mem_centerRing hf3⟩, hf3⟩ ⟨⟨f, X.C₃.mem_of_mem_centerRing hf3⟩, X.h₄.le.1.1 hf3⟩ (by rw [X.grΘ.1]; exact hf) rfl
  rw [apply_eq_fourthPointMap_of_mem_thirdChart hB hTC hj hϑ f hf3]
  simp only [pointEvalOfElements, Desingularization.HenselianFunctions.evalPoint, MvPolynomial.eval₂Hom_C] at this ⊢
  exact this

theorem mem_closure_range_theta (hThetaInvExt : ThetaInverseExtensionComp (X := X)) (hGa : IsGaussTuple (normValuation Ω) K.val a 1) :
    ∀ f ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b, f ∈ closure (Set.range ϑ) := by
  have hw := norm_constantsAtRatio_le_one hB Z hj c
  have hth : ∀ r : centerSubring X.C₃, X.T₄ (pointEvalOfElements Y (constantsAtRatio Z j c)) r = ϑ (toAdjoinParamAndTuple Z (r : K)) := fun r =>
    (apply_eq_fourthPointMap_of_isSpecializationAt hB inferInstance inferInstance inferInstance hTC hj hϑ r (toAdjoinParamAndTuple Z (r : K)) rfl).symm
  have hv : ∀ i, allGaussVars Z i ∈ ϑ.fieldRange := fun i => ⟨⟨_, variables_mem_adjoinTuple Z i⟩, hϑ.2 i _ rfl⟩
  have hn : ‖X.T₄ (pointEvalOfElements Y (constantsAtRatio Z j c)) X.ν₃‖ = ‖((X.ν₃ : K) : Ω)‖ := by
    have h0 : ((X.ν₃ : K) : Ω) ≠ 0 := (X.h₃ true).mono.ne_zero
    have := norm_theta_div_sub_one_lt_one_of_isMonomial hB hTC hj hϑ (toAdjoinParamAndTuple Z X.ν₃) X.ν₃.2 (X.h₃ true).mono h0
    have h1 := GroundAdjunction.norm_eq_one_of_norm_sub_lt_one norm_one this
    rw [norm_div] at h1
    rw [hth]
    exact (div_eq_one_iff_eq (norm_ne_zero_iff.2 h0)).1 h1
  have hadm : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₃) X.e)
      (Desingularization.HenselianFunctions.evalPoint (X.T₄ (pointEvalOfElements Y (constantsAtRatio Z j c))) fun i => X.T₄ (pointEvalOfElements Y (constantsAtRatio Z j c)) X.ν₃ * paramDivOfElements Y (constantsAtRatio Z j c) i) := by
    refine PointExtension.isAdmissible_evalPoint_of_norm_le_one (centerSubring X.C₃) _ (fun r => ⟨(norm_fourthPointMap_pointEvalOfElements_sub_lt_one inferInstance inferInstance hw r).2, fun h => ?_⟩) _ fun i => ?_
    · have h' : ‖((r : K) : Ω)‖ < 1 := (h : ‖((r : K) : Ω)‖₊ < 1)
      rw [← sub_add_cancel (X.T₄ _ r) ((r : K) : Ω)]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (norm_fourthPointMap_pointEvalOfElements_sub_lt_one inferInstance inferInstance hw r).1 h')
    · rw [norm_mul, hn, ← norm_mul]
      exact norm_mul_paramDivOfElements_le_one hw i X.ν_le.2.1
  intro f hf
  refine apply_mem_of_mem_firstChart_of_mem_variables Z (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (DerivationClosure.topologicalClosure ϑ.fieldRange) (fun f hf => ?_) (fun i f hf => ?_) ⟨f, hf⟩
  · have hf2 : (f : Ω) ∈ X.C₂.R := (X.h₂ true).le.1.1 hf
    have e := hThetaInvExt hB inferInstance inferInstance inferInstance X.vff hGa (centerRingEmbedding X) isAdmissible_span_norm_lt_one_centerRingEmbedding (paramDivOfElements Y (constantsAtRatio Z j c))
      (fun i => norm_mul_paramDivOfElements_le_one hw i X.ν_le.2.2) ⟨⟨f, X.C₂.mem_of_mem_centerRing hf2⟩, hf2⟩
      ⟨⟨f, X.C₂.mem_of_mem_centerRing hf2⟩, (X.h₃ true).le.1.1.trans X.h₄.le.1.1 hf2⟩ rfl
    have := apply_mem_closure_of_isHenselianLetterExtension (X.h₃ false) _ hadm (ϑ.fieldRange : Set Ω) (fun x =>
      MvPolynomial.eval₂_mem (s := ϑ.fieldRange.toSubfield.toSubring.toSubsemiring) (fun d _ => by rw [hth]; exact ⟨_, rfl⟩)
        fun i => mul_mem (by rw [hth]; exact ⟨_, rfl⟩) (paramDivOfElements_constantsAtRatio_mem Z j c _ hv i)) ⟨⟨f, X.C₂.mem_of_mem_centerRing hf2⟩, hf2⟩
    exact (congrArg (· ∈ closure (ϑ.fieldRange : Set Ω)) e).mp this
  · exact subset_closure (show (f : Ω) ∈ ϑ.fieldRange from hf ▸ hv i)
end ThetaClosure

open Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.PushedChart.ThetaClosure in
theorem exists_chart_of_ratRank_eq_of_isGaussTuple (hR : PushedRatRankEq (X := X) (Y := Y)) (hTC : ThetaExtensionsCompatible (X := X)) (hThetaInvExt : ThetaInverseExtensionComp (X := X)) (hGa : IsGaussTuple (normValuation Ω) K.val a 1) :
    ExistsPushedChart (X := X) (Y := Y) := by
  classical
  intro Z j hj hZ A₂ C₂' A₂' hC2 H₀ hG
  obtain ⟨hB, hc, hΩ, hP, -⟩ := id hZ
  obtain ⟨q, _, _, hk⟩ := LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  have hr : ∀ i, 0 < (Fin.cons Y.ru Z.r : Fin (Z.m + 1) → ℝ≥0) i := Fin.cases Y.ru_pos fun i => (Z.r_mem i).1
  obtain ⟨H1, -, h1⟩ := GroundAdjunction.exists_finset_valuationChart_of_norm_eq Z.Qb Z.R₁ H₀ hG q hk X.isFFiniteSubfield (ground_mem_adjoinTuple Z)
  obtain ⟨H2, h2⟩ := GroundAdjunction.exists_finset_residueIntegral Z.Qb Z.R₁ H₀ hG hk (allGaussVars Z) (isGaussTuple_of_isGaussTuple_of_pos hr (isGaussTuple_variables Z)) (adjoinTuple_eq_sup_adjoin_variables Z) X.C₃ X.thirdChart_isCenterOfFiniteType
    (fun f hf => (Z.above f hf).1) (fun i f hf => (Z.above f (hf ▸ (X.C₃.x_mem i).1)).2.2 (hf ▸ X.C₃.isMonomial_monomialCoords i))
    (fun i f hf => by
      revert hf
      refine Fin.cases (fun hf => ?_) (fun i hf => ?_) i
      · have hu : Y.u ∈ adjoinTuple K ![Y.u] := (le_sup_right : adjoin k _ ≤ _) (subset_adjoin k _ ⟨0, rfl⟩)
        rw [Z.Qb_Q ⟨Y.u, hu⟩ f hf.symm, Y.Q_u _ rfl]; exact Z.mono.1
      · rw [Z.Qb_b i f hf]; exact Z.mono.2 i)
  obtain ⟨H3, h3⟩ := hR Z j hj hZ A₂ C₂' A₂' hC2 H₀ hG
  refine ⟨H1 ∪ H2 ∪ H3, fun c ϑ hϑ hK => ?_⟩
  obtain ⟨ρ, hρ, hl⟩ := exists_lt_one_norm_theta_sub_le_on_ground hB hTC hj hϑ
  obtain ⟨C', e1, e2, e3⟩ := h1 ϑ (fun f hf => hK f (by simp [hf])) (fun f hf => by
      rw [← sub_add_cancel (ϑ f) f]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hl f hf).trans hρ.le) (X.vff.1.norm_le_one _ hf)))
    (h3 c ϑ hϑ fun f hf => hK f (by simp [hf])).symm
    (h2 ϑ (fun f hf => hK f (by simp [hf])) (norm_theta_sub_lt_one_of_mem_centerRing hB hTC hj hϑ)
      (fun i f hf => norm_theta_div_sub_one_lt_one_of_isMonomial hB hTC hj hϑ f (hf ▸ (X.C₃.x_mem i).1) (hf ▸ X.C₃.isMonomial_monomialCoords i) (hf ▸ X.C₃.monomialCoords_ne_zero i))
      (fun i f hf => (hϑ.2 i f hf).trans hf.symm) (theta_mem_closure_adjoinTuple hB hTC hj hϑ))
  refine ⟨C', ⟨e1, ⟨ρ, hρ, hl⟩, ?_, e2⟩, e3⟩
  have hF : IsFull (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) := by
    rw [adjoinTuple_eq_sup_adjoin_variables]
    exact X.isFull_adjoinTuple hr (isGaussTuple_variables Z)
  have hq := LocalUniformizationCharts.LocalUniformizationCharts.ringExpChar_eq (Ω := Ω) (p := q)
  subst hq
  haveI : CharP (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (ringExpChar Ω) :=
    (RingHom.charP_iff_charP (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val.toRingHom _).2 inferInstance
  exact DerivationClosure.isThick_fieldRange_of_dense _ hk _ (LocalUniformizationCharts.LocalUniformizationCharts.isPBasis_comp_equiv (LocalUniformizationCharts.LocalUniformizationCharts.finIdxEquiv C₂') (LocalUniformizationCharts.LocalUniformizationCharts.isPBasis_coordInField C₂')) hF ϑ (theta_mem_closure_adjoinTuple hB hTC hj hϑ)
    (mem_closure_range_theta hB hTC hj hϑ hThetaInvExt hGa)

end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall

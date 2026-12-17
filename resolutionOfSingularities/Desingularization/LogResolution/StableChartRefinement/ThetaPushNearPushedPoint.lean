import Desingularization.LogResolution.StableChartRefinement.PushedPointShift
import Desingularization.LogResolution.StableChartRefinement.HenselianRestrictedPowerSeries
import Desingularization.LogResolution.HahnFieldEmbeddings.HenselizationRestriction
import Desingularization.LogResolution.StableChartRefinement.MovedGround
import Desingularization.LogResolution.StableChartRefinement.PushedPoint
import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaSetup
import Desingularization.HenselianFunctions.HenselianFunctionRingOps
import Desingularization.HenselianFunctions.HenselianFunction
import Desingularization.HenselianFunctions.HenselSystemConditions
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionComp
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.TaylorTwist
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.CompletionExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PresentationExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitFunctionClosure
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.SharpPresentation
import Desingularization.LogResolution.ThickLocalUniformization.SharpClosureValueDefs
import Desingularization.LogResolution.ThickLocalUniformization.PowerSeriesTailBound
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PowerSeriesSystem
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.Overconvergence
import Desingularization.LogResolution.StableChartRefinement.ChartAtlas
import Desingularization.HahnEmbedding.GradedTrivialAutomorphisms
import Desingularization.LogResolution.StableChartRefinement.GaussTupleCorank
import Desingularization.LogResolution.StableChartRefinement.AutomorphismFamily
import Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZero
import Desingularization.LogResolution.ThickLocalUniformization.PresentedFunctionComposition
import Desingularization.LogResolution.ThickLocalUniformization.LocalHenselizationDefs
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
import Desingularization.LogResolution.ThickLocalUniformization.LocalHenselizationCenterSubring
import Desingularization.LogResolution.StableChartRefinement.ChartTower
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.ThetaPush
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleAppend Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem baseFieldImage_le_fieldRange (Y : PushedValuation X) : baseFieldImage Y ≤ Y.Q.fieldRange := fun z hz => by
  obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
  exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩

theorem isGaussTuple_baseFieldImage (Y : PushedValuation X) (hga : IsGaussTuple (normValuation Ω) K.val a 1) :
    IsGaussTuple (normValuation Ω) (baseFieldImage Y).val (Fin.append (Fin.append a Y.c) ![Y.u]) (Fin.append 1 ![Y.ru]) :=
  isGaussTuple_append (isGaussTuple_mono (baseFieldImage_le_fieldRange Y) (isGaussTuple_append_familyParams_fieldRange IsPresentedFunction.exists_tateExpansion Y hga)) (isGaussTuple_gaussVariable IsPresentedFunction.exists_tateExpansion Y)

theorem isGaussTuple_pushedPoint (Y : PushedValuation X) (hga : IsGaussTuple (normValuation Ω) K.val a 1) : IsGaussTuple (normValuation Ω) (pushedPoint Y) a 1 := by
  have h := isGaussTuple_comp_of_injective (isGaussTuple_append_familyParams_fieldRange IsPresentedFunction.exists_tateExpansion Y hga) (Fin.castAdd_injective N X.e)
  have h' : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val a 1 := by
    convert h using 1 <;> funext i <;> simp
  exact isGaussTuple_of_forall_mem (M := Y.Q.fieldRange)
    (fun x => AlgHom.mem_fieldRange.2 ⟨IntermediateField.inclusion le_sup_left x, rfl⟩) h'

theorem norm_familyParams (Y : PushedValuation X) (i : Fin X.e) : ‖Y.c i‖ = 1 := by
  have := (nnnorm_gaussVariable_scaledParams_familyParams Y).2.2 i
  rw [← coe_nnnorm, this]; rfl

theorem exists_thetaPush_near_pushedPoint (Y : PushedValuation X) (hF : PushedHasSmallerCorank Y) (hM : PushedTransportsPoints Y) (hN1 : ThetaPushNearPoint Y) :
    ∃ (Y2 : PushedValuation X) (ϑ : K →ₐ[k] Ω) (θ : ℝ), θ < 1 ∧ Y2.u = Y.u ∧ Y2.ru = Y.ru ∧ Y2.c = Y.c ∧
      (∀ f, ‖pushedPoint Y2 f‖ = ‖pushedPoint Y f‖) ∧ (∀ b : centerSubring X.C₁, ϑ b = thetaPush X true (pushedPoint Y) Y.u Y.c b) ∧
      (∀ f, ‖ϑ f - pushedPoint Y2 f‖ ≤ θ * ‖pushedPoint Y2 f‖) ∧ ∀ f, ‖ϑ f‖ = ‖pushedPoint Y f‖ := by
  have hP : PreservesValuation (normValuation Ω) (((adjoinTuple K ![Y.u]).val).comp (IntermediateField.inclusion le_sup_left) : K →ₐ[k] Ω) :=
    fun _ => rfl
  have hG : IsGaussTuple (normValuation Ω) ((((adjoinTuple K ![Y.u]).val).comp (IntermediateField.inclusion le_sup_left) :
      K →ₐ[k] Ω).fieldRange).val (Fin.append ![Y.u] (Y.s' + Y.c)) (Fin.append ![Y.ru] 1) := by
    rw [fieldRange_val_comp_inclusion Y]; exact (isGaussTuple_add_familyParams Y).2
  obtain ⟨Q', hQn, hQu, hQe, -⟩ := hM ((adjoinTuple K ![Y.u]).val) hP rfl (Y.s' + Y.c) hG
  let Y2 := pushedPointShift Y Q' hQu hQe
  have hcn : ∀ i, ‖Y.c i‖ ≤ 1 := fun i => (norm_familyParams Y i).le
  have hC12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  have hadm := isAdmissible_evalPoint_restrictPoint Y hF (pushedPoint Y) (fun _ => rfl) Y.c hcn
  have hk : ∀ (b : centerSubring X.C₁) (c0 : k), (b : K) = algebraMap k K c0 →
      thetaPush X true (pushedPoint Y) Y.u Y.c b = algebraMap k Ω c0 := by
    intro b c0 hb
    have := (X.h₂ true).const _ hadm c0 b ⟨(b : K), hC12 b.2⟩ hb rfl
    simp only [thetaPush]
    rw [this]
    show eval₂ (restrictPoint (pushedPoint Y) (centerSubring X.C₂)) _ (C _) = _
    rw [eval₂_C]
    show pushedPoint Y (b : K) = _
    rw [hb, AlgHom.commutes]
  obtain ⟨θ, hθ, hb⟩ := hN1 Q' hQn hQe
  obtain ⟨ϑ, hϑR, hϑn⟩ := exists_algHom_extend_near X.C₁ (thetaPush X true (pushedPoint Y) Y.u Y.c) (pushedPoint Y2) hk hθ hb
  have hθ' : max θ 0 < 1 := max_lt hθ one_pos
  have hn2 : ∀ f, ‖pushedPoint Y2 f‖ = ‖pushedPoint Y f‖ := fun f => hQn _
  refine ⟨Y2, ϑ, max θ 0, hθ', rfl, rfl, rfl, hn2, hϑR, hϑn, fun f => ?_⟩
  rw [← hn2]
  by_cases h0 : pushedPoint Y2 f = 0
  · have := hϑn f
    rw [h0, norm_zero, mul_zero, sub_zero, norm_le_zero_iff] at this
    rw [this, h0]
  · refine norm_eq_of_norm_sub_lt ((hϑn f).trans_lt ?_)
    have : 0 < ‖pushedPoint Y2 f‖ := norm_pos_iff.2 h0
    nlinarith

end

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω}
noncomputable def fieldRangeInverse (P : K →ₐ[k] Ω) : P.fieldRange →ₐ[k] K :=
  ((AlgEquiv.ofInjectiveField P).symm : P.range →ₐ[k] K).comp
    (Subalgebra.inclusion (le_of_eq (AlgHom.fieldRange_toSubalgebra P)))
theorem apply_fieldRangeInverse (P : K →ₐ[k] Ω) (x : P.fieldRange) : P (fieldRangeInverse P x) = x := by
  have := (AlgEquiv.ofInjectiveField P).apply_symm_apply
    (Subalgebra.inclusion (le_of_eq (AlgHom.fieldRange_toSubalgebra P)) x)
  exact congrArg Subtype.val this
theorem fieldRangeInverse_apply (P : K →ₐ[k] Ω) (f : K) (h : P f ∈ P.fieldRange) : fieldRangeInverse P ⟨P f, h⟩ = f := by
  apply (P : K →+* Ω).injective
  exact apply_fieldRangeInverse P ⟨P f, h⟩
end

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem exists_isometric_algEquiv_thetaPush (hBig : IsLargeHahnField k Ω) (Y : PushedValuation X) (hF : PushedHasSmallerCorank Y) (hM : PushedTransportsPoints Y) (hN1 : ThetaPushNearPoint Y)
    (hga : IsGaussTuple (normValuation Ω) K.val a 1) (hK : IsSmallFiniteTypeOverGround κg K) :
    ∃ (ϑ : K →ₐ[k] Ω) (g : Ω ≃ₐ[k] Ω), (∀ b : centerSubring X.C₁, ϑ b = thetaPush X true (pushedPoint Y) Y.u Y.c b) ∧
      (∀ f, ‖ϑ f‖ = ‖pushedPoint Y f‖) ∧ IsGaussTuple (normValuation Ω) ϑ a 1 ∧ (∀ z, ‖g z‖ = ‖z‖) ∧
      (∀ f : K, g (pushedPoint Y f) = ϑ f) ∧ g Y.u = Y.u ∧ (∀ i, g (a i) = a i) ∧ (∀ i, g (Y.c i) = Y.c i) := by
  obtain ⟨Y2, ϑ, θ, hθ, hu2, hru2, hc2, hn2, hϑR, hϑn, hϑi⟩ := exists_thetaPush_near_pushedPoint Y hF hM hN1
  let φ₀ : (pushedPoint Y).fieldRange →ₐ[k] Ω := ϑ.comp (fieldRangeInverse (pushedPoint Y))
  let ψ₁ : (pushedPoint Y).fieldRange →ₐ[k] Ω := (pushedPoint Y2).comp (fieldRangeInverse (pushedPoint Y))
  have hx : ∀ x : (pushedPoint Y).fieldRange, (x : Ω) = pushedPoint Y (fieldRangeInverse (pushedPoint Y) x) := fun x => (apply_fieldRangeInverse _ x).symm
  have hφ₀ : ∀ x, ‖φ₀ x‖ = ‖(x : Ω)‖ := fun x => by
    rw [hx x]; exact hϑi _
  set B : Fin (N + X.e + 1) → Ω := Fin.append (Fin.append a Y.c) ![Y.u] with hB
  set ρ : Fin (N + X.e + 1) → ℝ≥0 := Fin.append 1 ![Y.ru] with hρ
  have hρpos : ∀ i, 0 < ρ i := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp [hρ]
    · simp only [hρ, Fin.append_right]
      have : i = 0 := Subsingleton.elim _ _
      subst this; simpa using Y.ru_pos
  have hGY : IsGaussTuple (normValuation Ω) (pushedPoint Y).fieldRange.val B ρ := isGaussTuple_baseFieldImage Y hga
  have hGY2 : IsGaussTuple (normValuation Ω) (pushedPoint Y2).fieldRange.val B ρ := by
    have := isGaussTuple_baseFieldImage Y2 hga
    rw [hc2, hu2, hru2] at this
    exact this
  have hψ₁ : IsGaussTuple (normValuation Ω) ψ₁ B ρ :=
    isGaussTuple_of_forall_mem (φ := ψ₁) (M := (pushedPoint Y2).fieldRange) (fun x => AlgHom.mem_fieldRange.2 ⟨_, rfl⟩) hGY2
  have hφG : IsGaussTuple (normValuation Ω) φ₀ B ρ := isGaussTuple_of_near hψ₁ hθ (fun x => hϑn _)
  set M := adjoinTuple (pushedPoint Y).fieldRange B with hM
  obtain ⟨ψ, hψ1, hψ2, hψ3⟩ := exists_isometric_extension_of_isGaussTuple (le_sup_left : (pushedPoint Y).fieldRange ≤ M) (apply_mem_sup_adjoin_range _ B) le_rfl
    hρpos hGY hφ₀ hφG
  have hfin : IsSmall M := (IsSmall.fieldRange hK.2 (pushedPoint Y)).adjoinTuple B
  obtain ⟨g, hg1, hg2⟩ := hBig.ext M hfin ψ hψ3
  have hgB : ∀ i, g (B i) = B i := fun i => by
    have := hg2 ⟨B i, apply_mem_sup_adjoin_range _ B i⟩
    rw [hψ2] at this; exact this
  refine ⟨ϑ, g, hϑR, hϑi, ?_, hg1, fun f => ?_, ?_, fun i => ?_, fun i => ?_⟩
  · have h := isGaussTuple_comp_of_injective (isGaussTuple_append_familyParams_fieldRange IsPresentedFunction.exists_tateExpansion Y2 hga) (Fin.castAdd_injective N X.e)
    have h' : IsGaussTuple (normValuation Ω) Y2.Q.fieldRange.val a 1 := by
      convert h using 1 <;> funext i <;> simp
    have h'' : IsGaussTuple (normValuation Ω) (pushedPoint Y2) a 1 := isGaussTuple_of_forall_mem (M := Y2.Q.fieldRange)
      (fun x => AlgHom.mem_fieldRange.2 ⟨IntermediateField.inclusion le_sup_left x, rfl⟩) h'
    exact isGaussTuple_of_near h'' hθ hϑn
  · have hmem : pushedPoint Y f ∈ M := (le_sup_left : (pushedPoint Y).fieldRange ≤ M) (AlgHom.mem_fieldRange.2 ⟨f, rfl⟩)
    have := hg2 ⟨pushedPoint Y f, hmem⟩
    have hm' : pushedPoint Y f ∈ (pushedPoint Y).fieldRange := AlgHom.mem_fieldRange.2 ⟨f, rfl⟩
    have e1 : (⟨pushedPoint Y f, hmem⟩ : M) =
        IntermediateField.inclusion (le_sup_left : (pushedPoint Y).fieldRange ≤ M) ⟨pushedPoint Y f, hm'⟩ := Subtype.ext rfl
    rw [e1, hψ1] at this
    calc g (pushedPoint Y f) = φ₀ ⟨pushedPoint Y f, hm'⟩ := this
      _ = ϑ f := by
        show ϑ (fieldRangeInverse (pushedPoint Y) ⟨pushedPoint Y f, hm'⟩) = ϑ f
        rw [fieldRangeInverse_apply]
  · have := hgB (Fin.natAdd (N + X.e) 0)
    simpa [hB] using this
  · have := hgB (Fin.castAdd 1 (Fin.castAdd X.e i))
    simpa [hB] using this
  · have := hgB (Fin.castAdd 1 (Fin.natAdd N i))
    simpa [hB] using this

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.ThetaPush

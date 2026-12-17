import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ShiftedParameterPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianRestrictedPowerSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ValuationRingToField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem essFiniteType_baseFieldImage (Y : PushedEmbedding X) (hK : Algebra.EssFiniteType k K) : Algebra.EssFiniteType k (baseFieldImage Y) := by
  have := hK
  exact Algebra.EssFiniteType.of_surjective
    ((Y.Q.comp (IntermediateField.inclusion (le_sup_left : K ≤ adjoinParams K ![Y.u]))).codRestrict
      (baseFieldImage Y).toSubalgebra (fun x => AlgHom.mem_fieldRange.2 ⟨x, rfl⟩))
    (by rintro ⟨z, hz⟩; obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hz; exact ⟨x, rfl⟩)

theorem baseFieldImage_le_fieldRange (Y : PushedEmbedding X) : baseFieldImage Y ≤ Y.Q.fieldRange := fun z hz => by
  obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
  exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩

theorem isGaussTuple_baseFieldImage_append (Y : PushedEmbedding X) (hga : IsGaussTuple (normValuation Ω) K.val a 1) :
    IsGaussTuple (normValuation Ω) (baseFieldImage Y).val (Fin.append (Fin.append a Y.c) ![Y.u]) (Fin.append 1 ![Y.ru]) :=
  isGaussTuple_append (isGaussTuple_of_le (baseFieldImage_le_fieldRange Y) (isGaussTuple_fieldRange_embedding henselianIsRestrictedPowerSeries Y hga)) (isGaussTuple_gaussVariable henselianIsRestrictedPowerSeries Y)

theorem isGaussTuple_restrictedPoint (Y : PushedEmbedding X) (hga : IsGaussTuple (normValuation Ω) K.val a 1) : IsGaussTuple (normValuation Ω) (restrictedPoint Y) a 1 := by
  have h := isGaussTuple_comp_of_injective (isGaussTuple_fieldRange_embedding henselianIsRestrictedPowerSeries Y hga) (Fin.castAdd_injective N X.e)
  have h' : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val a 1 := by
    convert h using 1 <;> funext i <;> simp
  exact isGaussTuple_of_forall_mem (M := Y.Q.fieldRange)
    (fun x => AlgHom.mem_fieldRange.2 ⟨IntermediateField.inclusion le_sup_left x, rfl⟩) h'

theorem norm_shiftVar (Y : PushedEmbedding X) (i : Fin X.e) : ‖Y.c i‖ = 1 := by
  have := (nnnorm_gaussVariable_shiftParams_shiftVar Y).2.2 i
  rw [← coe_nnnorm, this]; rfl

theorem exists_theta_near_pushedEmbedding (Y : PushedEmbedding X) (hF : PreservesCenterAndLowersCorank Y) (hM : MovesPointsOverValuation Y) (hN1 : ThetaNearPushedPoint Y) :
    ∃ (Y2 : PushedEmbedding X) (ϑ : K →ₐ[k] Ω) (θ : ℝ), θ < 1 ∧ Y2.u = Y.u ∧ Y2.ru = Y.ru ∧ Y2.c = Y.c ∧
      (∀ f, ‖restrictedPoint Y2 f‖ = ‖restrictedPoint Y f‖) ∧ (∀ b : chartSubring X.C₁, ϑ b = thetaPushOnChart X true (restrictedPoint Y) Y.u Y.c b) ∧
      (∀ f, ‖ϑ f - restrictedPoint Y2 f‖ ≤ θ * ‖restrictedPoint Y2 f‖) ∧ ∀ f, ‖ϑ f‖ = ‖restrictedPoint Y f‖ := by
  have hP : PreservesValuation (normValuation Ω) (((adjoinParams K ![Y.u]).val).comp (IntermediateField.inclusion le_sup_left) : K →ₐ[k] Ω) :=
    fun _ => rfl
  have hG : IsGaussTuple (normValuation Ω) ((((adjoinParams K ![Y.u]).val).comp (IntermediateField.inclusion le_sup_left) :
      K →ₐ[k] Ω).fieldRange).val (Fin.append ![Y.u] (Y.s' + Y.c)) (Fin.append ![Y.ru] 1) := by
    rw [fieldRange_val_comp_inclusion Y]; exact (isGaussTuple_shiftParams_add_shiftVar Y).2
  obtain ⟨Q', hQn, hQu, hQe, -⟩ := hM ((adjoinParams K ![Y.u]).val) hP rfl (Y.s' + Y.c) hG
  let Y2 := shiftedParameterPoint Y Q' hQu hQe
  have hcn : ∀ i, ‖Y.c i‖ ≤ 1 := fun i => (norm_shiftVar Y i).le
  have hC12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  have hadm := isAdmissiblePoint_evalPoint_div_gaussVariable Y hF (restrictedPoint Y) (fun _ => rfl) Y.c hcn
  have hk : ∀ (b : chartSubring X.C₁) (c0 : k), (b : K) = algebraMap k K c0 →
      thetaPushOnChart X true (restrictedPoint Y) Y.u Y.c b = algebraMap k Ω c0 := by
    intro b c0 hb
    have := (X.h₂ true).const _ hadm c0 b ⟨(b : K), hC12 b.2⟩ hb rfl
    simp only [thetaPushOnChart]
    rw [this]
    show eval₂ (restrictPoint (restrictedPoint Y) (chartSubring X.C₂)) _ (C _) = _
    rw [eval₂_C]
    show restrictedPoint Y (b : K) = _
    rw [hb, AlgHom.commutes]
  obtain ⟨θ, hθ, hb⟩ := hN1 Q' hQn hQe
  obtain ⟨ϑ, hϑR, hϑn⟩ := exists_extension_near_of_chartSubring X.C₁ (thetaPushOnChart X true (restrictedPoint Y) Y.u Y.c) (restrictedPoint Y2) hk hθ hb
  have hθ' : max θ 0 < 1 := max_lt hθ one_pos
  have hn2 : ∀ f, ‖restrictedPoint Y2 f‖ = ‖restrictedPoint Y f‖ := fun f => hQn _
  refine ⟨Y2, ϑ, max θ 0, hθ', rfl, rfl, rfl, hn2, hϑR, hϑn, fun f => ?_⟩
  rw [← hn2]
  by_cases h0 : restrictedPoint Y2 f = 0
  · have := hϑn f
    rw [h0, norm_zero, mul_zero, sub_zero, norm_le_zero_iff] at this
    rw [this, h0]
  · refine norm_eq_of_norm_sub_lt ((hϑn f).trans_lt ?_)
    have : 0 < ‖restrictedPoint Y2 f‖ := norm_pos_iff.2 h0
    nlinarith

end

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω}
noncomputable def inverseOnRange (P : K →ₐ[k] Ω) : P.fieldRange →ₐ[k] K :=
  ((AlgEquiv.ofInjectiveField P).symm : P.range →ₐ[k] K).comp
    (Subalgebra.inclusion (le_of_eq (AlgHom.fieldRange_toSubalgebra P)))
theorem apply_inverseOnRange (P : K →ₐ[k] Ω) (x : P.fieldRange) : P (inverseOnRange P x) = x := by
  have := (AlgEquiv.ofInjectiveField P).apply_symm_apply
    (Subalgebra.inclusion (le_of_eq (AlgHom.fieldRange_toSubalgebra P)) x)
  exact congrArg Subtype.val this
theorem inverseOnRange_apply (P : K →ₐ[k] Ω) (f : K) (h : P f ∈ P.fieldRange) : inverseOnRange P ⟨P f, h⟩ = f := by
  apply (P : K →+* Ω).injective
  exact apply_inverseOnRange P ⟨P f, h⟩
end

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem exists_isometric_algEquiv_extending_theta (hBig : IsLargeExtension k Ω) (Y : PushedEmbedding X) (hF : PreservesCenterAndLowersCorank Y) (hM : MovesPointsOverValuation Y) (hN1 : ThetaNearPushedPoint Y)
    (hga : IsGaussTuple (normValuation Ω) K.val a 1) (hK : Algebra.EssFiniteType k K) :
    ∃ (ϑ : K →ₐ[k] Ω) (g : Ω ≃ₐ[k] Ω), (∀ b : chartSubring X.C₁, ϑ b = thetaPushOnChart X true (restrictedPoint Y) Y.u Y.c b) ∧
      (∀ f, ‖ϑ f‖ = ‖restrictedPoint Y f‖) ∧ IsGaussTuple (normValuation Ω) ϑ a 1 ∧ (∀ z, ‖g z‖ = ‖z‖) ∧
      (∀ f : K, g (restrictedPoint Y f) = ϑ f) ∧ g Y.u = Y.u ∧ (∀ i, g (a i) = a i) ∧ (∀ i, g (Y.c i) = Y.c i) := by
  obtain ⟨Y2, ϑ, θ, hθ, hu2, hru2, hc2, hn2, hϑR, hϑn, hϑi⟩ := exists_theta_near_pushedEmbedding Y hF hM hN1
  let φ₀ : (restrictedPoint Y).fieldRange →ₐ[k] Ω := ϑ.comp (inverseOnRange (restrictedPoint Y))
  let ψ₁ : (restrictedPoint Y).fieldRange →ₐ[k] Ω := (restrictedPoint Y2).comp (inverseOnRange (restrictedPoint Y))
  have hx : ∀ x : (restrictedPoint Y).fieldRange, (x : Ω) = restrictedPoint Y (inverseOnRange (restrictedPoint Y) x) := fun x => (apply_inverseOnRange _ x).symm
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
  have hGY : IsGaussTuple (normValuation Ω) (restrictedPoint Y).fieldRange.val B ρ := isGaussTuple_baseFieldImage_append Y hga
  have hGY2 : IsGaussTuple (normValuation Ω) (restrictedPoint Y2).fieldRange.val B ρ := by
    have := isGaussTuple_baseFieldImage_append Y2 hga
    rw [hc2, hu2, hru2] at this
    exact this
  have hψ₁ : IsGaussTuple (normValuation Ω) ψ₁ B ρ :=
    isGaussTuple_of_forall_mem (φ := ψ₁) (M := (restrictedPoint Y2).fieldRange) (fun x => AlgHom.mem_fieldRange.2 ⟨_, rfl⟩) hGY2
  have hφG : IsGaussTuple (normValuation Ω) φ₀ B ρ := isGaussTuple_of_near hψ₁ hθ (fun x => hϑn _)
  set M := adjoinParams (restrictedPoint Y).fieldRange B with hM
  obtain ⟨ψ, hψ1, hψ2, hψ3⟩ := exists_isometric_extension_of_isGaussTuple (le_sup_left : (restrictedPoint Y).fieldRange ≤ M) (mem_sup_adjoin_range_self _ B) le_rfl
    hρpos hGY hφ₀ hφG
  have hfin : Algebra.trdeg k M < Cardinal.aleph0 := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction.trdeg_adjoinParams_lt_countable_cardinal _ B (essFiniteType_baseFieldImage Y hK)
  obtain ⟨g, hg1, hg2⟩ := hBig.ext M hfin ψ hψ3
  have hgB : ∀ i, g (B i) = B i := fun i => by
    have := hg2 ⟨B i, mem_sup_adjoin_range_self _ B i⟩
    rw [hψ2] at this; exact this
  refine ⟨ϑ, g, hϑR, hϑi, ?_, hg1, fun f => ?_, ?_, fun i => ?_, fun i => ?_⟩
  · have h := isGaussTuple_comp_of_injective (isGaussTuple_fieldRange_embedding henselianIsRestrictedPowerSeries Y2 hga) (Fin.castAdd_injective N X.e)
    have h' : IsGaussTuple (normValuation Ω) Y2.Q.fieldRange.val a 1 := by
      convert h using 1 <;> funext i <;> simp
    have h'' : IsGaussTuple (normValuation Ω) (restrictedPoint Y2) a 1 := isGaussTuple_of_forall_mem (M := Y2.Q.fieldRange)
      (fun x => AlgHom.mem_fieldRange.2 ⟨IntermediateField.inclusion le_sup_left x, rfl⟩) h'
    exact isGaussTuple_of_near h'' hθ hϑn
  · have hmem : restrictedPoint Y f ∈ M := (le_sup_left : (restrictedPoint Y).fieldRange ≤ M) (AlgHom.mem_fieldRange.2 ⟨f, rfl⟩)
    have := hg2 ⟨restrictedPoint Y f, hmem⟩
    have hm' : restrictedPoint Y f ∈ (restrictedPoint Y).fieldRange := AlgHom.mem_fieldRange.2 ⟨f, rfl⟩
    have e1 : (⟨restrictedPoint Y f, hmem⟩ : M) =
        IntermediateField.inclusion (le_sup_left : (restrictedPoint Y).fieldRange ≤ M) ⟨restrictedPoint Y f, hm'⟩ := Subtype.ext rfl
    rw [e1, hψ1] at this
    calc g (restrictedPoint Y f) = φ₀ ⟨restrictedPoint Y f, hm'⟩ := this
      _ = ϑ f := by
        show ϑ (inverseOnRange (restrictedPoint Y) ⟨restrictedPoint Y f, hm'⟩) = ϑ f
        rw [inverseOnRange_apply]
  · have := hgB (Fin.natAdd (N + X.e) 0)
    simpa [hB] using this
  · have := hgB (Fin.castAdd 1 (Fin.castAdd X.e i))
    simpa [hB] using this
  · have := hgB (Fin.castAdd 1 (Fin.natAdd N i))
    simpa [hB] using this

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ThetaPushOnChart

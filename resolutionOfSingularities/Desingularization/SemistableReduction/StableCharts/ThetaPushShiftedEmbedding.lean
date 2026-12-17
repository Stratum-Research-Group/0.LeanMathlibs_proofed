import Desingularization.SemistableReduction.StableCharts.ShiftedGaussTuple
import Desingularization.SemistableReduction.StableCharts.HenselianRestrictedPowerSeries
import Desingularization.SemistableReduction.EquivariantFamilies.IntegerToAmbient
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.ThetaPushExtension
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend Desingularization.SemistableReduction.EquivariantActions.ShiftAction

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem essFiniteType_imageOfBase (Y : PushedEmbedding X) (hK : Algebra.EssFiniteType k K) : Algebra.EssFiniteType k (imageOfBase Y) := by
  have := hK
  exact Algebra.EssFiniteType.of_surjective
    ((Y.Q.comp (IntermediateField.inclusion (le_sup_left : K ≤ adjoinTuple K ![Y.u]))).codRestrict
      (imageOfBase Y).toSubalgebra (fun x => AlgHom.mem_fieldRange.2 ⟨x, rfl⟩))
    (by rintro ⟨z, hz⟩; obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hz; exact ⟨x, rfl⟩)

theorem imageOfBase_le_fieldRange (Y : PushedEmbedding X) : imageOfBase Y ≤ Y.Q.fieldRange := fun z hz => by
  obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hz
  exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩

theorem isGaussTuple_imageOfBase_append (Y : PushedEmbedding X) (hga : IsGaussTuple (normValuation Ω) K.val a 1) :
    IsGaussTuple (normValuation Ω) (imageOfBase Y).val (Fin.append (Fin.append a Y.c) ![Y.u]) (Fin.append 1 ![Y.ru]) :=
  isGaussTuple_append (isGaussTuple_of_le (imageOfBase_le_fieldRange Y) (isGaussTuple_append_extraVariables_fieldRange henselianFunctionsAreRestrictedPowerSeries Y hga)) (isGaussTuple_parameter henselianFunctionsAreRestrictedPowerSeries Y)

theorem isGaussTuple_baseEmbedding (Y : PushedEmbedding X) (hga : IsGaussTuple (normValuation Ω) K.val a 1) : IsGaussTuple (normValuation Ω) (baseEmbedding Y) a 1 := by
  have h := isGaussTuple_comp_injective (isGaussTuple_append_extraVariables_fieldRange henselianFunctionsAreRestrictedPowerSeries Y hga) (Fin.castAdd_injective N X.e)
  have h' : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val a 1 := by
    convert h using 1 <;> funext i <;> simp
  exact isGaussTuple_of_map_mem (M := Y.Q.fieldRange)
    (fun x => AlgHom.mem_fieldRange.2 ⟨IntermediateField.inclusion le_sup_left x, rfl⟩) h'

theorem norm_extraVariables (Y : PushedEmbedding X) (i : Fin X.e) : ‖Y.c i‖ = 1 := by
  have := (nnnorm_pushedEmbedding_variables Y).2.2 i
  rw [← coe_nnnorm, this]; rfl

theorem exists_thetaPush_near_shifted_embedding (Y : PushedEmbedding X) (hF : PushedEmbeddingSpec Y) (hM : PushedEmbeddingMovesWithPoint Y) (hN1 : ThetaPushNearShiftedPoint Y) :
    ∃ (Y2 : PushedEmbedding X) (ϑ : K →ₐ[k] Ω) (θ : ℝ), θ < 1 ∧ Y2.u = Y.u ∧ Y2.ru = Y.ru ∧ Y2.c = Y.c ∧
      (∀ f, ‖baseEmbedding Y2 f‖ = ‖baseEmbedding Y f‖) ∧ (∀ b : chartSubring X.C₁, ϑ b = thetaPushOnChart X true (baseEmbedding Y) Y.u Y.c b) ∧
      (∀ f, ‖ϑ f - baseEmbedding Y2 f‖ ≤ θ * ‖baseEmbedding Y2 f‖) ∧ ∀ f, ‖ϑ f‖ = ‖baseEmbedding Y f‖ := by
  have hP : IsOverValuation (normValuation Ω) (((adjoinTuple K ![Y.u]).val).comp (IntermediateField.inclusion le_sup_left) : K →ₐ[k] Ω) :=
    fun _ => rfl
  have hG : IsGaussTuple (normValuation Ω) ((((adjoinTuple K ![Y.u]).val).comp (IntermediateField.inclusion le_sup_left) :
      K →ₐ[k] Ω).fieldRange).val (Fin.append ![Y.u] (Y.s' + Y.c)) (Fin.append ![Y.ru] 1) := by
    rw [fieldRange_adjoinTuple_val_comp_inclusion_eq Y]; exact (isGaussTuple_parameter_pushVariables_add_extraVariables Y).2
  obtain ⟨Q', hQn, hQu, hQe, -⟩ := hM ((adjoinTuple K ![Y.u]).val) hP rfl (Y.s' + Y.c) hG
  let Y2 := pqShift Y Q' hQu hQe
  have hcn : ∀ i, ‖Y.c i‖ ≤ 1 := fun i => (norm_extraVariables Y i).le
  have hC12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  have hadm := isAdmissible_evalPoint_restrictPoint Y hF (baseEmbedding Y) (fun _ => rfl) Y.c hcn
  have hk : ∀ (b : chartSubring X.C₁) (c0 : k), (b : K) = algebraMap k K c0 →
      thetaPushOnChart X true (baseEmbedding Y) Y.u Y.c b = algebraMap k Ω c0 := by
    intro b c0 hb
    have := (X.h₂ true).const _ hadm c0 b ⟨(b : K), hC12 b.2⟩ hb rfl
    simp only [thetaPushOnChart]
    rw [this]
    show eval₂ (restrictPoint (baseEmbedding Y) (chartSubring X.C₂)) _ (C _) = _
    rw [eval₂_C]
    show baseEmbedding Y (b : K) = _
    rw [hb, AlgHom.commutes]
  obtain ⟨θ, hθ, hb⟩ := hN1 Q' hQn hQe
  obtain ⟨ϑ, hϑR, hϑn⟩ := exists_algHom_extend_of_near X.C₁ (thetaPushOnChart X true (baseEmbedding Y) Y.u Y.c) (baseEmbedding Y2) hk hθ hb
  have hθ' : max θ 0 < 1 := max_lt hθ one_pos
  have hn2 : ∀ f, ‖baseEmbedding Y2 f‖ = ‖baseEmbedding Y f‖ := fun f => hQn _
  refine ⟨Y2, ϑ, max θ 0, hθ', rfl, rfl, rfl, hn2, hϑR, hϑn, fun f => ?_⟩
  rw [← hn2]
  by_cases h0 : baseEmbedding Y2 f = 0
  · have := hϑn f
    rw [h0, norm_zero, mul_zero, sub_zero, norm_le_zero_iff] at this
    rw [this, h0]
  · refine norm_eq_of_norm_sub_lt ((hϑn f).trans_lt ?_)
    have : 0 < ‖baseEmbedding Y2 f‖ := norm_pos_iff.2 h0
    nlinarith

end

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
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
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem exists_isometric_algEquiv_extending_thetaPush (hBig : LargeField k Ω) (Y : PushedEmbedding X) (hF : PushedEmbeddingSpec Y) (hM : PushedEmbeddingMovesWithPoint Y) (hN1 : ThetaPushNearShiftedPoint Y)
    (hga : IsGaussTuple (normValuation Ω) K.val a 1) (hK : Algebra.EssFiniteType k K) :
    ∃ (ϑ : K →ₐ[k] Ω) (g : Ω ≃ₐ[k] Ω), (∀ b : chartSubring X.C₁, ϑ b = thetaPushOnChart X true (baseEmbedding Y) Y.u Y.c b) ∧
      (∀ f, ‖ϑ f‖ = ‖baseEmbedding Y f‖) ∧ IsGaussTuple (normValuation Ω) ϑ a 1 ∧ (∀ z, ‖g z‖ = ‖z‖) ∧
      (∀ f : K, g (baseEmbedding Y f) = ϑ f) ∧ g Y.u = Y.u ∧ (∀ i, g (a i) = a i) ∧ (∀ i, g (Y.c i) = Y.c i) := by
  obtain ⟨Y2, ϑ, θ, hθ, hu2, hru2, hc2, hn2, hϑR, hϑn, hϑi⟩ := exists_thetaPush_near_shifted_embedding Y hF hM hN1
  let φ₀ : (baseEmbedding Y).fieldRange →ₐ[k] Ω := ϑ.comp (fieldRangeInverse (baseEmbedding Y))
  let ψ₁ : (baseEmbedding Y).fieldRange →ₐ[k] Ω := (baseEmbedding Y2).comp (fieldRangeInverse (baseEmbedding Y))
  have hx : ∀ x : (baseEmbedding Y).fieldRange, (x : Ω) = baseEmbedding Y (fieldRangeInverse (baseEmbedding Y) x) := fun x => (apply_fieldRangeInverse _ x).symm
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
  have hGY : IsGaussTuple (normValuation Ω) (baseEmbedding Y).fieldRange.val B ρ := isGaussTuple_imageOfBase_append Y hga
  have hGY2 : IsGaussTuple (normValuation Ω) (baseEmbedding Y2).fieldRange.val B ρ := by
    have := isGaussTuple_imageOfBase_append Y2 hga
    rw [hc2, hu2, hru2] at this
    exact this
  have hψ₁ : IsGaussTuple (normValuation Ω) ψ₁ B ρ :=
    isGaussTuple_of_map_mem (φ := ψ₁) (M := (baseEmbedding Y2).fieldRange) (fun x => AlgHom.mem_fieldRange.2 ⟨_, rfl⟩) hGY2
  have hφG : IsGaussTuple (normValuation Ω) φ₀ B ρ := isGaussTuple_of_near hψ₁ hθ (fun x => hϑn _)
  set M := adjoinTuple (baseEmbedding Y).fieldRange B with hM
  obtain ⟨ψ, hψ1, hψ2, hψ3⟩ := exists_isometric_extension_of_isGaussTuple (le_sup_left : (baseEmbedding Y).fieldRange ≤ M) (mem_sup_adjoin_range_self _ B) le_rfl
    hρpos hGY hφ₀ hφG
  have hfin : Algebra.trdeg k M < Cardinal.aleph0 := Desingularization.SemistableReduction.EquivariantActions.ActionExtension.trdeg_adjoinTuple_finite _ B (essFiniteType_imageOfBase Y hK)
  obtain ⟨g, hg1, hg2⟩ := hBig.ext M hfin ψ hψ3
  have hgB : ∀ i, g (B i) = B i := fun i => by
    have := hg2 ⟨B i, mem_sup_adjoin_range_self _ B i⟩
    rw [hψ2] at this; exact this
  refine ⟨ϑ, g, hϑR, hϑi, ?_, hg1, fun f => ?_, ?_, fun i => ?_, fun i => ?_⟩
  · have h := isGaussTuple_comp_injective (isGaussTuple_append_extraVariables_fieldRange henselianFunctionsAreRestrictedPowerSeries Y2 hga) (Fin.castAdd_injective N X.e)
    have h' : IsGaussTuple (normValuation Ω) Y2.Q.fieldRange.val a 1 := by
      convert h using 1 <;> funext i <;> simp
    have h'' : IsGaussTuple (normValuation Ω) (baseEmbedding Y2) a 1 := isGaussTuple_of_map_mem (M := Y2.Q.fieldRange)
      (fun x => AlgHom.mem_fieldRange.2 ⟨IntermediateField.inclusion le_sup_left x, rfl⟩) h'
    exact isGaussTuple_of_near h'' hθ hϑn
  · have hmem : baseEmbedding Y f ∈ M := (le_sup_left : (baseEmbedding Y).fieldRange ≤ M) (AlgHom.mem_fieldRange.2 ⟨f, rfl⟩)
    have := hg2 ⟨baseEmbedding Y f, hmem⟩
    have hm' : baseEmbedding Y f ∈ (baseEmbedding Y).fieldRange := AlgHom.mem_fieldRange.2 ⟨f, rfl⟩
    have e1 : (⟨baseEmbedding Y f, hmem⟩ : M) =
        IntermediateField.inclusion (le_sup_left : (baseEmbedding Y).fieldRange ≤ M) ⟨baseEmbedding Y f, hm'⟩ := Subtype.ext rfl
    rw [e1, hψ1] at this
    calc g (baseEmbedding Y f) = φ₀ ⟨baseEmbedding Y f, hm'⟩ := this
      _ = ϑ f := by
        show ϑ (fieldRangeInverse (baseEmbedding Y) ⟨baseEmbedding Y f, hm'⟩) = ϑ f
        rw [fieldRangeInverse_apply]
  · have := hgB (Fin.natAdd (N + X.e) 0)
    simpa [hB] using this
  · have := hgB (Fin.castAdd 1 (Fin.castAdd X.e i))
    simpa [hB] using this
  · have := hgB (Fin.castAdd 1 (Fin.natAdd N i))
    simpa [hB] using this

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.ThetaPushExtension

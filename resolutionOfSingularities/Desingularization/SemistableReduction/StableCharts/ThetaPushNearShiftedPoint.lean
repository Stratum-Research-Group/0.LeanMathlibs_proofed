import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.GaussShiftContraction
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.UniformNearness
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.ThetaPushExtension

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem intermediateField_val_comp_inclusion {L : IntermediateField k Ω} (h : K ≤ L) : (L.val).comp (IntermediateField.inclusion h) = K.val :=
  AlgHom.ext fun _ => rfl

theorem intermediateField_val_inclusion_apply {L : IntermediateField k Ω} (h : K ≤ L) (f : K) : L.val (IntermediateField.inclusion h f) = f :=
  rfl

theorem pushVariables_div_add_div_parameter (Y : PushedEmbedding X) (c₀ : Fin X.e → Ω) :
    ((fun i => Y.s' i / Y.u) + fun i => c₀ i / Y.u) = fun i => (Y.s' + c₀) i / Y.u := by
  funext i
  simp [add_div]

set_option maxHeartbeats 1600000 in
theorem thetaPushOnChart_close_at_basePoint (hB : LargeField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k] (Y : PushedEmbedding X)
    (hF : PushedEmbeddingSpec Y) (hga : IsGaussTuple (normValuation Ω) K.val a 1) (c₀ : Fin X.e → Ω) (hc₀ : ∀ i, ‖c₀ i‖ ≤ 1)
    (Q' : adjoinTuple K ![Y.u] →ₐ[k] Ω)
    (hQ'eq : ∀ (b : chartSubring X.C₃) (f : adjoinTuple K ![Y.u]), (f : Ω) = ((b : K) : Ω) →
      Q' f = X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint (((adjoinTuple K ![Y.u]).val).comp (IntermediateField.inclusion le_sup_left)) (chartSubring X.C₄))
        fun i => (adjoinTuple K ![Y.u]).val (IntermediateField.inclusion le_sup_left (X.ν₄ : K)) * ((Y.s' + c₀) i / Y.u)) b) :
    (∀ (b : chartSubring X.C₁) (g : adjoinTuple K ![Y.u]), (g : Ω) = ((b : K) : Ω) → ‖thetaPushOnChart X true (baseEmbedding Y) Y.u c₀ b - Q' g‖ < 1) ∧
    (∀ i (b : chartSubring X.C₁) (g : adjoinTuple K ![Y.u]), ((b : K) : Ω) = X.C₁.coordinates i → (g : Ω) = ((b : K) : Ω) →
      ‖thetaPushOnChart X true (baseEmbedding Y) Y.u c₀ b - Q' g‖₊ ≤ X.θ * ‖X.C₁.logNormalizer i‖₊) := by
  simp only [intermediateField_val_comp_inclusion, intermediateField_val_inclusion_apply] at hQ'eq
  obtain ⟨πQ, hπQ, hπQ1, hπQ2⟩ := exists_isCentredPoint_of_isNormPreservingGaussPoint Y hF hga (P := baseEmbedding Y) ⟨fun _ => rfl, isGaussTuple_baseEmbedding Y hga⟩
  have hs : ∀ i, ‖Y.s' i / Y.u‖₊ ≤ X.ρ := nnnorm_div_parameter_le_radius_of_norm_le_one Y (fun i => (norm_pushVariables Y i).le)
  have hc : ∀ i, ‖c₀ i / Y.u‖₊ ≤ X.ρ := nnnorm_div_parameter_le_radius_of_norm_le_one Y hc₀
  have hsc : ∀ i, ‖((Y.s' + c₀) i / Y.u)‖₊ ≤ X.ρ := nnnorm_div_parameter_le_radius_of_norm_le_one Y (fun i =>
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_pushVariables Y i).le (hc₀ i)))
  have hA := letterMove_basePoint_eq_comp_inclusion hB Y hga πQ hπQ1 hπQ2
  have hcl := X.close_add (basePoint X) (pointLevel_antitone X (by norm_num) (basePoint_mem_pointLevel_six hga)) _ _ hs hc
  rw [hA, X.close_def, pushVariables_div_add_div_parameter] at hcl
  obtain ⟨hc1, hc2, -⟩ := hcl
  have htoQ : restrictToChartRing X.C₂ (localRing_le_productChartRing X.C₂) πQ = restrictPoint (baseEmbedding Y) (chartSubring X.C₂) := RingHom.ext fun r => hπQ1 _ _ rfl
  have hV1 : ∀ (b : chartSubring X.C₁), X.mΘ true (fun i => c₀ i / Y.u) (πQ.comp (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X)))
      ⟨((b : K) : Ω), localRing_le_productChartRing X.C₁ b.2⟩ = thetaPushOnChart X true (baseEmbedding Y) Y.u c₀ b := by
    intro b
    have e := letterMove_apply_eq_secondExtensionMap πQ hπQ _ hc ⟨((b : K) : Ω), localRing_le_productChartRing X.C₁ b.2⟩ b rfl
    rw [htoQ] at e
    exact e
  have hV2 : ∀ (b : chartSubring X.C₁) (g : adjoinTuple K ![Y.u]), (g : Ω) = ((b : K) : Ω) →
      X.mΘ true (fun i => (Y.s' + c₀) i / Y.u) (basePoint X) ⟨((b : K) : Ω), localRing_le_productChartRing X.C₁ b.2⟩ = Q' g := by
    intro b g hg
    rw [letterMove_basePoint_apply_eq_secondExtensionMap hga _ hsc _ b rfl, secondExtensionMap_eq_fourthExtensionMap hB _ hsc b (Subring.inclusion (chartSubring_firstChart_le_thirdChart X) b) rfl,
      hQ'eq (Subring.inclusion (chartSubring_firstChart_le_thirdChart X) b) g hg]
  refine ⟨fun b g hg => ?_, fun i b g hb hg => ?_⟩
  · have := hc1 ⟨((b : K) : Ω), localRing_le_productChartRing X.C₁ b.2⟩
    rw [hV1, hV2 b g hg, norm_sub_rev] at this
    exact this
  · have := hc2 i ⟨((b : K) : Ω), localRing_le_productChartRing X.C₁ b.2⟩ hb
    rw [hV1, hV2 b g hg, ← nnnorm_neg, neg_sub] at this
    exact this

theorem exists_algHom_eq_thetaPushOnChart [CompleteSpace Ω] (Y : PushedEmbedding X) (hF : PushedEmbeddingSpec Y) (hga : IsGaussTuple (normValuation Ω) K.val a 1) (c₀ : Fin X.e → Ω)
    (hc₀ : ∀ i, ‖c₀ i‖ ≤ 1) : ∃ π : X.C₁.R →ₐ[k] Ω, ∀ b : chartSubring X.C₁,
      π ⟨((b : K) : Ω), b.2⟩ = thetaPushOnChart X true (baseEmbedding Y) Y.u c₀ b := by
  obtain ⟨πQ, hπQ, hπQ1, hπQ2⟩ := exists_isCentredPoint_of_isNormPreservingGaussPoint Y hF hga (P := baseEmbedding Y) ⟨fun _ => rfl, isGaussTuple_baseEmbedding Y hga⟩
  have hc : ∀ i, ‖c₀ i / Y.u‖₊ ≤ X.ρ := nnnorm_div_parameter_le_radius_of_norm_le_one Y hc₀
  have htoQ : restrictToChartRing X.C₂ (localRing_le_productChartRing X.C₂) πQ = restrictPoint (baseEmbedding Y) (chartSubring X.C₂) := RingHom.ext fun r => hπQ1 _ _ rfl
  refine ⟨(X.mΘ true (fun i => c₀ i / Y.u) (πQ.comp (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X)))).comp
    (Subalgebra.inclusion (localRing_le_productChartRing X.C₁)), fun b => ?_⟩
  have e := letterMove_apply_eq_secondExtensionMap πQ hπQ _ hc ⟨((b : K) : Ω), localRing_le_productChartRing X.C₁ b.2⟩ b rfl
  rw [htoQ] at e
  rw [AlgHom.comp_apply]
  exact e

theorem thetaPushNearShiftedPoint_of_closeImpliesUniformlyNear (hB : LargeField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k] (Y : PushedEmbedding X)
    (hF : PushedEmbeddingSpec Y) (hga : IsGaussTuple (normValuation Ω) K.val a 1) (hC : CloseImpliesUniformlyNear Y) : ThetaPushNearShiftedPoint Y := by
  intro Q' hQ'n hQ'eq
  have hc₀ : ∀ i, ‖Y.c i‖ ≤ 1 := fun i => (ThetaPushExtension.norm_extraVariables Y i).le
  obtain ⟨h1, h2⟩ := thetaPushOnChart_close_at_basePoint hB Y hF hga Y.c hc₀ Q' hQ'eq
  obtain ⟨π, hπ⟩ := exists_algHom_eq_thetaPushOnChart Y hF hga Y.c hc₀
  have hb : ∀ f : X.C₁.R, π f = thetaPushOnChart X true (baseEmbedding Y) Y.u Y.c ⟨⟨(f : Ω), X.C₁.mem_field_of_mem_localRing f.2⟩, f.2⟩ := fun f => by
    rw [← hπ ⟨⟨(f : Ω), X.C₁.mem_field_of_mem_localRing f.2⟩, f.2⟩]
  obtain ⟨θ, hθ, hθb⟩ := hC Q' hQ'n π (fun f g hg => by rw [hb]; exact h1 _ g hg)
    (fun i f g hf hg => by rw [hb]; exact h2 i _ g hf hg)
  refine ⟨θ, hθ, fun b => ?_⟩
  have := hθb ⟨((b : K) : Ω), b.2⟩ (IntermediateField.inclusion le_sup_left (b : K)) rfl
  rw [hπ] at this
  exact this

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.UniformNearness

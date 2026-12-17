import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.GaussTuplePushVariables
import Desingularization.SemistableReduction.StableCharts.ThetaPushOnChartHenselization
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.UniformNearness
open Desingularization.SemistableReduction.LocalMonomialization

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem isNormPreservingGaussPoint_of_eq_thetaPushOnChart (hB : LargeField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k] (Y : PushedEmbedding X) (hF : PushedEmbeddingSpec Y)
    (hM : PushedEmbeddingMovesWithPoint Y) (hga : IsGaussTuple (normValuation Ω) K.val a 1) (hC : CloseImpliesUniformlyNear Y) {ϑ : K →ₐ[k] Ω}
    (hϑR : ∀ b : chartSubring X.C₁, ϑ b = thetaPushOnChart X true (baseEmbedding Y) Y.u Y.c b) : IsNormPreservingGaussPoint Y ϑ := by
  obtain ⟨Y2, ϑ', θ, hθ, -, -, -, -, hϑ'R, hϑ'n, hϑ'i⟩ :=
    ThetaPushExtension.exists_thetaPush_near_shifted_embedding Y hF hM (thetaPushNearShiftedPoint_of_closeImpliesUniformlyNear hB Y hF hga hC)
  have e : ϑ = ϑ' := ThetaPushExtension.algHom_ext_of_chartSubring X.C₁ ϑ ϑ' (fun b => by rw [hϑR, hϑ'R])
  subst e
  exact ⟨hϑ'i, ThetaPushExtension.isGaussTuple_of_near (ThetaPushExtension.isGaussTuple_baseEmbedding Y2 hga) hθ hϑ'n⟩

theorem exists_algHom_eq_thetaPushOnChart_of_isNormPreserving (Y : PushedEmbedding X) (hF : PushedEmbeddingSpec Y) (hga : IsGaussTuple (normValuation Ω) K.val a 1) {P : K →ₐ[k] Ω} (hP : IsNormPreservingGaussPoint Y P)
    (x : Fin X.e → Ω) (hx : ∀ i, ‖x i‖ ≤ 1) : ∃ π : X.C₁.R →ₐ[k] Ω, ∀ b : chartSubring X.C₁,
      π ⟨((b : K) : Ω), b.2⟩ = thetaPushOnChart X true P Y.u x b := by
  obtain ⟨πP, hπP, hπP1, -⟩ := exists_isCentredPoint_of_isNormPreservingGaussPoint Y hF hga hP
  have hxs : ∀ i, ‖x i / Y.u‖₊ ≤ X.ρ := nnnorm_div_parameter_le_radius_of_norm_le_one Y hx
  have htoP : restrictToChartRing X.C₂ (localRing_le_productChartRing X.C₂) πP = restrictPoint P (chartSubring X.C₂) := RingHom.ext fun r => hπP1 _ _ rfl
  refine ⟨(X.mΘ true (fun i => x i / Y.u) (πP.comp (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X)))).comp
    (Subalgebra.inclusion (localRing_le_productChartRing X.C₁)), fun b => ?_⟩
  have e := letterMove_apply_eq_secondExtensionMap πP hπP _ hxs ⟨((b : K) : Ω), localRing_le_productChartRing X.C₁ b.2⟩ b rfl
  rw [htoP] at e
  rw [AlgHom.comp_apply]
  exact e

theorem div_parameter_add_div_parameter (Y : PushedEmbedding X) (c d : Fin X.e → Ω) :
    ((fun i => c i / Y.u) + fun i => d i / Y.u) = fun i => (c + d) i / Y.u := by
  funext i; simp [add_div]

set_option maxHeartbeats 1600000 in
theorem thetaPushOnChart_close_add [CompleteSpace Ω] (Y : PushedEmbedding X) (hF : PushedEmbeddingSpec Y) (hga : IsGaussTuple (normValuation Ω) K.val a 1)
    {ϑ : K →ₐ[k] Ω} (hϑ : IsNormPreservingGaussPoint Y ϑ) (hϑR : ∀ b : chartSubring X.C₁, ϑ b = thetaPushOnChart X true (baseEmbedding Y) Y.u Y.c b)
    (d : Fin X.e → Ω) (hd : ∀ i, ‖d i‖ ≤ 1) :
    (∀ b : chartSubring X.C₁, ‖thetaPushOnChart X true ϑ Y.u d b - thetaPushOnChart X true (baseEmbedding Y) Y.u (Y.c + d) b‖ < 1) ∧
    (∀ i (b : chartSubring X.C₁), ((b : K) : Ω) = X.C₁.coordinates i →
      ‖thetaPushOnChart X true ϑ Y.u d b - thetaPushOnChart X true (baseEmbedding Y) Y.u (Y.c + d) b‖₊ ≤ X.θ * ‖X.C₁.logNormalizer i‖₊) := by
  obtain ⟨πQ, hπQ, hπQ1, hπQ2⟩ := exists_isCentredPoint_of_isNormPreservingGaussPoint Y hF hga (P := baseEmbedding Y) ⟨fun _ => rfl, ThetaPushExtension.isGaussTuple_baseEmbedding Y hga⟩
  obtain ⟨πϑ, hπϑ, hπϑ1, hπϑ2⟩ := exists_isCentredPoint_of_isNormPreservingGaussPoint Y hF hga hϑ
  have hcn : ∀ i, ‖Y.c i‖ ≤ 1 := fun i => (ThetaPushExtension.norm_extraVariables Y i).le
  have hc : ∀ i, ‖Y.c i / Y.u‖₊ ≤ X.ρ := nnnorm_div_parameter_le_radius_of_norm_le_one Y hcn
  have hdd : ∀ i, ‖d i / Y.u‖₊ ≤ X.ρ := nnnorm_div_parameter_le_radius_of_norm_le_one Y hd
  have hcd : ∀ i, ‖(Y.c + d) i / Y.u‖₊ ≤ X.ρ := nnnorm_div_parameter_le_radius_of_norm_le_one Y fun i =>
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hcn i) (hd i))
  have hQ6 : πQ.comp (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X)) ∈ X.Lev 6 := X.lev_top (productChartRing_firstChart_le_secondChart X) πQ hπQ
  have htoQ : restrictToChartRing X.C₂ (localRing_le_productChartRing X.C₂) πQ = restrictPoint (baseEmbedding Y) (chartSubring X.C₂) := RingHom.ext fun r => hπQ1 _ _ rfl
  have htoϑ : restrictToChartRing X.C₂ (localRing_le_productChartRing X.C₂) πϑ = restrictPoint ϑ (chartSubring X.C₂) := RingHom.ext fun r => hπϑ1 _ _ rfl
  have hR : ∀ b : chartSubring X.C₁, restrictToChartRing X.C₁ (localRing_le_productChartRing X.C₁)
      (X.mΘ true (fun i => Y.c i / Y.u) (πQ.comp (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X)))) b =
      πϑ (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X) ⟨((b : K) : Ω), localRing_le_productChartRing X.C₁ b.2⟩) := fun b => by
    rw [restrictToChartRing_apply]
    have e := letterMove_apply_eq_secondExtensionMap πQ hπQ _ hc ⟨((b : K) : Ω), localRing_le_productChartRing X.C₁ b.2⟩ b rfl
    rw [htoQ] at e
    have e' : X.mΘ true (fun i => Y.c i / Y.u) (πQ.comp (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X)))
        ⟨((b : K) : Ω), localRing_le_productChartRing X.C₁ b.2⟩ = thetaPushOnChart X true (baseEmbedding Y) Y.u Y.c b := e
    rw [e', ← hϑR b]
    exact (hπϑ1 (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X) ⟨((b : K) : Ω), localRing_le_productChartRing X.C₁ b.2⟩) (b : K)
      (by rw [Subalgebra.coe_inclusion])).symm
  have ha : ∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i →
      πQ (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X) f) = πϑ (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X) f) := fun i f hf => by
    rw [hπQ2 i _ (by rw [Subalgebra.coe_inclusion]; exact hf),
      hπϑ2 i _ (by rw [Subalgebra.coe_inclusion]; exact hf)]
  have hmove := ThetaPushExtension.letterMove_eq_of_agree_on_chart (h₁ := localRing_le_productChartRing X.C₁) πQ πϑ (fun i => Y.c i / Y.u) hc
    (pointLevel_antitone X (by norm_num) hQ6) hR ha
  have hcl := X.close_add _ (pointLevel_antitone X (by norm_num) hQ6) (fun i => Y.c i / Y.u) (fun i => d i / Y.u) hc hdd
  rw [hmove, X.close_def, div_parameter_add_div_parameter] at hcl
  obtain ⟨h1, h2, -⟩ := hcl
  have hVA : ∀ b : chartSubring X.C₁, X.mΘ true (fun i => d i / Y.u) (πϑ.comp (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X)))
      ⟨((b : K) : Ω), localRing_le_productChartRing X.C₁ b.2⟩ = thetaPushOnChart X true ϑ Y.u d b := fun b => by
    have e := letterMove_apply_eq_secondExtensionMap πϑ hπϑ _ hdd ⟨((b : K) : Ω), localRing_le_productChartRing X.C₁ b.2⟩ b rfl
    rw [htoϑ] at e
    exact e
  have hVB : ∀ b : chartSubring X.C₁, X.mΘ true (fun i => (Y.c + d) i / Y.u) (πQ.comp (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X)))
      ⟨((b : K) : Ω), localRing_le_productChartRing X.C₁ b.2⟩ = thetaPushOnChart X true (baseEmbedding Y) Y.u (Y.c + d) b := fun b => by
    have e := letterMove_apply_eq_secondExtensionMap πQ hπQ _ hcd ⟨((b : K) : Ω), localRing_le_productChartRing X.C₁ b.2⟩ b rfl
    rw [htoQ] at e
    exact e
  refine ⟨fun b => ?_, fun i b hb => ?_⟩
  · have := h1 ⟨((b : K) : Ω), localRing_le_productChartRing X.C₁ b.2⟩
    rw [hVA, hVB, norm_sub_rev] at this
    exact this
  · have := h2 i ⟨((b : K) : Ω), localRing_le_productChartRing X.C₁ b.2⟩ hb
    rw [hVA, hVB, ← nnnorm_neg, neg_sub] at this
    exact this

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.UniformNearness

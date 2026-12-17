import Desingularization.SemistableReduction.StableCharts.NormalizedParameterNorm
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.GaussSolutions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GenericShiftDynamics

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω]
  {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem restrictToChartRing_eq_comp_restrictPoint (P : adjoinTuple K a →ₐ[k] Ω) (j : Ω ≃ₐ[k] Ω) (hjP : ∀ f : adjoinTuple K a, j f = P f) :
    restrictToChartRing X.C₂ (secondChart_localRing_le_productChartRing X) (P.comp (Subalgebra.inclusion (productChartRing_le_adjoinTuple X))) =
      ((j : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (restrictPoint K.val (chartSubring X.C₂)) := by
  ext r
  show P ⟨((r : K) : Ω), _⟩ = j ((r : K) : Ω)
  rw [← hjP]

theorem letterMove_eq_comp_point_of_isometric (hB : LargeField k Ω) (ha : ∀ i, ‖a i‖ ≤ 1) (Y : PushedEmbedding X) (hT : TransportAgreesAtBase Y)
    (S : Subalgebra k Ω) (h1S : productChartRing X.C₁ a ≤ S) (π : S →ₐ[k] Ω) (hπ : IsPointOfHenselization Y S π)
    (P : adjoinTuple K a →ₐ[k] Ω) (hP : ∀ x, ‖P x‖ = ‖(x : Ω)‖) (hPa : ∀ i, P ⟨a i, mem_adjoinTuple i⟩ = a i)
    (j : Ω ≃ₐ[k] Ω) (hj : ∀ w, ‖j w‖ = ‖w‖) (hjP : ∀ f : adjoinTuple K a, j f = P f)
    (z : Fin X.e → Ω) (hjz : ∀ i, j (normalizedParameter Y i) = z i) (hz : ∀ i, ‖z i‖₊ ≤ X.ρ) :
    X.mΘ true z ((P.comp (Subalgebra.inclusion (productChartRing_le_adjoinTuple X))).comp (Subalgebra.inclusion productChartRing_firstChart_le_secondChart)) =
      ((j : Ω →ₐ[k] Ω).comp π).comp (Subalgebra.inclusion h1S) := by
  set π₂ : productChartRing X.C₂ a →ₐ[k] Ω := P.comp (Subalgebra.inclusion (productChartRing_le_adjoinTuple X)) with hπ₂def
  have hπ₂ : IsCentredPoint (productChartRing X.C₂ a) X.C₂.x π₂ := isCentredPoint_of_norm_apply_eq hB ha X.C₂ π₂ (fun f => hP _)
  have hlev : π₂.comp (Subalgebra.inclusion productChartRing_firstChart_le_secondChart) ∈ X.Lev 1 :=
    pointLevel_subset_of_le X (by norm_num) (X.lev_top productChartRing_firstChart_le_secondChart π₂ hπ₂)
  have hmeq := (X.mΘ_eq productChartRing_firstChart_le_secondChart (firstChart_le_productChartRing X) (secondChart_localRing_le_productChartRing X) π₂ hπ₂).1 true z hz
  rw [restrictToChartRing_eq_comp_restrictPoint P j hjP] at hmeq
  have hσ : (fun i => ((j : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (restrictPoint K.val (chartSubring X.C₂)) X.ν₂ * z i) =
      ((j : Ω →ₐ[k] Ω) : Ω →+* Ω) ∘ (fun i => ((X.ν₂ : K) : Ω) * normalizedParameter Y i) := by
    funext i
    simp only [RingHom.comp_apply, Function.comp_apply, map_mul]
    rw [← hjz i]; rfl
  rw [hσ, ← comp_evalPoint] at hmeq
  apply productChartRing_algHom_ext X
  · intro f hf
    have hfK : f ∈ K := mem_of_mem_localRing X.C₁ hf
    let b : chartSubring X.C₁ := ⟨⟨f, hfK⟩, hf⟩
    have key := congrArg (fun φ : chartSubring X.C₁ →+* Ω => φ b) hmeq
    rw [secondExtensionMap_comp_isometry X true _ hj _ (isAdmissible_maximalIdealMvPolynomial_evalPoint X _ (norm_secondNormalizer_mul_normalizedParameter_le_one Y)) b] at key
    let f' : adjoinTuple K ![Y.u] := IntermediateField.inclusion le_sup_left ⟨f, hfK⟩
    rw [hT b f' rfl] at key
    have e1 : X.mΘ true z (π₂.comp (Subalgebra.inclusion productChartRing_firstChart_le_secondChart)) ⟨f, firstChart_le_productChartRing X hf⟩ =
        restrictToChartRing X.C₁ (firstChart_le_productChartRing X) (X.mΘ true z (π₂.comp (Subalgebra.inclusion productChartRing_firstChart_le_secondChart))) b := rfl
    rw [e1, key]
    show j (Y.Q f') = j (π ⟨f, h1S (firstChart_le_productChartRing X hf)⟩)
    rw [hπ.2.1 f' ⟨f, h1S (firstChart_le_productChartRing X hf)⟩ (firstChart_le_secondChart X hf) rfl]
  · intro i
    have h1 := ((X.moves_apply_coordinate_eq _ hlev i ⟨a i, tuple_mem_productChartRing X.C₁ i⟩ rfl).1 true z hz)
    rw [h1]
    show P ⟨a i, _⟩ = j (π ⟨a i, h1S (tuple_mem_productChartRing X.C₁ i)⟩)
    rw [hπ.2.2 i _ rfl, hjP ⟨a i, mem_adjoinTuple i⟩, hPa]

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.GaussSolutions

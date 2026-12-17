import Desingularization.SemistableReduction.EquivariantFamilies.ProductChartApproximation
open IntermediateField MvPolynomial
open scoped NNReal
universe u

namespace Desingularization.SemistableReduction.EquivariantActions.ProductChartNear
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1}

theorem map_ne_zero_of_norm_eq_one_productChartRing {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L) (φ : productChartRing C a →ₐ[k] Ω) (f : productChartRing C a)
    (hf : ‖(f : Ω)‖ = 1) : φ f ≠ 0 :=
  map_ne_zero_of_norm_eq_one_centerSubalgebra _ φ f hf

theorem isCentredPoint_of_near (C : MonomialChart (normValuation Ω) K) (π₀ π' : productChartRing C a →ₐ[k] Ω) (hπ₀ : IsCentredPoint (productChartRing C a) C.x π₀)
    (Λ : C.R →ₐ[k] Ω) (hR : ∀ f : C.R, π' (Subalgebra.inclusion (MonomialElements.localRing_le_productChartRing C a) f) = Λ f)
    (hΛx : ∀ i, ‖Λ ⟨C.x i, (C.x_mem i).1⟩‖ = ‖C.x i‖) (hc : ∀ f, ‖π' f - π₀ f‖ < 1) :
    IsCentredPoint (productChartRing C a) C.x π' := by
  refine ⟨fun f => ⟨BallPointLevels.norm_le_one_of_norm_sub_lt_one (hπ₀.1 f).1 (hc f), fun hf => ?_⟩, fun i f hf => ?_⟩
  · have h0 := (hπ₀.1 f).2 hf
    have e : π' f = (π' f - π₀ f) + π₀ f := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hc f) h0)
  · have e : f = Subalgebra.inclusion (MonomialElements.localRing_le_productChartRing C a) ⟨C.x i, (C.x_mem i).1⟩ :=
      Subtype.ext hf
    rw [e, hR]
    exact hΛx i

theorem comp_inclusion_firstChart_eq (X : ChartTowerData p K a FF ℓA) (π' : productChartRing X.C₂ a →ₐ[k] Ω) (Λ : X.C₂.R →ₐ[k] Ω) (v : Fin N → Ω)
    (hR : ∀ f : X.C₂.R, π' (Subalgebra.inclusion (MonomialElements.localRing_le_productChartRing X.C₂ a) f) = Λ f)
    (ha : ∀ i (f : productChartRing X.C₂ a), (f : Ω) = a i → π' f = v i) (P₁ : productChartRing X.C₁ a →ₐ[k] Ω)
    (hP₁ : ∀ (f : productChartRing X.C₁ a) (hf : (f : Ω) ∈ X.C₁.R), P₁ f = Λ ⟨f, (X.h₂ true).le.1.1 hf⟩)
    (hPa : ∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → P₁ f = v i) :
    π'.comp (Subalgebra.inclusion (BallPointLevels.firstChart_productChartRing_le_secondChart X)) = P₁ := by
  have h12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  refine (BallPointLevels.productChartRing_algHom_ext X.C₁ P₁ (π'.comp (Subalgebra.inclusion (BallPointLevels.firstChart_productChartRing_le_secondChart X))) (fun f hf => ?_)
    (fun i f hf => ?_) (fun f hf => ?_)).symm
  · rw [AlgHom.comp_apply]
    have e : Subalgebra.inclusion (BallPointLevels.firstChart_productChartRing_le_secondChart X) f =
        Subalgebra.inclusion (MonomialElements.localRing_le_productChartRing X.C₂ a) ⟨f, h12 hf⟩ := Subtype.ext rfl
    rw [e, hR, hP₁ f hf]
  · have hf' : ((Subalgebra.inclusion (BallPointLevels.firstChart_productChartRing_le_secondChart X) f : productChartRing X.C₂ a) : Ω) = a i := by
      rw [Subalgebra.coe_inclusion]
      exact hf
    rw [AlgHom.comp_apply, hPa i f hf, ha i _ hf']
  · have hf' : ‖((Subalgebra.inclusion (BallPointLevels.firstChart_productChartRing_le_secondChart X) f : productChartRing X.C₂ a) : Ω)‖ = 1 := by
      rw [Subalgebra.coe_inclusion]
      exact hf
    rw [AlgHom.comp_apply]
    exact map_ne_zero_of_norm_eq_one_productChartRing X.C₂ π' _ hf'

end Desingularization.SemistableReduction.EquivariantActions.ProductChartNear

namespace Desingularization.SemistableReduction.EquivariantActions.MapsOntoGaussBall
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1}

theorem isRestrictionOfPoint_of_near (X : ChartTowerData p K a FF ℓA) (hG : IsGaussTuple (normValuation Ω) K.val a 1) (π₀ : productChartRing X.C₂ a →ₐ[k] Ω)
    (hπ₀ : IsCentredPoint (productChartRing X.C₂ a) X.C₂.x π₀) (Λ : X.C₂.R →ₐ[k] Ω)
    (hΛ : ∀ f : X.C₂.R, ‖Λ f - π₀ (Subalgebra.inclusion (MonomialElements.localRing_le_productChartRing X.C₂ a) f)‖ < 1)
    (hΛx : ∀ i, ‖Λ ⟨X.C₂.x i, (X.C₂.x_mem i).1⟩‖ = ‖X.C₂.x i‖) (v : Fin N → Ω)
    (hv : ∀ i (f : productChartRing X.C₂ a), (f : Ω) = a i → ‖v i - π₀ f‖ < 1) (P₁ : productChartRing X.C₁ a →ₐ[k] Ω)
    (hP₁ : ∀ (f : productChartRing X.C₁ a) (hf : (f : Ω) ∈ X.C₁.R), P₁ f = Λ ⟨f, (X.h₂ true).le.1.1 hf⟩)
    (hPa : ∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → P₁ f = v i) : BallPointLevels.IsRestrictionOfPoint X P₁ := by
  obtain ⟨π', hR, ha, hc⟩ := ProductChartNear.exists_productChartRing_algHom_near X.C₂ hG π₀ (fun f => (hπ₀.1 f).1) Λ hΛ v hv
  exact ⟨BallPointLevels.firstChart_productChartRing_le_secondChart X, π', ProductChartNear.isCentredPoint_of_near X.C₂ π₀ π' hπ₀ Λ hR hΛx hc,
    ProductChartNear.comp_inclusion_firstChart_eq X π' Λ v hR ha P₁ hP₁ hPa⟩

end Desingularization.SemistableReduction.EquivariantActions.MapsOntoGaussBall

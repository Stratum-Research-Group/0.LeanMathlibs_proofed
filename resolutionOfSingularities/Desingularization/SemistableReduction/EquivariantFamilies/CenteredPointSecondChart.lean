import Desingularization.SemistableReduction.EquivariantFamilies.SpecializationAlgebraicClosure
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints.BallPointLevels
namespace LocalHenselizationBoundary
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem productChartRing_firstChart_le_secondChart (X : ChartTowerData p K a FF ℓA) : productChartRing X.C₁ a ≤ productChartRing X.C₂ a := by
  have h12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  rintro f ⟨g, hg, h, hh, h1, rfl⟩
  exact ⟨g, sup_le_sup_right h12 _ hg, h, sup_le_sup_right h12 _ hh, h1, rfl⟩

theorem exists_isCentredPoint_secondChart_extending (X : ChartTowerData p K a FF ℓA) (hG : IsGaussTuple (normValuation Ω) K.val a 1) {L : IntermediateField k Ω}
    (C' : MonomialChart (normValuation Ω) L) (S : Subalgebra k Ω) (hC2S : X.C₂.R ≤ S)
    (hx2 : ∀ i, ∃ e : Fin C'.r → ℤ, X.C₂.x i / ∏ l, C'.x l ^ e l ∈ localHenselization (normValuation Ω) C'.R ∧
      ‖X.C₂.x i / ∏ l, C'.x l ^ e l‖ = 1) (hS : (S : Set Ω) = localHenselization (normValuation Ω) C'.R)
    (π : S →ₐ[k] Ω) (hπ : InUnitBall (normValuation Ω) S C'.x π) (v : Fin N → Ω) (hv : ∀ i, ‖v i - a i‖ < 1) :
    ∃ π₂ : productChartRing X.C₂ a →ₐ[k] Ω, IsCentredPoint (productChartRing X.C₂ a) X.C₂.x π₂ ∧
      (∀ f : X.C₂.R, π₂ (Subalgebra.inclusion (MonomialElements.localRing_le_productChartRing X.C₂ a) f) = π (Subalgebra.inclusion hC2S f)) ∧
      (∀ i (f : productChartRing X.C₂ a), (f : Ω) = a i → π₂ f = v i) := by
  let σ₀ : X.C₂.R →ₐ[k] Ω := π.comp (Subalgebra.inclusion hC2S)
  have hσ : ∀ f : X.C₂.R, ‖σ₀ f - f‖ < 1 := fun f => norm_sub_lt_one_of_inUnitBall hπ _
  obtain ⟨π₂, hπ₂1, hπ₂a, hπ₂c⟩ := exists_productChartRing_point_of_near X.C₂ hG σ₀ hσ v hv
  refine ⟨π₂, ⟨fun f => ⟨?_, fun hf => ?_⟩, fun i f hf => ?_⟩, hπ₂1, hπ₂a⟩
  · exact norm_le_one_of_norm_sub_lt_one (norm_le_one_of_mem_productChartRing X.C₂ hG f) (hπ₂c f)
  · calc ‖π₂ f‖ = ‖(π₂ f - (f : Ω)) + (f : Ω)‖ := by rw [sub_add_cancel]
      _ ≤ max ‖π₂ f - (f : Ω)‖ ‖(f : Ω)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := max_lt (hπ₂c f) hf
  · have e : f = Subalgebra.inclusion (MonomialElements.localRing_le_productChartRing X.C₂ a) ⟨X.C₂.x i, (X.C₂.x_mem i).1⟩ := Subtype.ext hf
    rw [e, hπ₂1]
    obtain ⟨ex, hex, hex1⟩ := hx2 i
    exact norm_map_eq_of_div_monomial_norm_one C' S hS π hπ (Subalgebra.inclusion hC2S ⟨X.C₂.x i, (X.C₂.x_mem i).1⟩) ex hex hex1

theorem apply_ne_zero_of_norm_eq_one {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L) (φ : productChartRing C a →ₐ[k] Ω) (f : productChartRing C a)
    (h1 : ‖(f : Ω)‖ = 1) : φ f ≠ 0 := by
  obtain ⟨g, hg, h, hh, hn, hf⟩ := (f.2 : (f : Ω) ∈ localizationSetAtCenter (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a)))
  have hn' : ‖h‖ = 1 := by have e : ‖h‖₊ = 1 := hn; rw [← coe_nnnorm, e]; rfl
  have h0 : h ≠ 0 := by rintro rfl; simp at hn'
  have hg1 : ‖g‖ = 1 := by rw [hf, norm_div, hn', div_one] at h1; exact h1
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg1
  have hg1' : normValuation Ω g = 1 := by rw [MonomialElements.normValuation_eq_nnnorm]; ext; simp [hg1]
  let fi : productChartRing C a := ⟨h / g, ⟨h, hh, g, hg, hg1', rfl⟩⟩
  have e : f * fi = 1 := Subtype.ext (by
    show (f : Ω) * (h / g) = 1
    rw [hf]; field_simp)
  intro e0
  have := congrArg φ e
  rw [map_mul, e0, zero_mul, map_one] at this
  exact zero_ne_one this

end LocalHenselizationBoundary
end Desingularization.SemistableReduction.EquivariantActions

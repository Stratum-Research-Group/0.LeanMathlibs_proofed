import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.NormPreservingGaussPointDef
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.UniformNearness
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.ThetaPushExtension Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend Desingularization.SemistableReduction.EquivariantActions.ShiftAction

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem nnnorm_parameter (Y : PushedEmbedding X) : ‖Y.u‖₊ = Y.ru := by
  have h := Y.gauss.1 (Fin.castAdd _ 0)
  rw [Fin.append_left, Fin.append_left, normValuation_apply] at h
  simpa using h

theorem norm_pushVariables (Y : PushedEmbedding X) (j : Fin X.e) : ‖Y.s' j‖ = 1 := by
  have h1 : ‖Y.s' j‖₊ = 1 := by
    have := Y.gauss.1 (Fin.natAdd 1 (Fin.castAdd X.e j))
    rw [Fin.append_right, Fin.append_right, Fin.append_left] at this
    exact this.trans (Pi.one_apply _)
  rw [← coe_nnnorm, h1]; rfl

theorem nnnorm_div_parameter_le_radius_of_norm_le_one (Y : PushedEmbedding X) {c : Fin X.e → Ω} (hcn : ∀ i, ‖c i‖ ≤ 1) (i : Fin X.e) : ‖c i / Y.u‖₊ ≤ X.ρ := by
  have hc : ‖c i‖₊ ≤ 1 := by exact_mod_cast hcn i
  rw [nnnorm_div, nnnorm_parameter]
  have hρ : 0 < X.ρ := lt_trans zero_lt_one X.ρ_gt
  calc ‖c i‖₊ / Y.ru ≤ 1 / Y.ru := by gcongr
    _ ≤ X.ρ := by
      rw [div_le_iff₀ Y.ru_pos]; exact Y.ru_gt.le

theorem secondExtensionMap_eq_fourthExtensionMap (hB : LargeField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k] (s : Fin X.e → Ω)
    (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) (b : chartSubring X.C₁) (b₃ : chartSubring X.C₃) (hb : (b : K) = b₃) :
    X.T₂ true (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (chartSubring X.C₂)) fun i => ((X.ν₂ : K) : Ω) * s i) b =
      X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (chartSubring X.C₄)) fun i => ((X.ν₄ : K) : Ω) * s i) b₃ := by
  have hs1 : ∀ i, ‖restrictPoint K.val (chartSubring X.C₄) X.ν₄ * s i‖ ≤ 1 := fun i => by
    have hν : X.ρ * ‖((X.ν₄ : K) : Ω)‖₊ ≤ 1 := X.ν_le.2.2
    have : ‖((X.ν₄ : K) : Ω)‖₊ * ‖s i‖₊ ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hs i) (zero_le)).trans (by rw [mul_comm]; exact hν)
    show ‖((X.ν₄ : K) : Ω) * s i‖ ≤ 1
    rw [norm_mul]
    exact_mod_cast this
  exact TowerExtensions.towerExtensionCompatible (X := X) hB inferInstance inferInstance inferInstance
    (restrictPoint K.val (chartSubring X.C₄)) TowerExtensions.UnitBallLifting.AdmissibleSpan.isAdmissible_span_norm_lt_one (restrictPoint K.val (chartSubring X.C₂))
    (fun b b' h => by simp only [restrictPoint, RingHom.comp_apply, Subring.coe_subtype, h]) s hs hs1 b b₃ hb

theorem subalgebra_val_comp_inclusion_apply {A B : Subalgebra k Ω} (h : A ≤ B) (f : A) :
    B.val.comp (Subalgebra.inclusion h) f = (f : Ω) := rfl

theorem comp_inclusion_apply {A B : Subalgebra k Ω} (h : A ≤ B) (π : B →ₐ[k] Ω) (f : A) :
    π.comp (Subalgebra.inclusion h) f = π ⟨(f : Ω), h f.2⟩ := rfl

theorem restrictToChartRing_apply (C : MonomialChart (normValuation Ω) K) {B : Subalgebra k Ω} (h : C.R ≤ B) (π : B →ₐ[k] Ω) (b : chartSubring C) :
    restrictToChartRing C h π b = π ⟨((b : K) : Ω), h b.2⟩ := rfl

noncomputable def basePoint (X : ChartTowerData p K a FF ℓA) : productChartRing X.C₁ a →ₐ[k] Ω :=
  (productChartRing X.C₂ a).val.comp (Subalgebra.inclusion (productChartRing_mono (X.h₂ true).le.1.1))

theorem productChartRing_firstChart_le_secondChart (X : ChartTowerData p K a FF ℓA) : productChartRing X.C₁ a ≤ productChartRing X.C₂ a := productChartRing_mono (X.h₂ true).le.1.1

theorem basePoint_apply (f : productChartRing X.C₁ a) : basePoint X f = f := subalgebra_val_comp_inclusion_apply _ f

theorem chartSubring_firstChart_le_thirdChart (X : ChartTowerData p K a FF ℓA) : chartSubring X.C₁ ≤ chartSubring X.C₃ :=
  (TowerExtensions.ChartSubring.chartSubring_mono (X.h₂ true).le.1.1).trans (TowerExtensions.ChartSubring.chartSubring_mono (X.h₃ true).le.1.1)

theorem letterMove_apply_eq_secondExtensionMap (π : productChartRing X.C₂ a →ₐ[k] Ω) (hπ : IsCentredPoint (productChartRing X.C₂ a) X.C₂.x π) (s : Fin X.e → Ω)
    (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) (f : productChartRing X.C₁ a) (b : chartSubring X.C₁) (hf : (f : Ω) = ((b : K) : Ω)) :
    X.mΘ true s (π.comp (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X))) f =
      X.T₂ true (Desingularization.HenselianFunctions.evalPoint (restrictToChartRing X.C₂ (localRing_le_productChartRing X.C₂) π) fun i => restrictToChartRing X.C₂ (localRing_le_productChartRing X.C₂) π X.ν₂ * s i) b := by
  have e := congrArg (fun φ : chartSubring X.C₁ →+* Ω => φ b)
    ((X.mΘ_eq (productChartRing_firstChart_le_secondChart X) (localRing_le_productChartRing X.C₁) (localRing_le_productChartRing X.C₂) π hπ).1 true s hs)
  simp only [restrictToChartRing_apply] at e
  have ef : f = ⟨((b : K) : Ω), localRing_le_productChartRing X.C₁ b.2⟩ := Subtype.ext hf
  rw [ef]; exact e

theorem restrictToChartRing_val_apply (b : chartSubring X.C₂) : restrictToChartRing X.C₂ (localRing_le_productChartRing X.C₂) (productChartRing X.C₂ a).val b = restrictPoint K.val (chartSubring X.C₂) b := rfl

theorem basePoint_mem_pointLevel_six (hga : IsGaussTuple (normValuation Ω) K.val a 1) : basePoint X ∈ X.Lev 6 := X.lev_top (productChartRing_firstChart_le_secondChart X) _ (isCentredPoint_val_productChartRing_secondChart hga)

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.UniformNearness

import Desingularization.SemistableReduction.FormalFlows.ProductChartRingEvaluation
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.UnitBallLifting Desingularization.SemistableReduction.EquivariantActions.ChartExtension
namespace FieldRangeEnvelope
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

def equivFieldRange (Qb : L →ₐ[k] Ω) : L ≃ₐ[k] Qb.fieldRange := AlgEquiv.ofInjectiveField Qb

def compFieldRangeSymm (Qb ϑ : L →ₐ[k] Ω) : Qb.fieldRange →ₐ[k] Ω := ϑ.comp (equivFieldRange Qb).symm.toAlgHom

theorem compFieldRangeSymm_apply (Qb ϑ : L →ₐ[k] Ω) (x : Qb.fieldRange) (y : L) (h : (x : Ω) = Qb y) :
    compFieldRangeSymm Qb ϑ x = ϑ y := by
  have e : x = equivFieldRange Qb y := Subtype.ext (by rw [h]; rfl)
  show ϑ ((equivFieldRange Qb).symm x) = ϑ y
  rw [e, AlgEquiv.symm_apply_apply]

theorem mem_adjoin_image_iff (φ : L →ₐ[k] Ω) (s : Set L) {x : Ω} :
    x ∈ Algebra.adjoin k ((fun f => φ f) '' s) ↔ ∃ y ∈ Algebra.adjoin k s, φ y = x := by
  rw [show (fun f => φ f) = (φ : L → Ω) from rfl, ← AlgHom.map_adjoin]
  exact Subalgebra.mem_map

theorem mem_localizationAtCenter_of_mem {B : Subalgebra k Ω} {x : Ω} (hx : x ∈ B) : x ∈ localizationSetAtCenter (normValuation Ω) B :=
  ⟨x, hx, 1, one_mem _, map_one _, (div_one x).symm⟩

theorem compFieldRangeSymm_mem_fieldRange (Qb ϑ : L →ₐ[k] Ω) (x : Qb.fieldRange) : compFieldRangeSymm Qb ϑ x ∈ ϑ.fieldRange :=
  AlgHom.mem_fieldRange.2 ⟨_, rfl⟩

theorem exists_compFieldRangeSymm_eq (Qb ϑ : L →ₐ[k] Ω) (y : Ω) (hy : y ∈ ϑ.fieldRange) : ∃ x, compFieldRangeSymm Qb ϑ x = y := by
  obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hy
  exact ⟨⟨Qb f, AlgHom.mem_fieldRange.2 ⟨f, rfl⟩⟩, compFieldRangeSymm_apply Qb ϑ _ f rfl⟩

variable (hk : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) (Qb ϑ : L →ₐ[k] Ω) (H₀ H : Finset L)
  (B₀ : Subalgebra k Ω) (hB₀ : B₀ = Algebra.adjoin k ((fun f => Qb f) '' (H₀ : Set L)))
  (hB1 : ∀ x ∈ B₀, ‖x‖ ≤ 1) (hH0 : H₀ ⊆ H) (hH : ∀ h ∈ H, ‖ϑ h‖ = ‖Qb h‖)
  (hlt : ∀ y ∈ Algebra.adjoin k (H₀ : Set L), ‖Qb y‖ < 1 → ‖ϑ y‖ < 1)
  (F : IntermediateField k Ω) (C' : MonomialChart (normValuation Ω) F)
  (hC' : (C'.R : Set Ω) = localizationSetAtCenter (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (H₀ : Set L))))

include hB₀ in
theorem mem_fieldRange_of_mem_subalgebra (x : Ω) (hx : x ∈ B₀) : x ∈ Qb.fieldRange := by
  rw [hB₀, mem_adjoin_image_iff] at hx
  obtain ⟨y, -, rfl⟩ := hx
  exact AlgHom.mem_fieldRange.2 ⟨y, rfl⟩

include hk hB₀ hB1 hH0 hH hlt in
theorem norm_compFieldRangeSymm_le_one (x : Qb.fieldRange) (hx : (x : Ω) ∈ B₀) :
    ‖compFieldRangeSymm Qb ϑ x‖ ≤ 1 ∧ (‖(x : Ω)‖ < 1 → ‖compFieldRangeSymm Qb ϑ x‖ < 1) := by
  rw [hB₀, mem_adjoin_image_iff] at hx
  obtain ⟨y, hy, hyx⟩ := hx
  rw [compFieldRangeSymm_apply Qb ϑ x y hyx.symm]
  refine ⟨norm_le_one_of_mem_adjoin hk ϑ _ (fun h hh => ?_) y hy, fun h1 => hlt y hy (by rw [hyx]; exact h1)⟩
  rw [hH h (hH0 hh)]
  exact hB1 _ (by rw [hB₀]; exact Algebra.subset_adjoin ⟨h, hh, rfl⟩)

include hB₀ hC' in
theorem compFieldRangeSymm_mem_localRing (x : Qb.fieldRange) (hx : (x : Ω) ∈ B₀) : compFieldRangeSymm Qb ϑ x ∈ C'.R := by
  rw [hB₀, mem_adjoin_image_iff] at hx
  obtain ⟨y, hy, hyx⟩ := hx
  rw [compFieldRangeSymm_apply Qb ϑ x y hyx.symm]
  have : ϑ y ∈ (C'.R : Set Ω) := by
    rw [hC']
    exact mem_localizationAtCenter_of_mem ((mem_adjoin_image_iff ϑ _).2 ⟨y, hy, rfl⟩)
  exact this

include hB₀ hC' in
theorem exists_eq_compFieldRangeSymm_div_of_mem_localRing (y : Ω) (hy : y ∈ C'.R) : ∃ g h : Qb.fieldRange, (g : Ω) ∈ B₀ ∧ (h : Ω) ∈ B₀ ∧
    ‖compFieldRangeSymm Qb ϑ h‖ = 1 ∧ y = compFieldRangeSymm Qb ϑ g / compFieldRangeSymm Qb ϑ h := by
  have hy' : y ∈ (C'.R : Set Ω) := hy
  rw [hC'] at hy'
  obtain ⟨g', hg', h', hh', hw, rfl⟩ := hy'
  obtain ⟨g0, hg0, rfl⟩ := (mem_adjoin_image_iff ϑ _).1 hg'
  obtain ⟨h0, hh0, rfl⟩ := (mem_adjoin_image_iff ϑ _).1 hh'
  refine ⟨⟨Qb g0, AlgHom.mem_fieldRange.2 ⟨g0, rfl⟩⟩, ⟨Qb h0, AlgHom.mem_fieldRange.2 ⟨h0, rfl⟩⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [hB₀]; exact (mem_adjoin_image_iff Qb _).2 ⟨g0, hg0, rfl⟩
  · rw [hB₀]; exact (mem_adjoin_image_iff Qb _).2 ⟨h0, hh0, rfl⟩
  · rw [compFieldRangeSymm_apply Qb ϑ _ h0 rfl]; exact norm_eq_one_of_normValuation_eq_one hw
  · exact (congrArg₂ (· / ·) (compFieldRangeSymm_apply Qb ϑ _ g0 rfl) (compFieldRangeSymm_apply Qb ϑ _ h0 rfl)).symm

end
end FieldRangeEnvelope
end Desingularization.SemistableReduction.EquivariantActions

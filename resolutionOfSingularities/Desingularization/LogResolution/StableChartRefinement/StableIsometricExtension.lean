import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.InvariantHenselizationExistence
import Desingularization.LogResolution.StableChartRefinement.FamilyMapsUnitBalls
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace FamilyEquivariance
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

def IsStableIsometricExtension (Z : GaussExtension Y) (t : Fin n) (g₁ : Ω ≃ₐ[k] Ω) : Prop := (∀ y, ‖g₁ y‖ = ‖y‖) ∧
  (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g₁ f = (Y.FF₁ t).g f) ∧ (∀ i, g₁ (Z.b i) = Z.b i) ∧
  MapsCenterToHenselization Y.pushedGround Z.R₁ (Fin.append a Y.c) g₁

variable {Z : GaussExtension Y} {t : Fin n} {g₁ : Ω ≃ₐ[k] Ω}

theorem apply_append_familyParams_eq (hg : IsStableIsometricExtension Z t g₁) (i : Fin (N + X.e)) : g₁ (Fin.append a Y.c i) = Fin.append a Y.c i := by
  have hm : Fin.append a Y.c i ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c) :=
    (le_sup_right : _ ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c)) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
  rw [hg.2.1 _ hm]
  exact (Y.FF₁ t).apply_param_eq i

theorem norm_symm_apply_eq_of_isStableIsometricExtension (hg : IsStableIsometricExtension Z t g₁) : ∀ y, ‖g₁.symm y‖ = ‖y‖ := fun y => by
  rw [← hg.1 (g₁.symm y), AlgEquiv.apply_symm_apply]

theorem nonempty_invariantHenselization (hB : IsLargeHahnField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] (Z : GaussExtension Y) (t : Fin n)
    (g₁ : Ω ≃ₐ[k] Ω) (hg : IsStableIsometricExtension Z t g₁) : Nonempty (ChartDynamics.CompatibleAutomorphisms.InvariantHenselization Z g₁) := by
  have hw := ChartDynamics.CompatibleAutomorphisms.normValuation_algebraMap_eq_one hB
  obtain ⟨C, hC, -, hG, -⟩ := existsProductChart hw Z.Qb.fieldRange Z.R₁ _ (Fin.append a Y.c) (ChartDynamics.CompatibleAutomorphisms.isGaussTuple_append_over_extendedPoint Z)
  have hG' := hG _ Z.chart_isCenterOfFiniteType
  obtain ⟨H⟩ := LocalHenselization.nonempty_henselizationSubalgebra (chartHenselizationClosed_of_chartIsIntegrallyClosed hw (Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.chartIsIntegrallyClosed_of_isTrivialOn hw)) C hG'
    (B := centerSubalgebraSupAdjoin Z.R₁ (Fin.append a Y.c)) (by rw [hC, centerSubalgebra_centerSubalgebra])
  let S := H.S
  have hS := H.coe
  have hCS : centerSubalgebraSupAdjoin Z.R₁ (Fin.append a Y.c) ≤ S := H.le_subalgebra
  have hle := H.le_one
  have hinv := H.inv
  have hl : IsUniformlyNearId Y.pushedGround g₁ := by
    obtain ⟨ρ, h1, h2⟩ := (Y.FF₁ t).isUniformlyNearId_toAlgEquiv
    refine ⟨ρ, h1, fun c hc => ?_⟩
    rw [hg.2.1 c ((le_sup_left : Y.Q.fieldRange ≤ _) (movedGround_subset_fieldRange Y.Q c hc))]
    exact h2 c hc
  have hsub : Z.R₁.R ⊔ Algebra.adjoin k (Set.range a) ≤
      Z.R₁.R ⊔ Algebra.adjoin k (Set.range (Fin.append a Y.c)) :=
    sup_le_sup_left (Algebra.adjoin_mono (by
      rintro _ ⟨i, rfl⟩
      exact ⟨Fin.castAdd X.e i, Fin.append_left _ _ _⟩)) _
  have hRS : centerSubalgebraSupAdjoin Z.R₁ a ≤ S := by
    rintro f ⟨p, hp, q, hq, h1, e⟩
    exact hCS ⟨p, hsub hp, q, hsub hq, h1, e⟩
  have hgS : ∀ f ∈ S, g₁ f ∈ S :=
    ChartDynamics.CompatibleAutomorphisms.map_mem_subalgebra_of_isUniformlyNearId H g₁ hg.1 hl (apply_append_familyParams_eq hg) (fun f hf => (hg.2.2.2.1 f hf).1)
  have hgS' : ∀ f ∈ S, g₁.symm f ∈ S :=
    ChartDynamics.CompatibleAutomorphisms.map_mem_subalgebra_of_isUniformlyNearId H g₁.symm (norm_symm_apply_eq_of_isStableIsometricExtension hg) (hl.symm hg.1)
      (fun i => (g₁.symm_apply_eq).2 (apply_append_familyParams_eq hg i).symm) (fun f hf => (hg.2.2.2.1 f hf).2)
  refine ⟨⟨S, hS, C, hC, hCS, hRS, fun f hf => ?_, fun f hf h1 => hinv f hf ?_, hgS, hgS', hG',
    isFull_adjoinTuple Z.isValuedFunctionFieldOverGround_extendedPoint.1.1 Z.isFull_extendedPoint_fieldRange (ChartDynamics.CompatibleAutomorphisms.isGaussTuple_append_over_extendedPoint Z)⟩⟩
  · have := hle f hf
    change ‖f‖₊ ≤ 1 at this
    exact_mod_cast this
  · change ‖f‖₊ = 1
    exact Subtype.ext h1

theorem movesBoundaryByUnits_of_isStableIsometricExtension {g : Ω ≃ₐ[k] Ω} (hg : IsStableIsometricExtension Z t g₁) (E : ChartDynamics.CompatibleAutomorphisms.InvariantHenselization Z g) : E.MovesBoundaryByUnits g₁ := by
  intro i
  have hx := Z.R₁.monomialCoords_ne_zero i
  refine ⟨g₁ (Z.R₁.x i) / Z.R₁.x i, ?_, ?_, ?_⟩
  · have h := hg.2.2.2.2 i
    have : g₁ (Z.R₁.x i) / Z.R₁.x i ∈ (E.S : Set Ω) := by
      rw [E.hS]
      exact h
    exact this
  · rw [norm_div, hg.1, div_self (norm_ne_zero_iff.2 hx)]
  · rw [mul_div_cancel₀ _ hx]

theorem movesBoundaryByUnits_symm_of_isStableIsometricExtension {g : Ω ≃ₐ[k] Ω} (hg : IsStableIsometricExtension Z t g₁) (E : ChartDynamics.CompatibleAutomorphisms.InvariantHenselization Z g) (hS' : ∀ f ∈ E.S, g₁.symm f ∈ E.S) :
    E.MovesBoundaryByUnits g₁.symm := by
  intro i
  obtain ⟨w, hw, hw1, he⟩ := movesBoundaryByUnits_of_isStableIsometricExtension hg E i
  have hw1' : ‖g₁.symm w‖ = 1 := by
    rw [norm_symm_apply_eq_of_isStableIsometricExtension hg]
    exact hw1
  have hw0 : g₁.symm w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hw1'
    exact zero_ne_one hw1'
  refine ⟨(g₁.symm w)⁻¹, E.inv _ (hS' _ hw) hw1', by rw [norm_inv, hw1', inv_one], ?_⟩
  have h2 : Z.R₁.x i = g₁.symm (Z.R₁.x i) * g₁.symm w := by
    rw [← map_mul, ← he, AlgEquiv.symm_apply_apply]
  rw [eq_mul_inv_iff_mul_eq₀ hw0]
  exact h2.symm

end
end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall

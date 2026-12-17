import Desingularization.SemistableReduction.EquivariantFamilies.HenselianFunctionUnitNorm
import Desingularization.SemistableReduction.StableCharts.NearbyPointExtension
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions.MapsIntoGaussBall
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GenericShiftDynamics Desingularization.SemistableReduction.FormalFlows.TowerExtensions.CompatibleAutomorphisms
open Desingularization.SemistableReduction.EquivariantActions.HenselianRepresentation

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem eval₂_mem_adjoin_union_range (R : Subalgebra k Ω) {M : ℕ} (x : Fin M → Ω) (P : MvPolynomial (Fin M) R)
    (T : Set Ω) (hT : ∀ m ∈ P.support, ((P.coeff m : R) : Ω) ∈ T) :
    eval₂ (R.val : R →+* Ω) x P ∈ Algebra.adjoin k (T ∪ Set.range x) := by
  rw [MvPolynomial.eval₂_eq]
  apply Subalgebra.sum_mem
  intro m hm
  have hc : ((P.coeff m : R) : Ω) ∈ Algebra.adjoin k (T ∪ Set.range x) :=
    Algebra.subset_adjoin (Set.mem_union_left _ (hT m hm))
  have hx : ∀ i, x i ∈ Algebra.adjoin k (T ∪ Set.range x) := fun i =>
    Algebra.subset_adjoin (Set.mem_union_right _ ⟨i, rfl⟩)
  refine Subalgebra.mul_mem _ hc ?_
  exact Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hx i) _

def extendedEmbeddingOrZero (Z : LaterGaussExtension Y) (x : Ω) : Ω := by
  classical
  exact if hx : x ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b then Z.Qb ⟨x, hx⟩ else 0

theorem extendedEmbeddingOrZero_eq (Z : LaterGaussExtension Y) {x : Ω} (hx : x ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) : extendedEmbeddingOrZero Z x = Z.Qb ⟨x, hx⟩ := by
  unfold extendedEmbeddingOrZero
  rw [dif_pos hx]

theorem chart_localRing_le_productChartRing (Z : LaterGaussExtension Y) : Z.R₁.R ≤ productChartRing Z.R₁ (Fin.append a Y.c) := fun x hx =>
  ⟨x, (le_sup_left : Z.R₁.R ≤ Z.R₁.R ⊔ Algebra.adjoin k (Set.range (Fin.append a Y.c))) hx, 1, one_mem _,
    by simp, by simp⟩

theorem inv_mem_of_norm_eq_one {A : Subalgebra k Ω} (ψ : A →ₐ[k] Ω) {U V : Finset Ω} (hVU : V ⊆ U) (hUA : (U : Set Ω) ⊆ A)
    (hψU : ∀ f : A, (f : Ω) ∈ U → ‖(f : Ω)‖ = 1 → ‖ψ f‖ = 1) (hinv : ∀ f : A, ‖ψ f‖ = 1 → (f : Ω)⁻¹ ∈ A) :
    ∀ f ∈ V, ‖f‖ = 1 → f⁻¹ ∈ A := by
  intro f hf h1
  have hU : f ∈ U := hVU hf
  exact hinv ⟨f, hUA hU⟩ (hψU ⟨f, hUA hU⟩ hU h1)

end
end Desingularization.SemistableReduction.EquivariantActions.MapsIntoGaussBall

import Desingularization.LogResolution.HahnFieldEmbeddings.NormOneOnAdjoin
import Desingularization.LogResolution.StableChartRefinement.PointExtensionNear
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.PulledPointFunction
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.CompatibleAutomorphisms
open Desingularization.LogResolution.AdditiveWords.IdentityPrinciple

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem eval₂_mem_adjoin_union_range (R : Subalgebra k Ω) {M : ℕ} (x : Fin M → Ω) (P : MvPolynomial (Fin M) R)
    (T : Set Ω) (hT : ∀ m ∈ P.support, ((P.coeff m : R) : Ω) ∈ T) :
    eval₂ (R.val : R →+* Ω) x P ∈ Algebra.adjoin k (T ∪ Set.range x) := by
  rw [MvPolynomial.eval₂_eq]
  refine Subalgebra.sum_mem _ fun m hm => ?_
  have hc : ((P.coeff m : R) : Ω) ∈ Algebra.adjoin k (T ∪ Set.range x) :=
    Algebra.subset_adjoin (Set.mem_union_left _ (hT m hm))
  have hx : ∀ i, x i ∈ Algebra.adjoin k (T ∪ Set.range x) := fun i =>
    Algebra.subset_adjoin (Set.mem_union_right _ ⟨i, rfl⟩)
  exact Subalgebra.mul_mem _ hc (Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hx i) _)

def extendedPointFun (Z : GaussExtension Y) (x : Ω) : Ω := by
  classical
  exact if hx : x ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b then Z.Qb ⟨x, hx⟩ else 0

theorem extendedPointFun_eq (Z : GaussExtension Y) {x : Ω} (hx : x ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) : extendedPointFun Z x = Z.Qb ⟨x, hx⟩ := by
  unfold extendedPointFun
  rw [dif_pos hx]

theorem chart_centerRing_le_centerSubalgebraAdjoin (Z : GaussExtension Y) : Z.R₁.R ≤ centerSubalgebraSupAdjoin Z.R₁ (Fin.append a Y.c) := fun x hx =>
  ⟨x, (le_sup_left : Z.R₁.R ≤ Z.R₁.R ⊔ Algebra.adjoin k (Set.range (Fin.append a Y.c))) hx, 1, one_mem _,
    by simp, by simp⟩

theorem inv_mem_of_norm_eq_one_of_subset {A : Subalgebra k Ω} (ψ : A →ₐ[k] Ω) {U V : Finset Ω} (hVU : V ⊆ U) (hUA : (U : Set Ω) ⊆ A)
    (hψU : ∀ f : A, (f : Ω) ∈ U → ‖(f : Ω)‖ = 1 → ‖ψ f‖ = 1) (hinv : ∀ f : A, ‖ψ f‖ = 1 → (f : Ω)⁻¹ ∈ A) :
    ∀ f ∈ V, ‖f‖ = 1 → f⁻¹ ∈ A := fun f hf h1 =>
  hinv ⟨f, hUA (hVU hf)⟩ (hψU ⟨f, hUA (hVU hf)⟩ (hVU hf) h1)

end
end Desingularization.LogResolution.AdditiveWords.PulledPointFunction

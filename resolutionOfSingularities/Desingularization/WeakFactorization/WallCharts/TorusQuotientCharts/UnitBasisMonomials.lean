import Desingularization.WeakFactorization.WallCharts.TorusQuotientCharts.KernelCone
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.WallCharts.TorusQuotientCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization
universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {C : ToricChart k K}
variable {r : ℕ} (ψ : C.weightHom.ker ≃+ (Fin r → ℤ))

theorem closure_kernelCone_eq_top {a : Fin C.dim → ℤ} (haP : a ∈ C.exponentCone) (ha0 : C.weight a = 0) (ha : ∀ i : Fin C.dim, (i : ℕ) < C.numPolynomialCoords → 0 < a i) :
    AddSubgroup.closure (kernelCone C ψ : Set (Fin r → ℤ)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨N, hN⟩ := exists_nat_nonneg_add_mul ha ((ψ.symm x : C.weightHom.ker) : Fin C.dim → ℤ)
  set v : Fin r → ℤ := ψ ⟨a, AddMonoidHom.mem_ker.2 ha0⟩ with hv
  have hvK : v ∈ kernelCone C ψ := by
    rw [mem_kernelCone_iff, hv, AddEquiv.symm_apply_apply]
    exact haP
  have hxK : x + N • v ∈ kernelCone C ψ := by
    rw [mem_kernelCone_iff, map_add, map_nsmul, hv, AddEquiv.symm_apply_apply]
    intro j hj
    have := hN j hj
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_nsmul, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    linarith
  have hsub : x = (x + N • v) - N • v := by abel
  rw [hsub]
  exact AddSubgroup.sub_mem _ (AddSubgroup.subset_closure hxK)
    (AddSubgroup.subset_closure (AddSubmonoid.nsmul_mem _ hvK N))

theorem exists_nsmul_sub_mem_kernelCone {a : Fin C.dim → ℤ} (ha0 : C.weight a = 0) (ha : ∀ i : Fin C.dim, (i : ℕ) < C.numPolynomialCoords → 0 < a i) :
    ∀ b ∈ kernelCone C ψ, ∃ N : ℕ, N • ψ ⟨a, AddMonoidHom.mem_ker.2 ha0⟩ - b ∈ kernelCone C ψ := by
  intro b _
  obtain ⟨N, hN⟩ := exists_nat_nonneg_add_mul ha (-((ψ.symm b : C.weightHom.ker) : Fin C.dim → ℤ))
  refine ⟨N, ?_⟩
  rw [mem_kernelCone_iff, map_sub, map_nsmul, AddEquiv.symm_apply_apply]
  intro j hj
  have := hN j hj
  simp only [AddSubgroup.coe_sub, AddSubgroup.coe_nsmul, Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply,
    Pi.neg_apply] at this ⊢
  linarith

theorem mem_kernelCone_of_mem {a : Fin C.dim → ℤ} (haP : a ∈ C.exponentCone) (ha0 : C.weight a = 0) :
    ψ ⟨a, AddMonoidHom.mem_ker.2 ha0⟩ ∈ kernelCone C ψ := by
  rw [mem_kernelCone_iff, AddEquiv.symm_apply_apply]
  exact haP

noncomputable def unitBasis : Fin r → Kˣ := fun i =>
  C.monomialHom (Multiplicative.ofAdd ((ψ.symm (Pi.single i 1) : C.weightHom.ker) : Fin C.dim → ℤ))

theorem laurentMonomial_unitBasis (a : Fin r → ℤ) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (unitBasis ψ) a = C.monomial (ψ.symm a) := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial unitBasis
    ToricChart.monomial
  congr 1
  simp_rw [← map_zpow, ← map_prod, ← ofAdd_zsmul, ← ofAdd_sum]
  congr 2
  conv_rhs => rw [← Finset.univ_sum_single a]
  simp_rw [← AddSubgroup.coe_zsmul, ← AddSubgroup.val_finsetSum, ← map_zsmul, ← map_sum]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Pi.single_smul, smul_eq_mul, mul_one]

theorem chartMonomial_zero : C.monomial 0 = 1 := by
  simp [ToricChart.monomial]

theorem chartMonomial_add (x y : Fin C.dim → ℤ) : C.monomial (x + y) = C.monomial x * C.monomial y := by
  simp [ToricChart.monomial, ofAdd_add, map_mul]

theorem image_chartMonomial_eq : (fun m : C.weightHom.ker => C.monomial m) '' {m | (m : Fin C.dim → ℤ) ∈ C.exponentCone} =
    {f | ∃ a ∈ kernelCone C ψ, f = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (unitBasis ψ) a} := by
  ext f
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨m, hm, rfl⟩
    refine ⟨ψ m, ?_, ?_⟩
    · rw [mem_kernelCone_iff, AddEquiv.symm_apply_apply]
      exact hm
    · rw [laurentMonomial_unitBasis, AddEquiv.symm_apply_apply]
  · rintro ⟨a, ha, rfl⟩
    refine ⟨ψ.symm a, (mem_kernelCone_iff ψ a).1 ha, ?_⟩
    rw [laurentMonomial_unitBasis]

theorem nonzero_kernelCone_monomials_eq : {f | ∃ a ∈ kernelCone C ψ, a ≠ 0 ∧ f = ((∏ i, unitBasis ψ i ^ a i : Kˣ) : K)} =
    {f | ∃ m ∈ C.exponentCone, C.weight m = 0 ∧ m ≠ 0 ∧ f = C.monomial m} := by
  have hL : ∀ a : Fin r → ℤ, ((∏ i, unitBasis ψ i ^ a i : Kˣ) : K) = C.monomial (ψ.symm a) :=
    fun a => laurentMonomial_unitBasis ψ a
  ext f
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, ha0, rfl⟩
    refine ⟨((ψ.symm a : C.weightHom.ker) : Fin C.dim → ℤ), (mem_kernelCone_iff ψ a).1 ha,
      AddMonoidHom.mem_ker.1 (ψ.symm a).2, ?_, hL a⟩
    intro h
    apply ha0
    have h' : ψ.symm a = 0 := Subtype.ext h
    simpa using congrArg ψ h'
  · rintro ⟨m, hm, hw, hm0, rfl⟩
    refine ⟨ψ ⟨m, AddMonoidHom.mem_ker.2 hw⟩, ?_, ?_, ?_⟩
    · rw [mem_kernelCone_iff, AddEquiv.symm_apply_apply]
      exact hm
    · intro h
      apply hm0
      have h' : (⟨m, AddMonoidHom.mem_ker.2 hw⟩ : C.weightHom.ker) = 0 := by
        simpa using congrArg ψ.symm h
      exact congrArg Subtype.val h'
    · rw [hL, AddEquiv.symm_apply_apply]

end Desingularization.WeakFactorization.WallCharts.TorusQuotientCharts

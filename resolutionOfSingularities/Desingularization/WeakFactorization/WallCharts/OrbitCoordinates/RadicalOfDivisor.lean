import Desingularization.WeakFactorization.WallCharts.OrbitCoordinates.UntwistedCoordinates
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.WallCharts.OrbitCoordinates
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates Desingularization.SemistableReduction.BallFamilies.ExistsHomogeneousLogCoord Desingularization.WeakFactorization
universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
variable {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {F : GradedExtension k K L} {Wd : Wall F Y I} {R0 : Subalgebra k K}
variable (o : OrbitPoint F Wd R0) (lam : ℤ) (ν : Lˣ) (we : Fin o.logCoords.r → ℤ) (wy : Fin o.logCoords.c → ℤ)
variable (hν : _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra (ν : L)) (hy0 : ∀ j, o.logCoords.y j ≠ 0)

theorem prod_generators_monomialIndices : ∏ j ∈ Finset.univ.filter (fun j : Fin (generatorCount o lam wy) => (j : ℕ) < o.logCoords.r),
    (generators o lam ν we wy hy0 j : L) = ∏ i : Fin o.logCoords.r, (reducedMonomialCoord o lam ν we i : L) := by
  rw [Finset.prod_filter, Fin.prod_univ_add, Fin.prod_univ_add]
  have h1 : ∀ j : Fin (twistedCount o lam wy),
      ¬ ((Fin.castAdd (parameterCount lam) (Fin.natAdd o.logCoords.r j) : ℕ) < o.logCoords.r) := by
    intro j; simp
  have h2 : ∀ j : Fin (parameterCount lam),
      ¬ ((Fin.natAdd (o.logCoords.r + twistedCount o lam wy) j : ℕ) < o.logCoords.r) := by
    intro j; simp; omega
  simp only [h1, h2, if_false, Finset.prod_const_one, mul_one]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [if_pos (by simp), generators_monomialIndex]

theorem radical_singleton_eq_of_mem_span (R : Subalgebra k L) {x y : L} (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn R {y}) (M : ℕ) (hy : y ^ M ∈ _root_.Desingularization.LogRegularModels.spanIn R {x}) :
    _root_.Desingularization.LogRegularModels.radical R {x} = _root_.Desingularization.LogRegularModels.radical R {y} := by
  simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe, Submodule.mem_span_singleton] at hx hy
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, hb⟩ := hy
  ext f
  simp only [_root_.Desingularization.LogRegularModels.radical, _root_.Desingularization.LogRegularModels.spanIn, Set.mem_ofPred_eq, SetLike.mem_coe,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨hf, n, c, hc⟩
    exact ⟨hf, n, c * a, by rw [mul_smul, hc]⟩
  · rintro ⟨hf, n, c, hc⟩
    exact ⟨hf, n * M, c ^ M * b, by rw [pow_mul, ← hc, smul_pow, ← hb, mul_smul]⟩

include hν in
theorem radical_divisor_eq_prod_generators : _root_.Desingularization.LogRegularModels.radical o.localAlgebra (Wd.boundary o.localAlgebra) = _root_.Desingularization.LogRegularModels.radical o.localAlgebra {∏ j ∈ Finset.univ.filter (fun j : Fin (generatorCount o lam wy) => (j : ℕ) < o.logCoords.r),
    (generators o lam ν we wy hy0 j : L)} := by
  rw [prod_generators_monomialIndices o lam ν we wy hy0, ← Units.coe_prod]
  obtain ⟨a₀, ha₀, hsat, hrad⟩ := o.logCoords.15
  rw [hrad]
  have hnn := o.mem_exponentCone_iff_nonneg
  obtain ⟨n, hn⟩ := hsat (fun _ => (1 : ℤ)) ((hnn _).2 fun _ => zero_le_one)
  have hpos : ∀ i, 1 ≤ a₀ i := by
    intro i
    have h1 : 0 ≤ n • a₀ i - 1 := (hnn _).1 hn i
    have h2 := (hnn _).1 ha₀ i
    by_contra hlt
    have h0 : a₀ i = 0 := by omega
    rw [h0, smul_zero] at h1
    norm_num at h1
  set M : ℕ := ∑ j, (a₀ j).toNat with hM
  have hle : ∀ i, a₀ i ≤ (M : ℤ) := by
    intro i
    have h1 : (a₀ i).toNat ≤ M :=
      Finset.single_le_sum (f := fun j => (a₀ j).toNat) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 := Int.self_le_toNat (a₀ i)
    omega
  have hmono : ∀ b ∈ o.logCoords.Q, ((∏ i, o.logCoords.e i ^ b i : Lˣ) : L) ∈ o.localAlgebra :=
    fun b hb => laurentMonomial_mem o b hb
  have hνz : ∀ z : ℤ, ((ν ^ z : Lˣ) : L) ∈ o.localAlgebra := by
    obtain ⟨hν1, -, hν2⟩ := hν
    intro z
    rw [Units.val_zpow_eq_zpow_val]
    rcases z with m | m
    · rw [Int.ofNat_eq_natCast, zpow_natCast]; exact pow_mem hν1 m
    · rw [zpow_negSucc, ← inv_pow]; exact pow_mem hν2 _
  have hV : ((∏ i, ν ^ (-(we i / lam)) : Lˣ) : L) ∈ o.localAlgebra := by
    rw [Units.coe_prod]; exact Subalgebra.prod_mem _ fun i _ => hνz _
  have hVinv : (((∏ i, ν ^ (-(we i / lam)))⁻¹ : Lˣ) : L) ∈ o.localAlgebra := by
    rw [← Finset.prod_inv_distrib, Units.coe_prod]
    exact Subalgebra.prod_mem _ fun i _ => by rw [← zpow_neg]; exact hνz _
  have hspan : ∀ {x y : L} (c : L), c ∈ o.localAlgebra → x = c * y →
      x ∈ _root_.Desingularization.LogRegularModels.spanIn o.localAlgebra {y} := by
    intro x y c hc h
    show x ∈ (Submodule.span o.localAlgebra {y} : Set L)
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨⟨c, hc⟩, by rw [h, Subalgebra.smul_def, smul_eq_mul]⟩
  apply radical_singleton_eq_of_mem_span o.localAlgebra (M := M)
  · refine hspan (((∏ i, o.logCoords.e i ^ (a₀ i - 1)) * (∏ i, ν ^ (-(we i / lam)))⁻¹ : Lˣ) : L)
      ?_ ?_
    · rw [Units.val_mul]
      exact mul_mem (hmono (fun i => a₀ i - 1) ((hnn _).2 fun i => by have := hpos i; show 0 ≤ a₀ i - 1; omega))
        hVinv
    · rw [← Units.val_mul]
      congr 1
      simp only [reducedMonomialCoord, Finset.prod_mul_distrib]
      have hsplit : ∏ i, o.logCoords.e i ^ a₀ i =
          (∏ i, o.logCoords.e i ^ (a₀ i - 1)) * ∏ i, o.logCoords.e i := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← zpow_add_one, sub_add_cancel]
      rw [hsplit, mul_mul_mul_comm, inv_mul_cancel, mul_one]
  · refine hspan (((∏ i, o.logCoords.e i ^ ((M : ℤ) - a₀ i)) * (∏ i, ν ^ (-(we i / lam))) ^ M : Lˣ) : L)
      ?_ ?_
    · rw [Units.val_mul, Units.val_pow_eq_pow_val]
      exact mul_mem (hmono (fun i => (M : ℤ) - a₀ i) ((hnn _).2 fun i => by have := hle i; show 0 ≤ (M : ℤ) - a₀ i; omega))
        (pow_mem hV M)
    · rw [← Units.val_pow_eq_pow_val, ← Units.val_mul]
      congr 1
      simp only [reducedMonomialCoord, Finset.prod_mul_distrib, mul_pow]
      have hsplit : (∏ i, o.logCoords.e i) ^ M =
          (∏ i, o.logCoords.e i ^ ((M : ℤ) - a₀ i)) * ∏ i, o.logCoords.e i ^ a₀ i := by
        rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← zpow_natCast, ← zpow_add, sub_add_cancel]
      rw [hsplit, mul_right_comm]

end Desingularization.WeakFactorization.WallCharts.OrbitCoordinates

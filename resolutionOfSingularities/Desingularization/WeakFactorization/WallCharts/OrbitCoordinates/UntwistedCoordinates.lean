import Desingularization.WeakFactorization.WallCharts.OrbitCoordinates.GeneratorWeights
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
variable (hb : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hν : _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra (ν : L)) (hy0 : ∀ j, o.logCoords.y j ≠ 0)
  (hνw : Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement lam (ν : L)) (hwy : ∀ j, Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement (wy j) (o.logCoords.y j))

noncomputable def untwistedCoord (j : Fin (untwistedCount o lam wy)) : L :=
  o.logCoords.y (untwistedIndexEquiv o lam wy j).1 * ((ν ^ (-(wy (untwistedIndexEquiv o lam wy j).1 / lam)) : Lˣ) : L)

include hνw hwy in
theorem hasWeight_zero_untwistedCoord (j : Fin (untwistedCount o lam wy)) : Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement 0 (untwistedCoord o lam ν wy j) := by
  have hmod : wy (untwistedIndexEquiv o lam wy j).1 % lam = 0 := (untwistedIndexEquiv o lam wy j).2
  unfold untwistedCoord
  by_cases hl : lam = 0
  · subst hl
    have h0 : wy (untwistedIndexEquiv o 0 wy j).1 = 0 := by simpa using hmod
    simpa [h0] using hwy (untwistedIndexEquiv o 0 wy j).1
  · have hμ : F.gradingElement ≠ 0 := by
      intro hμ0
      obtain ⟨g, hg⟩ := hνw
      apply ν.ne_zero
      rw [hg, hμ0, zero_zpow _ hl, mul_zero]
    have h3 := hasMuWeight_mul (hμ := hμ) (hx := hwy (untwistedIndexEquiv o lam wy j).1)
      (hy := hasMuWeight_zpow (hμ := hμ) (hx := hνw) (n := -(wy (untwistedIndexEquiv o lam wy j).1 / lam)))
    rw [add_neg_ediv_mul_eq_emod, hmod] at h3
    rwa [Units.val_zpow_eq_zpow_val]

noncomputable def untwistedBaseCoord (j : Fin (untwistedCount o lam wy)) : K := Classical.choose (hasWeight_zero_untwistedCoord o lam ν wy hνw hwy j)

theorem embedding_untwistedBaseCoord (j : Fin (untwistedCount o lam wy)) : F.embedding (untwistedBaseCoord o lam ν wy hνw hwy j) = untwistedCoord o lam ν wy j := by
  have h := Classical.choose_spec (hasWeight_zero_untwistedCoord o lam ν wy hνw hwy j)
  unfold untwistedBaseCoord
  generalize Classical.choose (hasWeight_zero_untwistedCoord o lam ν wy hνw hwy j) = g at h ⊢
  rw [zpow_zero, mul_one] at h
  exact h.symm

private theorem mem_of_mem_nonUnits_aux {R : Subalgebra k L} {x : L} (hx : x ∈ _root_.Desingularization.LogRegularModels.nonUnits R) : x ∈ R := by
  simp only [_root_.Desingularization.LogRegularModels.nonUnits, Set.mem_ofPred_eq] at hx
  exact hx.1

private theorem mul_unit_mem_nonUnits_aux {R : Subalgebra k L} {x u : L} (hx : x ∈ _root_.Desingularization.LogRegularModels.nonUnits R)
    (hu : u ∈ R) (hu' : u⁻¹ ∈ R) (hu0 : u ≠ 0) : x * u ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
  simp only [_root_.Desingularization.LogRegularModels.nonUnits, _root_.Desingularization.LogRegularModels.IsUnitIn, Set.mem_ofPred_eq] at hx ⊢
  refine ⟨mul_mem hx.1 hu, fun ⟨_, hne, hinv⟩ => hx.2 ⟨hx.1, left_ne_zero_of_mul hne, ?_⟩⟩
  have hxinv : x⁻¹ = (x * u)⁻¹ * u := by rw [mul_inv, mul_assoc, inv_mul_cancel₀ hu0, mul_one]
  rw [hxinv]
  exact mul_mem hinv hu

include hν in
private theorem mul_zpow_mem_nonUnits_aux {x : L} (hx : x ∈ _root_.Desingularization.LogRegularModels.nonUnits o.localAlgebra) (z : ℤ) :
    x * ((ν ^ z : Lˣ) : L) ∈ _root_.Desingularization.LogRegularModels.nonUnits o.localAlgebra :=
  mul_unit_mem_nonUnits_aux hx (parameter_zpow_mem o ν hν z)
    (by rw [← Units.val_inv_eq_inv_val, ← zpow_neg]; exact parameter_zpow_mem o ν hν (-z)) (Units.ne_zero _)

include hν in
private theorem untwistedCoord_mem_nonUnits_aux (j : Fin (untwistedCount o lam wy)) :
    untwistedCoord o lam ν wy j ∈ _root_.Desingularization.LogRegularModels.nonUnits o.localAlgebra := by
  unfold untwistedCoord
  exact mul_zpow_mem_nonUnits_aux o ν hν (freeCoord_mem_nonunits o _) _

include hb hν in
theorem untwistedCoord_mem_nonunits (j : Fin (untwistedCount o lam wy)) : untwistedCoord o lam ν wy j ∈ _root_.Desingularization.LogRegularModels.nonUnits o.localAlgebra := by
  exact untwistedCoord_mem_nonUnits_aux o lam ν wy hν j

include hb hν in
theorem untwistedBaseCoord_mem_nonunits (j : Fin (untwistedCount o lam wy)) : untwistedBaseCoord o lam ν wy hνw hwy j ∈ _root_.Desingularization.LogRegularModels.nonUnits R0 := by
  have h := untwistedCoord_mem_nonUnits_aux o lam ν wy hν j
  rw [← embedding_untwistedBaseCoord o lam ν wy hνw hwy j] at h
  generalize untwistedBaseCoord o lam ν wy hνw hwy j = g at h ⊢
  rw [← o.comap_localAlgebra]
  simp only [_root_.Desingularization.LogRegularModels.nonUnits, _root_.Desingularization.LogRegularModels.IsUnitIn, Set.mem_ofPred_eq, Subalgebra.mem_comap] at h ⊢
  refine ⟨h.1, fun ⟨_, hg0, hginv⟩ => h.2 ⟨h.1, (map_ne_zero F.embedding).mpr hg0, ?_⟩⟩
  rw [← map_inv₀]
  exact hginv

private theorem monomialCoord_zpow_mem (i : Fin o.logCoords.r) {n : ℤ} (hn : 0 ≤ n) :
    (o.logCoords.e i : L) ^ n ∈ o.localAlgebra := by
  rw [← Int.toNat_of_nonneg hn, zpow_natCast]
  exact pow_mem (mem_of_mem_nonUnits_aux (monomialCoord_mem_nonunits o i)) _

theorem laurentMonomial_mem (b : Fin o.logCoords.r → ℤ) (hbQ : b ∈ o.logCoords.Q) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial o.logCoords.e b ∈ o.localAlgebra := by
  have hnn := (o.mem_exponentCone_iff_nonneg b).1 hbQ
  unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial
  rw [Units.coe_prod]
  simp only [Units.val_zpow_eq_zpow_val]
  exact prod_mem (fun i _ => monomialCoord_zpow_mem o i (hnn i))

theorem single_mem_exponentCone (i : Fin o.logCoords.r) : (Pi.single i 1 : Fin o.logCoords.r → ℤ) ∈ o.logCoords.Q := by
  rw [o.mem_exponentCone_iff_nonneg]
  intro j
  rw [Pi.single_apply]
  split_ifs <;> norm_num

theorem monomialCoord_eq (i : Fin o.logCoords.r) : (o.logCoords.e i : L) = (reducedMonomialCoord o lam ν we i : L) * ((ν ^ (we i / lam) : Lˣ) : L) := by
  rw [← Units.val_mul, reducedMonomialCoord, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]

theorem freeCoord_eq_twisted (j : Fin (twistedCount o lam wy)) : o.logCoords.y (twistedIndexEquiv o lam wy j).1 =
    (reducedFreeCoord o lam ν wy hy0 j : L) * ((ν ^ (wy (twistedIndexEquiv o lam wy j).1 / lam) : Lˣ) : L) := by
  rw [← Units.val_mul, reducedFreeCoord, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one, Units.val_mk0]

theorem freeCoord_eq_untwisted (j : Fin (untwistedCount o lam wy)) : o.logCoords.y (untwistedIndexEquiv o lam wy j).1 =
    F.embedding (untwistedBaseCoord o lam ν wy hνw hwy j) * ((ν ^ (wy (untwistedIndexEquiv o lam wy j).1 / lam) : Lˣ) : L) := by
  rw [embedding_untwistedBaseCoord, untwistedCoord, mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel,
    zpow_zero, Units.val_one, mul_one]

theorem generators_monomialIndex (i : Fin o.logCoords.r) : generators o lam ν we wy hy0 (Fin.castAdd (parameterCount lam) (Fin.castAdd (twistedCount o lam wy) i)) = reducedMonomialCoord o lam ν we i := by
  rw [generators, Fin.append_left, Fin.append_left]

theorem generators_twistedIndex (j : Fin (twistedCount o lam wy)) : generators o lam ν we wy hy0 (Fin.castAdd (parameterCount lam) (Fin.natAdd o.logCoords.r j)) = reducedFreeCoord o lam ν wy hy0 j := by
  rw [generators, Fin.append_left, Fin.append_right]

private theorem mul_mem_span_of_mem_aux {R : Subalgebra k L} {S : Set L} {a x : L} (ha : a ∈ R) (hx : x ∈ S) :
    a * x ∈ Submodule.span R S := by
  have h := Submodule.smul_mem (Submodule.span R S) (⟨a, ha⟩ : R) (Submodule.subset_span hx)
  rwa [Subalgebra.smul_def, smul_eq_mul] at h

include hν in
theorem nonunits_eq_span_generators : _root_.Desingularization.LogRegularModels.nonUnits o.localAlgebra = _root_.Desingularization.LogRegularModels.spanIn o.localAlgebra ({f | ∃ j : Fin (generatorCount o lam wy), (j : ℕ) < o.logCoords.r + twistedCount o lam wy ∧
    f = (generators o lam ν we wy hy0 j : L)} ∪ Set.range (fun j => F.embedding (untwistedBaseCoord o lam ν wy hνw hwy j))) := by
  rw [o.logCoords.maxl]
  unfold _root_.Desingularization.LogRegularModels.spanIn
  refine congrArg SetLike.coe (le_antisymm ?_ ?_)
  · rw [Submodule.span_le]
    rintro f (⟨a, haQ, ha0, rfl⟩ | ⟨j, rfl⟩)
    · obtain ⟨i0, hi0⟩ := Function.ne_iff.mp ha0
      have hnn := (o.mem_exponentCone_iff_nonneg a).1 haQ
      have hpos : 0 ≤ a i0 - 1 := by
        have := hnn i0
        simp only [Pi.zero_apply] at hi0
        omega
      have hpow : (o.logCoords.e i0 : L) ^ a i0 = (o.logCoords.e i0 : L) ^ (a i0 - 1) * (o.logCoords.e i0 : L) := by
        rw [← zpow_add_one₀ (Units.ne_zero _), sub_add_cancel]
      have he := monomialCoord_eq o lam ν we i0
      have hf : ((∏ i, o.logCoords.e i ^ a i : Lˣ) : L) =
          ((o.logCoords.e i0 : L) ^ (a i0 - 1) * (∏ i ∈ Finset.univ.erase i0, (o.logCoords.e i : L) ^ a i) *
            ((ν ^ (we i0 / lam) : Lˣ) : L)) * (reducedMonomialCoord o lam ν we i0 : L) := by
        rw [Units.coe_prod]
        simp only [Units.val_zpow_eq_zpow_val] at he ⊢
        rw [← Finset.mul_prod_erase Finset.univ (fun i => (o.logCoords.e i : L) ^ a i) (Finset.mem_univ i0)]
        linear_combination (∏ i ∈ Finset.univ.erase i0, (o.logCoords.e i : L) ^ a i) * hpow +
          ((o.logCoords.e i0 : L) ^ (a i0 - 1) * ∏ i ∈ Finset.univ.erase i0, (o.logCoords.e i : L) ^ a i) * he
      rw [hf]
      refine mul_mem_span_of_mem_aux (mul_mem (mul_mem (monomialCoord_zpow_mem o i0 hpos)
        (prod_mem fun i _ => monomialCoord_zpow_mem o i (hnn i))) (parameter_zpow_mem o ν hν _)) (Or.inl ⟨Fin.castAdd _ (Fin.castAdd _ i0), ?_, ?_⟩)
      · have := i0.isLt
        simp only [Fin.val_castAdd]
        omega
      · rw [generators_monomialIndex]
    · by_cases h : wy j % lam = 0
      · set j' := (untwistedIndexEquiv o lam wy).symm ⟨j, h⟩ with hj'
        have e : untwistedIndexEquiv o lam wy j' = ⟨j, h⟩ := Equiv.apply_symm_apply _ _
        have hy := freeCoord_eq_untwisted o lam ν wy hνw hwy j'
        rw [e] at hy
        change o.logCoords.y j = _ at hy
        rw [hy, mul_comm]
        exact mul_mem_span_of_mem_aux (parameter_zpow_mem o ν hν _) (Or.inr ⟨j', rfl⟩)
      · set j' := (twistedIndexEquiv o lam wy).symm ⟨j, h⟩ with hj'
        have e : twistedIndexEquiv o lam wy j' = ⟨j, h⟩ := Equiv.apply_symm_apply _ _
        have hy := freeCoord_eq_twisted o lam ν wy hy0 j'
        rw [e] at hy
        change o.logCoords.y j = _ at hy
        rw [hy, mul_comm]
        refine mul_mem_span_of_mem_aux (parameter_zpow_mem o ν hν _) (Or.inl ⟨Fin.castAdd _ (Fin.natAdd _ j'), ?_, ?_⟩)
        · have := j'.isLt
          simp only [Fin.val_castAdd, Fin.val_natAdd]
          omega
        · rw [generators_twistedIndex]
  · rw [Submodule.span_le]
    intro f hf
    have hmem : f ∈ _root_.Desingularization.LogRegularModels.nonUnits o.localAlgebra := by
      rcases hf with ⟨j, hj, rfl⟩ | ⟨j, rfl⟩
      · obtain ⟨j1, rfl⟩ : ∃ j1 : Fin (o.logCoords.r + twistedCount o lam wy), Fin.castAdd (parameterCount lam) j1 = j :=
          ⟨⟨j, hj⟩, Fin.ext rfl⟩
        induction j1 using Fin.addCases with
        | left i =>
          rw [generators_monomialIndex, reducedMonomialCoord, Units.val_mul]
          exact mul_zpow_mem_nonUnits_aux o ν hν (monomialCoord_mem_nonunits o i) _
        | right t =>
          rw [generators_twistedIndex, reducedFreeCoord, Units.val_mul, Units.val_mk0]
          exact mul_zpow_mem_nonUnits_aux o ν hν (freeCoord_mem_nonunits o _) _
      · show F.embedding (untwistedBaseCoord o lam ν wy hνw hwy j) ∈ _
        rw [embedding_untwistedBaseCoord]
        exact untwistedCoord_mem_nonUnits_aux o lam ν wy hν j
    rw [o.logCoords.maxl] at hmem
    exact hmem

end Desingularization.WeakFactorization.WallCharts.OrbitCoordinates

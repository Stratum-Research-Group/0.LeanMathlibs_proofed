import Desingularization.SemistableReduction.StableCharts.ThetaPushNearShiftedPoint
import Desingularization.SemistableReduction.StableCharts.NormPreservingGaussPoint
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.UniformNearness
open Desingularization.SemistableReduction.LocalMonomialization

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem isGaussTuple_parameter_pushVariables_add [CompleteSpace Ω] (Y : PushedEmbedding X) {d : Fin X.e → Ω}
    (hd : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange).val d 1) :
    IsGaussTuple (normValuation Ω) K.val (Fin.append ![Y.u] (Y.s' + (Y.c + d))) (Fin.append ![Y.ru] 1) := by
  set Z : Fin (1 + (X.e + X.e)) → Ω := Fin.append ![Y.u] (Fin.append Y.s' Y.c) with hZ
  set x₁ : Fin (1 + X.e) → Ω := Fin.append ![Y.u] (Y.s' + Y.c) with hx₁
  have hZm : ∀ i, Z i ∈ adjoinTuple (adjoinTuple K a) Z := fun i => Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend.mem_sup_adjoin_range_self _ Z i
  have hu0 : Y.u = Z (Fin.castAdd (X.e + X.e) 0) := by simp [hZ]
  have hs0 : ∀ j, Y.s' j = Z (Fin.natAdd 1 (Fin.castAdd X.e j)) := fun j => by simp [hZ]
  have hc0 : ∀ j, Y.c j = Z (Fin.natAdd 1 (Fin.natAdd X.e j)) := fun j => by
    rw [hZ, Fin.append_right, Fin.append_right]
  have hx₁m : ∀ i, x₁ i ∈ adjoinTuple (adjoinTuple K a) Z := fun i => by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have : x₁ (Fin.castAdd X.e j) = Y.u := by
        simp only [hx₁, Fin.append_left]
        have : j = 0 := Subsingleton.elim _ _
        subst this; rfl
      rw [this, hu0]; exact hZm _
    · have : x₁ (Fin.natAdd 1 j) = Y.s' j + Y.c j := by simp [hx₁]
      rw [this, hs0, hc0]; exact add_mem (hZm _) (hZm _)
  have hL₁ : adjoinTuple K a ⊔ adjoin k (range x₁) ≤ adjoinTuple (adjoinTuple K a) Z := by
    refine sup_le le_sup_left ?_
    rw [adjoin_le_iff]; rintro _ ⟨i, rfl⟩; exact hx₁m i
  have hdL : IsGaussTuple (normValuation Ω) (adjoinTuple K a ⊔ adjoin k (range x₁)).val d 1 :=
    Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend.isGaussTuple_of_le (hL₁.trans le_sup_left) hd
  have hmem : ∀ j, Y.s' j + Y.c j ∈ adjoinTuple K a ⊔ adjoin k (range x₁) := fun j => by
    have := Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend.mem_sup_adjoin_range_self (adjoinTuple K a) x₁ (Fin.natAdd 1 j)
    simpa [hx₁] using this
  have hsc : ∀ j, ‖Y.s' j + Y.c j‖ ≤ 1 := fun j =>
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_pushVariables Y j).le (ThetaPushExtension.norm_extraVariables Y j).le)
  have h1 := ThetaPushExtension.isGaussTuple_add_of_norm_le hdL (fun j => ⟨Y.s' j + Y.c j, hmem j⟩) (fun j => by
    simpa using hsc j)
  have hU : adjoinTuple K a ⊔ adjoin k (range ![Y.u]) ≤ adjoinTuple K a ⊔ adjoin k (range x₁) := by
    refine sup_le le_sup_left ?_
    rw [adjoin_le_iff]; rintro _ ⟨i, rfl⟩
    have : (![Y.u] : Fin 1 → Ω) i = x₁ (Fin.castAdd X.e 0) := by
      have : i = 0 := Subsingleton.elim _ _
      subst this; simp [hx₁]
    rw [this]; exact Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend.mem_sup_adjoin_range_self _ x₁ _
  have hu : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val ![Y.u] ![Y.ru] := by
    have := Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend.isGaussTuple_comp_injective Y.gauss (Fin.castAdd_injective 1 (X.e + X.e))
    convert this using 1 <;> funext i <;> simp [Fin.append_left]
  have h2 := isGaussTuple_append hu (Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend.isGaussTuple_of_le hU h1)
  have h3 := Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend.isGaussTuple_of_le (le_sup_left : K ≤ adjoinTuple K a) h2
  convert h3 using 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp
  · simp only [Fin.append_right, Pi.add_apply]; ring

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.UniformNearness

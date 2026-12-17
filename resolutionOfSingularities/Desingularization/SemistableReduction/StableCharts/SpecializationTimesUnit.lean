import Desingularization.SemistableReduction.StableCharts.ProductChartLocalHenselization
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace RationalRankCharts
namespace ProductChartMemLocalHenselization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem le_adjoinTuple_parameter_gaussVariables (Z : LaterGaussExtension Y) : K ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := fun _ hz =>
  (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) ((le_sup_left : K ≤ adjoinTuple K ![Y.u]) hz)

theorem variables_mem_adjoinTuple (Z : LaterGaussExtension Y) (l : Fin (Z.m + 1)) : parameterAndGaussVariables Z l ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := by
  refine Fin.cases ?_ (fun j => ?_) l
  · exact (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b)
      ((le_sup_right : IntermediateField.adjoin k _ ≤ adjoinTuple K ![Y.u])
        (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩))
  · exact (le_sup_right : IntermediateField.adjoin k _ ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b)
      (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩)

def varElem (Z : LaterGaussExtension Y) (l : Fin (Z.m + 1)) : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨parameterAndGaussVariables Z l, variables_mem_adjoinTuple Z l⟩

theorem extendedEmbedding_varElem (Z : LaterGaussExtension Y) (l : Fin (Z.m + 1)) : Z.Qb (varElem Z l) = parameterAndGaussVariables Z l := by
  refine Fin.cases ?_ (fun j => ?_) l
  · have hu : Y.u ∈ adjoinTuple K ![Y.u] :=
      (le_sup_right : IntermediateField.adjoin k _ ≤ adjoinTuple K ![Y.u])
        (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩)
    rw [Z.Qb_Q ⟨Y.u, hu⟩ (varElem Z 0) rfl, Y.Q_u _ rfl]
    rfl
  · exact Z.Qb_b j (varElem Z j.succ) rfl

theorem isMonomial_extendedEmbedding_varElem (Z : LaterGaussExtension Y) (l : Fin (Z.m + 1)) : Z.R₁.IsMonomial (Z.Qb (varElem Z l)) := by
  rw [extendedEmbedding_varElem]
  refine Fin.cases ?_ (fun j => ?_) l
  · exact Z.mono.1
  · exact Z.mono.2 j

theorem isMultipleOfFullMonomial_mem_localRing {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L) {ψ : Ω} (h : C.IsMultipleOfFullMonomial ψ) :
    ψ ∈ C.R := by
  have hne : ∏ i, C.x i ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i _ => C.valIndep.1 i)
  have e : ψ = (ψ / ∏ i, C.x i) * ∏ i, C.x i := (div_mul_cancel₀ ψ hne).symm
  rw [e]
  exact mul_mem h (prod_mem fun i _ => (C.x_mem i).1)

theorem isMonomial_monomialCoordinates {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L) (j : Fin C.r) :
    C.IsMonomial (C.x j) := by
  classical
  refine ⟨1, one_mem _, map_one _, Pi.single j 1, ?_⟩
  rw [one_mul, Finset.prod_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zpow_zero])
    (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, zpow_one]

theorem norm_lt_one_of_normValuation_lt_one {x : Ω} (h : normValuation Ω x < 1) : ‖x‖ < 1 := by
  rw [normValuation_apply] at h
  exact_mod_cast h

def IsSpecializationTimesUnit {Z : LaterGaussExtension Y} (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (S : Subalgebra k Ω)
    (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) : Prop :=
  ∃ W, W ∈ S ∧ ‖W‖ = 1 ∧ (f : Ω) = ϑ f * W

section
variable {Z : LaterGaussExtension Y} (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (S : Subalgebra k Ω)

theorem IsSpecializationTimesUnit.mul {f g : adjoinTuple (adjoinTuple K ![Y.u]) Z.b} (hf : IsSpecializationTimesUnit ϑ S f) (hg : IsSpecializationTimesUnit ϑ S g) :
    IsSpecializationTimesUnit ϑ S (f * g) := by
  obtain ⟨W, hW, h1, e⟩ := hf
  obtain ⟨W', hW', h1', e'⟩ := hg
  refine ⟨W * W', mul_mem hW hW', by rw [norm_mul, h1, h1', one_mul], ?_⟩
  show (f : Ω) * g = _
  rw [e, e', map_mul]
  ring

theorem IsSpecializationTimesUnit.zpow (hinv : ∀ f ∈ S, ‖f‖ = 1 → f⁻¹ ∈ S) {f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b}
    (hf : IsSpecializationTimesUnit ϑ S f) (n : ℤ) : IsSpecializationTimesUnit ϑ S (f ^ n) := by
  obtain ⟨W, hW, h1, e⟩ := hf
  have hWn : W ^ n ∈ S := by
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · rw [zpow_natCast]
      exact pow_mem hW m
    · rw [zpow_neg, zpow_natCast, ← inv_pow]
      exact pow_mem (hinv W hW h1) m
  refine ⟨W ^ n, hWn, by rw [norm_zpow, h1, one_zpow], ?_⟩
  have hc : ((f ^ n : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) : Ω) = (f : Ω) ^ n :=
    map_zpow₀ (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val f n
  rw [hc, e, map_zpow₀, mul_zpow]

theorem IsSpecializationTimesUnit.prod {ι : Type*} (s : Finset ι) (f : ι → adjoinTuple (adjoinTuple K ![Y.u]) Z.b)
    (h : ∀ i ∈ s, IsSpecializationTimesUnit ϑ S (f i)) : IsSpecializationTimesUnit ϑ S (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, norm_one, by simp⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact IsSpecializationTimesUnit.mul ϑ S (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end

end ProductChartMemLocalHenselization
end RationalRankCharts
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows

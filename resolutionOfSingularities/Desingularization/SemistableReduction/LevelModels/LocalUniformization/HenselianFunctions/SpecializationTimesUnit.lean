import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LocalHenselizationOfProductChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushedChart
namespace MemHenselizationPushedChart
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem le_adjoinParams (Z : LaterGaussExtension Y) : K ≤ adjoinParams (adjoinParams K ![Y.u]) Z.b := fun _ hz =>
  (le_sup_left : adjoinParams K ![Y.u] ≤ adjoinParams (adjoinParams K ![Y.u]) Z.b) ((le_sup_left : K ≤ adjoinParams K ![Y.u]) hz)

theorem variables_mem_adjoinParams (Z : LaterGaussExtension Y) (l : Fin (Z.m + 1)) : allVars Z l ∈ adjoinParams (adjoinParams K ![Y.u]) Z.b := by
  refine Fin.cases ?_ (fun j => ?_) l
  · exact (le_sup_left : adjoinParams K ![Y.u] ≤ adjoinParams (adjoinParams K ![Y.u]) Z.b)
      ((le_sup_right : IntermediateField.adjoin k _ ≤ adjoinParams K ![Y.u])
        (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩))
  · exact (le_sup_right : IntermediateField.adjoin k _ ≤ adjoinParams (adjoinParams K ![Y.u]) Z.b)
      (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩)

def varInAdjoin (Z : LaterGaussExtension Y) (l : Fin (Z.m + 1)) : adjoinParams (adjoinParams K ![Y.u]) Z.b := ⟨allVars Z l, variables_mem_adjoinParams Z l⟩

theorem extensionEmbedding_varInAdjoin (Z : LaterGaussExtension Y) (l : Fin (Z.m + 1)) : Z.Qb (varInAdjoin Z l) = allVars Z l := by
  refine Fin.cases ?_ (fun j => ?_) l
  · have hu : Y.u ∈ adjoinParams K ![Y.u] :=
      (le_sup_right : IntermediateField.adjoin k _ ≤ adjoinParams K ![Y.u])
        (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩)
    rw [Z.Qb_Q ⟨Y.u, hu⟩ (varInAdjoin Z 0) rfl, Y.Q_u _ rfl]; rfl
  · exact Z.Qb_b j (varInAdjoin Z j.succ) rfl

theorem isMonomial_extensionEmbedding_varInAdjoin (Z : LaterGaussExtension Y) (l : Fin (Z.m + 1)) : Z.R₁.IsMonomial (Z.Qb (varInAdjoin Z l)) := by
  rw [extensionEmbedding_varInAdjoin]
  refine Fin.cases ?_ (fun j => ?_) l
  · exact Z.mono.1
  · exact Z.mono.2 j

theorem isGroundMaximalIdealMultiple_mem_ring {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {ψ : Ω} (h : C.IsGroundMaximalIdealMultiple ψ) :
    ψ ∈ C.R := by
  obtain ⟨ϖ, h1, g, hg, rfl⟩ := h
  exact mul_mem (ValuationLeOneSubalgebra.algebraMap_mem_of_valuation_le_one C.R h1.le) hg

theorem isMonomial_boundaryCoord {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) (j : Fin C.r) :
    C.IsMonomial (C.x j) := by
  classical
  refine ⟨1, one_ne_zero, 1, one_mem _, map_one _, Pi.single j 1, ?_⟩
  rw [map_one, one_mul, one_mul,
    Finset.prod_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zpow_zero])
      (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same, zpow_one]

theorem norm_lt_one_of_normValuation_lt_one {x : Ω} (h : normValuation Ω x < 1) : ‖x‖ < 1 := by rw [normValuation_apply] at h; exact_mod_cast h

def IsSpecializationTimesUnit {Z : LaterGaussExtension Y} (ϑ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω)
    (f : adjoinParams (adjoinParams K ![Y.u]) Z.b) : Prop :=
  ∃ W, W ∈ S ∧ ‖W‖ = 1 ∧ (f : Ω) = ϑ f * W

section
variable {Z : LaterGaussExtension Y} (ϑ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω)

theorem IsSpecializationTimesUnit.algebraMap (γ : k) : IsSpecializationTimesUnit ϑ S (Algebra.algebraMap k (adjoinParams (adjoinParams K ![Y.u]) Z.b) γ) :=
  ⟨1, one_mem _, norm_one, by rw [AlgHom.commutes, mul_one]; rfl⟩

theorem IsSpecializationTimesUnit.mul {f g : adjoinParams (adjoinParams K ![Y.u]) Z.b} (hf : IsSpecializationTimesUnit ϑ S f) (hg : IsSpecializationTimesUnit ϑ S g) :
    IsSpecializationTimesUnit ϑ S (f * g) := by
  obtain ⟨W, hW, h1, e⟩ := hf
  obtain ⟨W', hW', h1', e'⟩ := hg
  refine ⟨W * W', mul_mem hW hW', by rw [norm_mul, h1, h1', one_mul], ?_⟩
  show (f : Ω) * g = _
  rw [e, e', map_mul]; ring

theorem IsSpecializationTimesUnit.zpow (hinv : ∀ f ∈ S, ‖f‖ = 1 → f⁻¹ ∈ S) {f : adjoinParams (adjoinParams K ![Y.u]) Z.b}
    (hf : IsSpecializationTimesUnit ϑ S f) (n : ℤ) : IsSpecializationTimesUnit ϑ S (f ^ n) := by
  obtain ⟨W, hW, h1, e⟩ := hf
  have hWn : W ^ n ∈ S := by
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · rw [zpow_natCast]; exact pow_mem hW m
    · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact pow_mem (hinv W hW h1) m
  refine ⟨W ^ n, hWn, by rw [norm_zpow, h1, one_zpow], ?_⟩
  have hc : ((f ^ n : adjoinParams (adjoinParams K ![Y.u]) Z.b) : Ω) = (f : Ω) ^ n :=
    map_zpow₀ (adjoinParams (adjoinParams K ![Y.u]) Z.b).val f n
  rw [hc, e, map_zpow₀, mul_zpow]

theorem IsSpecializationTimesUnit.prod {ι : Type*} (s : Finset ι) (f : ι → adjoinParams (adjoinParams K ![Y.u]) Z.b)
    (h : ∀ i ∈ s, IsSpecializationTimesUnit ϑ S (f i)) : IsSpecializationTimesUnit ϑ S (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, norm_one, by simp⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact IsSpecializationTimesUnit.mul ϑ S (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end

end MemHenselizationPushedChart
end PushedChart
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

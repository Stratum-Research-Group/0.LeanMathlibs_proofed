import Desingularization.WeakFactorization.ToricTowers.WallSideData
import Desingularization.WeakFactorization.WallCharts.CharacterAlgebras.GradedPieces
import Desingularization.WeakFactorization.WallCharts.CharacterAlgebras.AlgebraicityOfUnramified
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.WallCharts.CharacterAlgebras
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.SemistableReduction.BallFamilies

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem zero_mem_zero_exponents (X : ToricChart k K) : (0 : Fin X.dim → ℤ) ∈ X.zeroWeightCone :=
  ⟨fun j _ => le_refl _, by show X.weightHom 0 = 0; exact map_zero _⟩

theorem add_mem_zero_exponents (X : ToricChart k K) {a b : Fin X.dim → ℤ} (ha : a ∈ X.zeroWeightCone) (hb : b ∈ X.zeroWeightCone) : a + b ∈ X.zeroWeightCone := by
  refine ⟨fun j hj => ?_, ?_⟩
  · have h1 := ha.1 j hj
    have h2 := hb.1 j hj
    simp only [Pi.add_apply]
    omega
  · have h1 : X.weightHom a = 0 := ha.2
    have h2 : X.weightHom b = 0 := hb.2
    show X.weightHom (a + b) = 0
    rw [map_add, h1, h2, add_zero]

theorem sum_mem_zero_exponents (X : ToricChart k K) {ι : Type} (s : Finset ι) (f : ι → Fin X.dim → ℤ) (hf : ∀ i ∈ s, f i ∈ X.zeroWeightCone) :
    ∑ i ∈ s, f i ∈ X.zeroWeightCone := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_zero_exponents X
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_mem_zero_exponents X (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem mem_closure_of_weight_zero (X : ToricChart k K)
    (h : ∀ j0 : Fin X.dim, (j0 : ℕ) < X.numPolynomialCoords → (∀ p ∈ X.zeroWeightCone, p j0 = 0) → ∀ m, X.weight m = 0 → m j0 = 0)
    (m : Fin X.dim → ℤ) (hm : X.weight m = 0) : m ∈ AddSubgroup.closure X.zeroWeightCone := by
  classical
  let J : Finset (Fin X.dim) := Finset.univ.filter fun j => (j : ℕ) < X.numPolynomialCoords ∧ ∃ p ∈ X.zeroWeightCone, 0 < p j
  have hJ : ∀ j ∈ J, ∃ p ∈ X.zeroWeightCone, 0 < p j := fun j hj => (Finset.mem_filter.1 hj).2.2
  choose! pw hpw using hJ
  set w := ∑ j ∈ J, pw j with hwdef
  have hw : w ∈ X.zeroWeightCone := sum_mem_zero_exponents X J pw fun j hj => (hpw j hj).1
  have hwJ : ∀ j ∈ J, 1 ≤ w j := by
    intro j hj
    have hj' : (j : ℕ) < X.numPolynomialCoords := (Finset.mem_filter.1 hj).2.1
    have h1 : pw j j ≤ w j := by
      rw [hwdef, Finset.sum_apply]
      exact Finset.single_le_sum (f := fun i => pw i j) (fun i hi => (hpw i hi).1.1 j hj') hj
    have := (hpw j hj).2
    omega
  set N : ℕ := ∑ j, (m j).natAbs
  have hmN : ∀ j, -(N : ℤ) ≤ m j := by
    intro j
    have h1 : (m j).natAbs ≤ N := Finset.single_le_sum (f := fun i => (m i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
    have h2 : -((m j).natAbs : ℤ) ≤ m j := by
      rcases Int.natAbs_eq (m j) with h | h <;> omega
    omega
  have hm' : m + N • w ∈ X.zeroWeightCone := by
    refine ⟨fun j hj => ?_, ?_⟩
    · show 0 ≤ m j + (N • w) j
      rw [Pi.smul_apply, nsmul_eq_mul]
      have hw0 := hw.1 j hj
      by_cases hjJ : j ∈ J
      · have := hwJ j hjJ
        have := hmN j
        nlinarith
      · have hz : ∀ p ∈ X.zeroWeightCone, p j = 0 := by
          intro p hp
          have h0 := hp.1 j hj
          by_contra hne
          exact hjJ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, p, hp, lt_of_le_of_ne h0 (Ne.symm hne)⟩)
        rw [h j hj hz m hm, zero_add]
        exact mul_nonneg (Int.natCast_nonneg N) hw0
    · have h1 : X.weightHom m = 0 := hm
      have h2 : X.weightHom w = 0 := hw.2
      show X.weightHom (m + N • w) = 0
      rw [map_add, map_nsmul, h1, h2, smul_zero, add_zero]
  have : m = (m + N • w) - N • w := by abel
  rw [this]
  exact AddSubgroup.sub_mem _ (AddSubgroup.subset_closure hm')
    (AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure hw) _)

end Desingularization.WeakFactorization.WallCharts.CharacterAlgebras

namespace Desingularization.WeakFactorization.WallCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.SemistableReduction.BallFamilies Desingularization.WeakFactorization.WallCharts.CharacterAlgebras
universe u

theorem chart_generation (k : Type u) [Field k] [PerfectField k] : Desingularization.WeakFactorization.ToricTowers.ChartGeneration k := by
  intro K L _ _ _ _ F Y I Wd x X _ hch m hm
  obtain ⟨-, -, -, -, A0, d, W, hA0, -, hC, hU⟩ := hch
  apply mem_closure_of_weight_zero X _ m hm
  intro j0 _ hP m1 hm1
  by_contra hne
  let lam : X.weightHom.ker →+ ℤ := (Pi.evalAddMonoidHom (fun _ : Fin X.dim => ℤ) j0).comp X.weightHom.ker.subtype
  have halg := isAlgebraic_of_unramified _ A0 hU hA0.1 hA0.2.1 (X.monomial m1)
  exact not_isAlgebraic_character hC {q | (q : Fin X.dim → ℤ) ∈ X.exponentCone} lam (fun q hq => hP q ⟨hq, q.2⟩)
    ⟨m1, (AddMonoidHom.mem_ker).2 hm1⟩ hne halg

end Desingularization.WeakFactorization.WallCharts

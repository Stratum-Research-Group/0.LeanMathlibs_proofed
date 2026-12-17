import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.TorusExpansions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightLattice
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading vk K j)

def weightLattice : Submodule ℤ (Fin j → ℤ) := Submodule.span ℤ {l | G.pc l ≠ ⊥}

lemma zpow_mem_component {x : K} {l : Fin j → ℤ} (hx : x ∈ G.pc l) : ∀ n : ℤ, x ^ n ∈ G.pc (n • l) := by
  have hnat : ∀ m : ℕ, x ^ m ∈ G.pc ((m : ℤ) • l) := by
    intro m
    induction m with
    | zero => simpa using G.one
    | succ m ih =>
      have := G.mul _ _ _ _ ih hx
      rw [pow_succ]; convert this using 2; push_cast; rw [add_smul, one_smul]
  intro n
  cases n with
  | ofNat m => simpa using hnat m
  | negSucc m =>
    rw [zpow_negSucc]
    have := G.inv _ _ (hnat (m + 1))
    convert this using 2
    rw [Int.negSucc_eq, neg_smul]; push_cast; ring_nf

lemma exists_ne_zero_mem_component_of_mem_weightLattice {l : Fin j → ℤ} (hl : l ∈ weightLattice G) : ∃ x ∈ G.pc l, x ≠ 0 := by
  induction hl using Submodule.span_induction with
  | mem l hl => exact Submodule.exists_mem_ne_zero_of_ne_bot hl
  | zero => exact ⟨1, G.one, one_ne_zero⟩
  | add l l' _ _ h h' =>
    obtain ⟨x, hx, hx0⟩ := h; obtain ⟨y, hy, hy0⟩ := h'
    exact ⟨x * y, G.mul _ _ _ _ hx hy, mul_ne_zero hx0 hy0⟩
  | smul n l _ h =>
    obtain ⟨x, hx, hx0⟩ := h
    exact ⟨x ^ n, zpow_mem_component G hx n, zpow_ne_zero _ hx0⟩

lemma mem_weightLattice_of_mem_component {l : Fin j → ℤ} {f : K} (hf : f ∈ G.pc l) (hf0 : f ≠ 0) : l ∈ weightLattice G := by
  refine Submodule.subset_span ?_
  intro h; rw [h] at hf; exact hf0 ((Submodule.mem_bot k).1 hf)

def degreeZeroIntermediateField : IntermediateField k K where
  carrier := G.pc 0
  mul_mem' := fun {a b} ha hb => by simpa using G.mul 0 0 a b ha hb
  one_mem' := G.one
  add_mem' := fun ha hb => (G.pc 0).add_mem ha hb
  zero_mem' := (G.pc 0).zero_mem
  algebraMap_mem' := fun c => by
    rw [Algebra.algebraMap_eq_smul_one]; exact (G.pc 0).smul_mem c G.one
  inv_mem' := fun a ha => by simpa using G.inv 0 a ha

lemma mem_component_zero_of_mem_adjoin_component_zero (f : K) (hf : f ∈ IntermediateField.adjoin k (G.pc 0 : Set K)) : f ∈ G.pc 0 := by
  have : IntermediateField.adjoin k (G.pc 0 : Set K) ≤ degreeZeroIntermediateField G :=
    IntermediateField.adjoin_le_iff.2 (fun x hx => hx)
  exact this hf

lemma prod_mem_component {ι : Type} (s : Finset ι) (x : ι → K) (l : ι → Fin j → ℤ) (h : ∀ a ∈ s, x a ∈ G.pc (l a)) :
    ∏ a ∈ s, x a ∈ G.pc (∑ a ∈ s, l a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using G.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact G.mul _ _ _ _ (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))
end

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading vk K j)

noncomputable def weightLatticeRank : ℕ := (Submodule.basisOfPid (Pi.basisFun ℤ (Fin j)) (weightLattice G)).1
noncomputable def weightLatticeBasis : Module.Basis (Fin (weightLatticeRank G)) ℤ (weightLattice G) := (Submodule.basisOfPid (Pi.basisFun ℤ (Fin j)) (weightLattice G)).2
noncomputable def basisWeight (a : Fin (weightLatticeRank G)) : Fin j → ℤ := ((weightLatticeBasis G a : weightLattice G) : Fin j → ℤ)
noncomputable def basisWeightElement (a : Fin (weightLatticeRank G)) : K := (exists_ne_zero_mem_component_of_mem_weightLattice G (weightLatticeBasis G a).2).choose
lemma basisWeightElement_mem_component (a : Fin (weightLatticeRank G)) : basisWeightElement G a ∈ G.pc (basisWeight G a) := (exists_ne_zero_mem_component_of_mem_weightLattice G (weightLatticeBasis G a).2).choose_spec.1
lemma basisWeightElement_ne_zero (a : Fin (weightLatticeRank G)) : basisWeightElement G a ≠ 0 := (exists_ne_zero_mem_component_of_mem_weightLattice G (weightLatticeBasis G a).2).choose_spec.2

noncomputable def weightOfExponent (n : Fin (weightLatticeRank G) → ℤ) : Fin j → ℤ := ∑ a, n a • basisWeight G a

noncomputable def monomial (n : Fin (weightLatticeRank G) → ℤ) : K := ∏ a, basisWeightElement G a ^ n a

lemma monomial_mem_component (n : Fin (weightLatticeRank G) → ℤ) : monomial G n ∈ G.pc (weightOfExponent G n) :=
  prod_mem_component G _ _ _ fun a _ => zpow_mem_component G (basisWeightElement_mem_component G a) (n a)

lemma monomial_ne_zero (n : Fin (weightLatticeRank G) → ℤ) : monomial G n ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ (basisWeightElement_ne_zero G a)

lemma eq_of_weightOfExponent_eq {n m : Fin (weightLatticeRank G) → ℤ} (h : weightOfExponent G n = weightOfExponent G m) : n = m := by
  have h' : (∑ a, n a • weightLatticeBasis G a : weightLattice G) = ∑ a, m a • weightLatticeBasis G a := by
    apply Subtype.ext
    simpa [weightOfExponent, basisWeight] using h
  have := congrArg (weightLatticeBasis G).repr h'
  funext a
  have e := congrArg (fun z => z a) this
  simpa [Finsupp.single_apply] using e

noncomputable def weightLatticeRepr {l : Fin j → ℤ} (hl : l ∈ weightLattice G) : Fin (weightLatticeRank G) → ℤ := fun a => (weightLatticeBasis G).repr ⟨l, hl⟩ a

lemma weightOfExponent_weightLatticeRepr {l : Fin j → ℤ} (hl : l ∈ weightLattice G) : weightOfExponent G (weightLatticeRepr G hl) = l := by
  have h2 : ((∑ a, (weightLatticeBasis G).repr ⟨l, hl⟩ a • weightLatticeBasis G a : weightLattice G) : Fin j → ℤ) = l := by
    rw [(weightLatticeBasis G).sum_repr]
  refine Eq.trans ?_ h2
  rw [Submodule.coe_sum]
  simp only [weightOfExponent, weightLatticeRepr, basisWeight, Submodule.coe_smul]

lemma exists_mul_monomial_inv_mem_component_zero {l : Fin j → ℤ} {f : K} (hf : f ∈ G.pc l) (hf0 : f ≠ 0) :
    ∃ n : Fin (weightLatticeRank G) → ℤ, weightOfExponent G n = l ∧ f * (monomial G n)⁻¹ ∈ G.pc 0 := by
  refine ⟨weightLatticeRepr G (mem_weightLattice_of_mem_component G hf hf0), weightOfExponent_weightLatticeRepr G _, ?_⟩
  have h1 := G.inv _ _ (monomial_mem_component G (weightLatticeRepr G (mem_weightLattice_of_mem_component G hf hf0)))
  rw [weightOfExponent_weightLatticeRepr] at h1
  simpa using G.mul _ _ _ _ hf h1
end

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightLattice

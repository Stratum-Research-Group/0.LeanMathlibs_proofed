import Foliation.AllRanks.Local.TerminalCase.GaloisDescentOfCoordinateLifts
import Foliation.AllRanks.Local.DenseDecomposition.DenseBlockAnyDerivationProofs
import Foliation.Curves.Local.BoundedCase.GoodChartStatements

universe u

namespace Foliation.AllRanks.Local.TerminalCase

set_option linter.style.haveILetI false

open Foliation.Curves.Local.Derivations Foliation.Curves.Local.NormalModule Matrix

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem restrictToRelative_sum_smul_of_fintype (S : DenseBlockData F) {ι : Type*} [Fintype ι] (c : ι → Ω) (w : ι → DerivationDual k (algClosureInCompletion K) Ω) :
    S.restrictToRelative (∑ i, c i • w i) = ∑ i, c i • S.restrictToRelative (w i) := by
  ext x
  simp [DenseBlockData.restrictToRelative, LinearMap.sum_apply]

theorem liftToNormal_sum_smul (S : DenseBlockData F) (hbij : Function.Bijective (fun ω : normalSubmodule K => S.restrictToRelative (ω : DerivationDual k (algClosureInCompletion K) Ω)))
    {ι : Type*} [Fintype ι] (c : ι → Ω) (lam : ι → Module.Dual Ω S.relativeDerivations) :
    S.liftToNormal (∑ i, c i • lam i) = ∑ i, c i • S.liftToNormal (lam i) := by
  have hs := fun i => Foliation.AllRanks.Local.TerminalCase.liftToNormal_mem_normalSubmodule_and_restrictToRelative_eq S hbij (lam i)
  have hmem : ∑ i, c i • S.liftToNormal (lam i) ∈ normalSubmodule K :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hs i).1
  obtain ⟨h1, h2⟩ := Foliation.AllRanks.Local.TerminalCase.liftToNormal_mem_normalSubmodule_and_restrictToRelative_eq S hbij (∑ i, c i • lam i)
  have key : S.restrictToRelative (S.liftToNormal (∑ i, c i • lam i)) = S.restrictToRelative (∑ i, c i • S.liftToNormal (lam i)) := by
    rw [h2, Foliation.AllRanks.Local.TerminalCase.restrictToRelative_sum_smul_of_fintype]
    exact Finset.sum_congr rfl fun i _ => by rw [(hs i).2]
  exact congrArg Subtype.val (hbij.1 (a₁ := ⟨_, h1⟩) (a₂ := ⟨_, hmem⟩) key)

variable {M : Type*} [AddCommGroup M] [Module Ω M]

theorem sum_smul_sum_smul_eq_sum_vecMul_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) Ω) (f : Fin n → M) (g : Fin n → Ω) :
    ∑ l, g l • ∑ m, A l m • f m = ∑ m, (g ᵥ* A) m • f m := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_smul]
  simp [Matrix.vecMul, dotProduct]

theorem linearIndependent_sum_smul_of_isUnit_det {n : ℕ} (P : Matrix (Fin n) (Fin n) Ω) (hP : IsUnit P.det) (om : Fin n → M)
    (hom : LinearIndependent Ω om) : LinearIndependent Ω (fun l => ∑ m, P l m • om m) := by
  rw [Fintype.linearIndependent_iff] at hom ⊢
  intro g hg
  rw [Foliation.AllRanks.Local.TerminalCase.sum_smul_sum_smul_eq_sum_vecMul_smul] at hg
  have h0 : g ᵥ* P = 0 := funext fun m => hom _ hg m
  have : g = (g ᵥ* P) ᵥ* P⁻¹ := by rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hP, Matrix.vecMul_one]
  intro l
  rw [this, h0, Matrix.zero_vecMul]
  rfl

theorem isUnit_det_of_linearIndependent_eq_sum_smul {n : ℕ} (e f : Fin n → M) (he : LinearIndependent Ω e) (C : Matrix (Fin n) (Fin n) Ω)
    (h : ∀ l, e l = ∑ q, C l q • f q) : IsUnit C.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  apply hv0
  rw [Fintype.linearIndependent_iff] at he
  have : ∑ l, v l • e l = 0 := by
    simp only [h]
    rw [Foliation.AllRanks.Local.TerminalCase.sum_smul_sum_smul_eq_sum_vecMul_smul, hv]
    simp
  exact funext fun l => he v this l

theorem eq_of_linearIndependent_sum_smul_eq {n : ℕ} (e : Fin n → M) (he : LinearIndependent Ω e) {a b : Fin n → Ω}
    (h : ∑ l, a l • e l = ∑ l, b l • e l) : a = b := by
  rw [Fintype.linearIndependent_iff] at he
  have h2 : ∑ l, (a - b) l • e l = 0 := by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self]
  funext l
  exact sub_eq_zero.1 (he _ h2 l)

theorem isMaxThickTowerWithDenseBlock_of_isStandardDenseData (hstd : IsStandardFramedSetup K F) (S : DenseBlockData F) (hS : Foliation.Statement.IsStandardDenseData S) :
    Foliation.Curves.Local.BoundedCase.IsMaxThickTowerWithDenseBlock K F S.tower S.denseBlock (if S.trdeg = 0 then S.tower else S.tower.snoc S.denseBlock) := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, hB, -, -, -, -⟩ := allStatements_of_std K F hstd
  refine ⟨hS.maxThick, hS.tower_mem, hS.z_mem, fun h => by rw [if_pos h], fun h => by rw [if_neg h.ne'], ?_⟩
  by_cases h0 : S.trdeg = 0
  · rw [if_pos h0]
    refine ⟨hS.maxThick.1, le_antisymm (DenseBlockData.towerTopField_le_Ka_of_dFree S hS hB) fun a ha => ?_⟩
    haveI : IsEmpty (Fin S.trdeg) := by rw [h0]; infer_instance
    have h1 := Foliation.CodimOne.CurvesInputs.isAlgebraic_adjoin_towerTopField_z S hS hB ⟨a, ha⟩
    have hle : IntermediateField.adjoin k ((S.towerTopField : Set Ω) ∪ Set.range S.denseBlock) ≤ S.towerTopField := by
      rw [IntermediateField.adjoin_le_iff, Set.range_eq_empty, Set.union_empty]
    have h2 : IsAlgebraic S.towerTopField a := isAlgebraic_of_le_intermediateField hle h1
    have h3 : a ∈ relAlgClosure S.towerTopField := by
      rw [relAlgClosure, IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]; exact h2
    rwa [relAlgClosure_L_eq_self] at h3
  · rw [if_neg h0]
    have hL1 : S.IsInfiniteBreadthBlock := Foliation.AllRanks.Local.DenseDecomposition.denseBlockHasInfiniteBreadth K F S hS (Nat.pos_of_ne_zero h0)
    exact ⟨(S.tower.isTower_snoc_iff S.denseBlock F).2 ⟨hS.maxThick.1, hL1.1⟩, hL1.2.2⟩

end Foliation.AllRanks.Local.TerminalCase

import Foliation.AllRanks.Local.Splitting.AlgebroidModules
import Foliation.AllRanks.Local.Splitting.HorizontalBasisAbstract
import Foliation.AllRanks.Local.LieAndTame.CommutativeOfNoNilpotent
import Foliation.AllRanks.Local.TerminalCase.TauBasisIntegralBrackets

universe u

namespace Foliation.AllRanks.Local.Splitting

open Curves.Local.Derivations Curves.Local.ThickTowers GoodLocus Splitting Matrix

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

section Alg

variable (A : AlgebroidData k Ω)

theorem hat_add (X Y : Fin A.ρ → Ω) : A.anchor (X + Y) = A.anchor X + A.anchor Y := by
  ext h
  simp only [TerminalCase.hat_apply_eq_sum_anc', Derivation.add_apply, Pi.add_apply, _root_.add_mul, Finset.sum_add_distrib]

theorem hat_smul (c : Ω) (X : Fin A.ρ → Ω) : A.anchor (c • X) = c • A.anchor X := by
  ext h
  simp only [TerminalCase.hat_apply_eq_sum_anc', Derivation.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, _root_.mul_assoc]

theorem hat_zero : A.anchor 0 = 0 := by
  have := hat_smul A 0 0
  rw [zero_smul, zero_smul] at this
  exact this

theorem boundaryCoeffApply_add (X Y : Fin A.ρ → Ω) (i : Fin A.numBoundary) : A.boundaryCoeffApply (X + Y) i = A.boundaryCoeffApply X i + A.boundaryCoeffApply Y i := by
  simp only [AlgebroidData.boundaryCoeffApply, Pi.add_apply, _root_.add_mul, Finset.sum_add_distrib]

theorem boundaryCoeffApply_smul (c : Ω) (X : Fin A.ρ → Ω) (i : Fin A.numBoundary) : A.boundaryCoeffApply (c • X) i = c * A.boundaryCoeffApply X i := by
  simp only [AlgebroidData.boundaryCoeffApply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, _root_.mul_assoc]

def isotropySubmodule : Submodule Ω (Fin A.ρ → Ω) where
  carrier := {Y | A.MemIsotropy Y}
  add_mem' := fun {Y Z} hY hZ => ⟨by rw [hat_add, hY.1, hZ.1, add_zero],
    fun i => by rw [boundaryCoeffApply_add, hY.2, hZ.2, add_zero]⟩
  zero_mem' := ⟨hat_zero A, fun i => by simp [AlgebroidData.boundaryCoeffApply]⟩
  smul_mem' := fun c Y hY => ⟨by rw [hat_smul, hY.1, smul_zero], fun i => by rw [boundaryCoeffApply_smul, hY.2, MulZeroClass.mul_zero]⟩

theorem mem_isotropySubmodule (Y : Fin A.ρ → Ω) : Y ∈ isotropySubmodule A ↔ A.MemIsotropy Y := Iff.rfl

theorem brk_add_right (X Y Z : Fin A.ρ → Ω) : A.bracket X (Y + Z) = A.bracket X Y + A.bracket X Z := by
  funext m
  simp only [AlgebroidData.bracket, Pi.add_apply, hat_add, Derivation.add_apply, _root_.map_add, _root_.mul_add, _root_.add_mul,
    Finset.sum_add_distrib]
  ring

theorem brk_zero_right (X : Fin A.ρ → Ω) : A.bracket X 0 = 0 := by
  have := brk_add_right A X 0 0
  rw [add_zero] at this
  exact left_eq_add.mp this

theorem boundaryCoeffApply_brk (hA : A.IsLieRinehart) (X Y : Fin A.ρ → Ω) (i : Fin A.numBoundary) :
    A.boundaryCoeffApply (A.bracket X Y) i = A.anchor X (A.boundaryCoeffApply Y i) - A.anchor Y (A.boundaryCoeffApply X i) := by
  have := TerminalCase.sum_brk_mul_cocycleForm_eq A (fun m => A.boundaryCoeff m i) (fun a b => hA.boundaryCoeff_bracket a b i) X Y
  simpa [AlgebroidData.boundaryCoeffApply] using this

theorem brk_mem_isotropySubmodule (hA : A.IsLieRinehart) (X : Fin A.ρ → Ω) {Y : Fin A.ρ → Ω} (hY : Y ∈ isotropySubmodule A) :
    A.bracket X Y ∈ isotropySubmodule A := by
  refine ⟨?_, fun i => ?_⟩
  · rw [TerminalCase.hat_brk_eq_lie_hat hA, hY.1, lie_zero]
  · rw [boundaryCoeffApply_brk A hA, hY.2 i, hY.1, _root_.map_zero, Derivation.zero_apply, sub_zero]

theorem sum_brk_mul_eq_of_structureConstants (f : Fin A.ρ → Ω) (Q : Fin A.ρ → Fin A.ρ → Ω)
    (hf : ∀ a b, ∑ m, A.structConst a b m * f m = A.basisAnchor a (f b) - A.basisAnchor b (f a) + Q a b) (X Y : Fin A.ρ → Ω) :
    ∑ m, A.bracket X Y m * f m =
      A.anchor X (∑ m, Y m * f m) - A.anchor Y (∑ m, X m * f m) + ∑ a, ∑ b, X a * Y b * Q a b := by
  have hL : ∀ (Z W : Fin A.ρ → Ω), A.anchor Z (∑ m, W m * f m) =
      ∑ m, A.anchor Z (W m) * f m + ∑ a, ∑ m, Z a * W m * A.basisAnchor a (f m) := by
    intro Z W
    rw [map_sum]
    simp only [Derivation.leibniz, smul_eq_mul, TerminalCase.hat_apply_eq_sum_anc', Finset.mul_sum, Finset.sum_mul,
      Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => by ring
  rw [hL, hL]
  simp only [AlgebroidData.bracket, _root_.add_mul, _root_.sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ m, (∑ a, ∑ b, X a * Y b * A.structConst a b m) * f m =
      ∑ a, ∑ b, X a * Y b * (A.basisAnchor a (f b) - A.basisAnchor b (f a) + Q a b) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← hf a b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [h1]
  simp only [_root_.mul_add, _root_.mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h2 : ∑ a, ∑ b, X a * Y b * A.basisAnchor b (f a) = ∑ a, ∑ m, Y a * X m * A.basisAnchor a (f m) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [h2]
  ring

end Alg

section Mod

variable {A : AlgebroidData k Ω} (N : AlgebroidModule A)

theorem connMatrixAt_apply (X : Fin A.ρ → Ω) (i j : Fin N.rank) : N.connMatrixAt X i j = ∑ a, X a * N.connMatrix a i j := by
  simp [AlgebroidModule.connMatrixAt, Matrix.sum_apply]

theorem connMatrixAt_add (X Y : Fin A.ρ → Ω) : N.connMatrixAt (X + Y) = N.connMatrixAt X + N.connMatrixAt Y := by
  simp only [AlgebroidModule.connMatrixAt, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem connMatrixAt_smul (c : Ω) (X : Fin A.ρ → Ω) : N.connMatrixAt (c • X) = c • N.connMatrixAt X := by
  simp only [AlgebroidModule.connMatrixAt, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem connMatrixAt_mul_connMatrixAt_apply (X Y : Fin A.ρ → Ω) (i j : Fin N.rank) :
    (N.connMatrixAt Y * N.connMatrixAt X) i j = ∑ a, ∑ b, X a * Y b * ∑ l, N.connMatrix b i l * N.connMatrix a l j := by
  simp only [Matrix.mul_apply, connMatrixAt_apply, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun b _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem connMatrixAt_brk_of_flat (hF : N.IsFlat) (X Y : Fin A.ρ → Ω) :
    Statement.entrywiseDeriv (A.anchor X) (N.connMatrixAt Y) - Statement.entrywiseDeriv (A.anchor Y) (N.connMatrixAt X) + N.connMatrixAt Y * N.connMatrixAt X - N.connMatrixAt X * N.connMatrixAt Y =
      N.connMatrixAt (A.bracket X Y) := by
  ext i j
  have hFl : ∀ a b, ∑ m, A.structConst a b m * N.connMatrix m i j = A.basisAnchor a (N.connMatrix b i j) - A.basisAnchor b (N.connMatrix a i j) +
      (∑ l, N.connMatrix b i l * N.connMatrix a l j - ∑ l, N.connMatrix a i l * N.connMatrix b l j) := by
    intro a b
    have := congrFun (congrFun (hF a b) i) j
    simp only [Matrix.sub_apply, Matrix.add_apply, Statement.entrywiseDeriv, Matrix.mul_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul] at this
    rw [← this]
    ring
  have key := sum_brk_mul_eq_of_structureConstants A (fun m => N.connMatrix m i j) _ hFl X Y
  rw [connMatrixAt_apply N (A.bracket X Y), key]
  simp only [Matrix.sub_apply, Matrix.add_apply, Statement.entrywiseDeriv, connMatrixAt_mul_connMatrixAt_apply, connMatrixAt_apply]
  simp only [_root_.mul_sub, Finset.sum_sub_distrib]
  have e : ∑ a, ∑ b, X a * Y b * ∑ l, N.connMatrix a i l * N.connMatrix b l j = ∑ a, ∑ b, Y a * X b * ∑ l, N.connMatrix b i l * N.connMatrix a l j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [e]
  ring

end Mod

section Link

theorem vecMulLinear_pow_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) Ω) (m : ℕ) (v : Fin n → Ω) :
    ((Matrix.vecMulLinear M) ^ m) v = v ᵥ* (M ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih, Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, pow_succ]

theorem isNilpotent_of_isNilpotent_vecMulLinear {n : ℕ} (M : Matrix (Fin n) (Fin n) Ω)
    (h : IsNilpotent (Matrix.vecMulLinear M)) : IsNilpotent M := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  ext i j
  have := congrFun (vecMulLinear_pow_apply M m (Pi.single i 1)) j
  rw [hm, TerminalCase.single_one_vecMul_eq_row] at this
  simpa using this.symm

theorem derivation_vecMul (D : Derivation k Ω Ω) {n : ℕ} (v : Fin n → Ω) (M : Matrix (Fin n) (Fin n) Ω) :
    (fun j => D ((v ᵥ* M) j)) = v ᵥ* Statement.entrywiseDeriv D M + (fun i => D (v i)) ᵥ* M := by
  funext j
  simp only [Matrix.vecMul, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Pi.add_apply, Statement.entrywiseDeriv,
    Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

end Link

section Main

variable {A : AlgebroidData k Ω} (hA : A.IsLieRinehart) (N : AlgebroidModule A) (hF : N.IsFlat)

def connectionOnIsotropy : isotropySubmodule A →ₗ[Ω] Module.End Ω (Fin N.rank → Ω) where
  toFun Y := Matrix.vecMulLinear (N.connMatrixAt Y.1)
  map_add' Y Z := by
    ext1 v
    simp [connMatrixAt_add]
  map_smul' c Y := by
    ext1 v
    simp [connMatrixAt_smul]

include hF in
theorem connMatrixAt_brk_of_mem_isotropySubmodule {Y Z : Fin A.ρ → Ω} (hY : Y ∈ isotropySubmodule A) (hZ : Z ∈ isotropySubmodule A) :
    N.connMatrixAt (A.bracket Y Z) = N.connMatrixAt Z * N.connMatrixAt Y - N.connMatrixAt Y * N.connMatrixAt Z := by
  rw [← connMatrixAt_brk_of_flat N hF, hY.1, hZ.1]
  ext i j
  simp [Statement.entrywiseDeriv]

include hF in
theorem connMatrixAt_brk_of_right_mem_isotropySubmodule (X : Fin A.ρ → Ω) {Y : Fin A.ρ → Ω} (hY : Y ∈ isotropySubmodule A) :
    N.connMatrixAt (A.bracket X Y) = Statement.entrywiseDeriv (A.anchor X) (N.connMatrixAt Y) + N.connMatrixAt Y * N.connMatrixAt X - N.connMatrixAt X * N.connMatrixAt Y := by
  rw [← connMatrixAt_brk_of_flat N hF, hY.1]
  have : Statement.entrywiseDeriv (0 : Derivation k Ω Ω) (N.connMatrixAt X) = 0 := by ext i j; simp [Statement.entrywiseDeriv]
  rw [this, sub_zero]

include hA hF in

theorem exists_isotropy_basis_brk_eq_zero (hN : IsotropyActsNonNilpotently N) [IsAlgClosed Ω] [CharZero Ω] (X : Fin A.ρ → Ω) :
    ∃ (n : ℕ) (Y' : Fin n → Fin A.ρ → Ω), LinearIndependent Ω Y' ∧
      Submodule.span Ω (Set.range Y') = isotropySubmodule A ∧ ∀ i, A.bracket X (Y' i) = 0 := by
  classical
  let nab : (Fin N.rank → Ω) →+ (Fin N.rank → Ω) :=
    { toFun := nablaVec (A.anchor X) (N.connMatrixAt X)
      map_zero' := by funext j; simp [nablaVec]
      map_add' := fun v w => by
        funext j
        simp only [nablaVec, Pi.add_apply, _root_.map_add, Matrix.add_vecMul]
        ring }
  have hnab : ∀ (c : Ω) (v : Fin N.rank → Ω), nab (c • v) = A.anchor X c • v + c • nab v := by
    intro c v
    funext j
    simp only [nab, AddMonoidHom.coe_mk, ZeroHom.coe_mk, nablaVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Derivation.leibniz, Matrix.smul_vecMul]
    ring
  let ad : isotropySubmodule A →+ isotropySubmodule A :=
    { toFun := fun Y => ⟨A.bracket X Y.1, brk_mem_isotropySubmodule A hA X Y.2⟩
      map_zero' := Subtype.ext (brk_zero_right A X)
      map_add' := fun Y Z => Subtype.ext (brk_add_right A X Y.1 Z.1) }
  have hcl : ∀ Y Z : isotropySubmodule A, ∃ W : isotropySubmodule A, connectionOnIsotropy N W = connectionOnIsotropy N Y * connectionOnIsotropy N Z - connectionOnIsotropy N Z * connectionOnIsotropy N Y := by
    intro Y Z
    refine ⟨⟨A.bracket Y.1 Z.1, brk_mem_isotropySubmodule A hA Y.1 Z.2⟩, ?_⟩
    refine LinearMap.ext fun v => ?_
    simp only [connectionOnIsotropy, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply, Module.End.mul_apply,
      Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, connMatrixAt_brk_of_mem_isotropySubmodule N hF Y.2 Z.2, Matrix.vecMul_sub]
  have hnilW : ∀ Y : isotropySubmodule A, IsNilpotent (connectionOnIsotropy N Y) → Y = 0 := by
    intro Y hY
    exact Subtype.ext (hN Y.1 Y.2 (isNilpotent_of_isNilpotent_vecMulLinear _ hY))
  have hcomm := LieAndTame.representationCommOfNoNilpotent Ω (Fin N.rank → Ω) (isotropySubmodule A) (connectionOnIsotropy N) hcl hnilW
  have hcompat : ∀ (Y : isotropySubmodule A) (v : Fin N.rank → Ω), connectionOnIsotropy N (ad Y) v = nab (connectionOnIsotropy N Y v) - connectionOnIsotropy N Y (nab v) := by
    intro Y v
    simp only [connectionOnIsotropy, ad, nab, LinearMap.coe_mk, AddHom.coe_mk, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Matrix.vecMulLinear_apply, nablaVec]
    rw [connMatrixAt_brk_of_right_mem_isotropySubmodule N hF X Y.2, derivation_vecMul, Matrix.add_vecMul, Matrix.vecMul_sub, Matrix.vecMul_add,
      Matrix.vecMul_vecMul, Matrix.vecMul_vecMul]
    abel
  obtain ⟨n, b, hb⟩ := exists_basis_killed_by_adjoint (A.anchor X) nab hnab ad (connectionOnIsotropy N) hcomm hnilW hcompat
  refine ⟨n, fun i => (b i : Fin A.ρ → Ω), ?_, ?_, fun i => congrArg Subtype.val (hb i)⟩
  · exact b.linearIndependent.map' (isotropySubmodule A).subtype (Submodule.ker_subtype _)
  · have : Set.range (fun i => (b i : Fin A.ρ → Ω)) = (isotropySubmodule A).subtype '' Set.range b := by
      rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]

end Main

end Foliation.AllRanks.Local.Splitting

import Foliation.Statement.CodimOneInputsLocalToGlobal

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

structure StrictHenselianSetting.IsStandardRings (S : StrictHenselianSetting k Ω E) : Prop where
  charZero : CharZero k
  frame_standard : IsStandardFramedSetup S.residueField S.frame
  extendedTower_spec : IsMaxThickTowerWithDenseBlock S.residueField S.frame S.thickTower S.denseBlock S.extendedTower
  isAlgClosed : IsAlgClosed E
  isAlgebraic : Algebra.IsAlgebraic S.functionField E
  functionField_fg : S.functionField.FG
  affineRing_le : (S.affineRing : Set E) ⊆ S.functionField
  affineRing_fg : S.affineRing.FG
  affineRing_fraction : ∀ x ∈ S.functionField, ∃ a ∈ S.affineRing, ∃ b ∈ S.affineRing, b ≠ 0 ∧ x = a / b
  centrePrime_isPrime : S.centrePrime.IsPrime
  localRing_eq : (S.localRing : Set E) = {z | ∃ a b : S.affineRing, b ∉ S.centrePrime ∧ z = (a : E) / (b : E)}
  localRing_normal : IsIntegrallyClosed S.localRing
  localRing_dim : ringKrullDim S.localRing = S.dim
  residueMap_mem : ∀ h ∈ S.localRing, S.residueMap h ∈ S.residueField
  residueMap_surj : ∀ a ∈ S.residueField, ∃ h ∈ S.localRing, S.residueMap h = a
  residueMap_add : ∀ a ∈ S.localRing, ∀ b ∈ S.localRing, S.residueMap (a + b) = S.residueMap a + S.residueMap b
  residueMap_mul : ∀ a ∈ S.localRing, ∀ b ∈ S.localRing, S.residueMap (a * b) = S.residueMap a * S.residueMap b
  residueMap_algebraMap : ∀ c : k, S.residueMap (algebraMap k E c) = algebraMap k Ω c
  residueMap_eq_zero_iff : ∀ h ∈ S.localRing, S.residueMap h = 0 ↔ (h = 0 ∨ h⁻¹ ∉ S.localRing)
  numRoots_le : S.numRoots ≤ S.dim
  rootDegree_pos : 0 < S.rootDegree
  regularParams_pow_mem : ∀ i : Fin S.dim, (i : ℕ) < S.numRoots → S.regularParams i ^ S.rootDegree ∈ S.localRing
  kummerNormalization_eq : (S.kummerNormalization : Set E) =
    {h | h ∈ IntermediateField.adjoin S.functionField {v | ∃ i : Fin S.dim, (i : ℕ) < S.numRoots ∧ v = S.regularParams i} ∧ IsIntegral S.localRing h}
  regularParams_mem : ∀ i, S.regularParams i ∈ S.kummerNormalization
  kummerNormalization_regular : ∃ _ : IsRegularLocalRing S.kummerNormalization,
    Ideal.span {a : S.kummerNormalization | ∃ i, (a : E) = S.regularParams i} = IsLocalRing.maximalIdeal S.kummerNormalization ∧
    ringKrullDim S.kummerNormalization = S.dim
  residueEval_mem_residueField : ∀ h ∈ S.kummerNormalization, S.residueEval h ∈ S.residueField
  kummerNormalization_le : S.kummerNormalization ≤ S.strictHenselization
  strictHenselization_henselian : IsHenselianLocalAt S.strictHenselization S.residueEvalKernel
  strictHenselization_indEtale : ∃ h : S.kummerNormalization ≤ S.strictHenselization,
    @Algebra.LocalIndEtale S.kummerNormalization S.strictHenselization _ _ (Subalgebra.inclusion h).toRingHom.toAlgebra
  residueEval_add : ∀ a ∈ S.strictHenselization, ∀ b ∈ S.strictHenselization, S.residueEval (a + b) = S.residueEval a + S.residueEval b
  residueEval_mul : ∀ a ∈ S.strictHenselization, ∀ b ∈ S.strictHenselization, S.residueEval (a * b) = S.residueEval a * S.residueEval b
  residueEval_algebraMap : ∀ c : k, S.residueEval (algebraMap k E c) = algebraMap k Ω c
  residueEval_mem : ∀ h ∈ S.strictHenselization, S.residueEval h ∈ algClosureInCompletion S.residueField
  residueEval_surj : ∀ a ∈ algClosureInCompletion S.residueField, ∃ h ∈ S.strictHenselization, S.residueEval h = a
  residueEval_eq_residueMap : ∀ h ∈ S.localRing, S.residueEval h = S.residueMap h
  residueCoordLift_fraction : ∀ p : S.CoordIndex, ∃ a b : S.affineRing, a ∉ S.centrePrime ∧ b ∉ S.centrePrime ∧ S.residueCoordLift p = (a : E) / (b : E)
  residueMap_residueCoordLift : ∀ p : S.CoordIndex, S.residueMap (S.residueCoordLift p) = S.residueCoord p
  residueValuation_nonneg_of_mem_affineRing : ∀ h ∈ S.affineRing, 0 ≤ S.residueValuation h

theorem StrictHenselianSetting.IsStandard.toIsStandardRings {S : StrictHenselianSetting k Ω E} (h : S.IsStandard) : S.IsStandardRings where
  charZero := h.charZero
  frame_standard := h.frame_standard
  extendedTower_spec := h.extendedTower_spec
  isAlgClosed := h.isAlgClosed
  isAlgebraic := h.isAlgebraic
  functionField_fg := h.functionField_fg
  affineRing_le := h.affineRing_le
  affineRing_fg := h.affineRing_fg
  affineRing_fraction := h.affineRing_fraction
  centrePrime_isPrime := h.centrePrime_isPrime
  localRing_eq := h.localRing_eq
  localRing_normal := h.localRing_normal
  localRing_dim := h.localRing_dim
  residueMap_mem := h.residueMap_mem
  residueMap_surj := h.residueMap_surj
  residueMap_add := h.residueMap_add
  residueMap_mul := h.residueMap_mul
  residueMap_algebraMap := h.residueMap_algebraMap
  residueMap_eq_zero_iff := h.residueMap_eq_zero_iff
  numRoots_le := h.numRoots_le
  rootDegree_pos := h.rootDegree_pos
  regularParams_pow_mem := h.regularParams_pow_mem
  kummerNormalization_eq := h.kummerNormalization_eq
  regularParams_mem := h.regularParams_mem
  kummerNormalization_regular := h.kummerNormalization_regular
  residueEval_mem_residueField := h.residueEval_mem_residueField
  kummerNormalization_le := h.kummerNormalization_le
  strictHenselization_henselian := h.strictHenselization_henselian
  strictHenselization_indEtale := h.strictHenselization_indEtale
  residueEval_add := h.residueEval_add
  residueEval_mul := h.residueEval_mul
  residueEval_algebraMap := h.residueEval_algebraMap
  residueEval_mem := h.residueEval_mem
  residueEval_surj := h.residueEval_surj
  residueEval_eq_residueMap := h.residueEval_eq_residueMap
  residueCoordLift_fraction := h.residueCoordLift_fraction
  residueMap_residueCoordLift := h.residueMap_residueCoordLift
  residueValuation_nonneg_of_mem_affineRing := h.residueValuation_nonneg_of_mem_affineRing

end Foliation.Curves.LocalToGlobal

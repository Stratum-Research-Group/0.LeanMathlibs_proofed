import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.ValuationBalls.DerivationApproximation
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower

variable {p : ℕ} [Fact p.Prime] {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} [MixedCharValuedField p w]
variable {L : IntermediateField k Ω} {n : ℕ} {τb : Fin n → tiltIntegers p w} {E : ℝ≥0} {Es : ℕ → ℝ≥0}
  {d : ∀ N, Fin n → Derivation k (level L τb N) (level L τb N)} {γ π : tiltIntegers p w}

theorem Tower.derivation_mul_const (T : Tower L τb E Es d) (G : IsGammaBounded k Es γ) (i : Fin n) {z c : tiltIntegers p w} (hz : z ∈ valuationBound L τb)
    (hc : c ∈ constantBound p w k) : degree d i γ (z * c) = c * degree d i γ z := by
  rw [T.derivation_mul G i hz (openBall_le_closedBall _ hc), T.derivation_const G i hc, mul_zero, zero_add]

open Classical in
noncomputable def differential (d : ∀ N, Fin n → Derivation k (level L τb N) (level L τb N)) (i : Fin n) (γ π : tiltIntegers p w)
    (x : tiltMaximalIdeal p w) : tiltMaximalIdeal p w :=
  if h : ∃ zj : tiltIntegers p w × ℕ, zj.1 ∈ valuationBound L τb ∧ x = inclusionMap p w zj.1 / inclusionMap p w π ^ zj.2 then
    inclusionMap p w (degree d i γ h.choose.1) / (inclusionMap p w γ * inclusionMap p w π ^ h.choose.2) else 0

structure DerivationData (L : IntermediateField k Ω) {n : ℕ} (τb : Fin n → tiltIntegers p w) (E : ℝ≥0) (Es : ℕ → ℝ≥0)
    (d : ∀ N, Fin n → Derivation k (level L τb N) (level L τb N)) (γ π : tiltIntegers p w) : Prop where
  T : Tower L τb E Es d
  G : IsGammaBounded k Es γ
  γ0 : γ ≠ 0
  πC : π ∈ constantBound p w k
  π0 : π ≠ 0
  π1 : tiltValuation p w π < 1

namespace DerivationData
variable (H : DerivationData L τb E Es d γ π) (i : Fin n)
include H

theorem fieldDerivation_eq {z : tiltIntegers p w} (hz : z ∈ valuationBound L τb) (j : ℕ) :
    differential d i γ π (inclusionMap p w z / inclusionMap p w π ^ j) = inclusionMap p w (degree d i γ z) / (inclusionMap p w γ * inclusionMap p w π ^ j) := by
  have h : ∃ zj : tiltIntegers p w × ℕ, zj.1 ∈ valuationBound L τb ∧ inclusionMap p w z / inclusionMap p w π ^ j = inclusionMap p w zj.1 / inclusionMap p w π ^ zj.2 :=
    ⟨(z, j), hz, rfl⟩
  rw [differential, dif_pos h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  set z₀ := h.choose.1
  set j₀ := h.choose.2
  have hπ : ∀ m : ℕ, inclusionMap p w π ^ m ≠ 0 := fun m => pow_ne_zero m (inclusion_ne_zero H.π0)
  rw [div_eq_div_iff (hπ _) (hπ _), ← map_pow, ← map_pow, ← map_mul, ← map_mul] at h2
  have h3 := congrArg (degree d i γ) (inclusion_injective h2)
  rw [H.T.derivation_mul_const H.G i hz ((constantBound p w k).pow_mem H.πC _),
    H.T.derivation_mul_const H.G i h1 ((constantBound p w k).pow_mem H.πC _)] at h3
  have h4 := congrArg (inclusionMap p w) h3
  rw [map_mul, map_mul, map_pow, map_pow] at h4
  rw [div_eq_div_iff (mul_ne_zero (inclusion_ne_zero H.γ0) (hπ _)) (mul_ne_zero (inclusion_ne_zero H.γ0) (hπ _))]
  linear_combination (-(inclusionMap p w γ)) * h4

theorem fieldDerivation_inclusion {z : tiltIntegers p w} (hz : z ∈ valuationBound L τb) : differential d i γ π (inclusionMap p w z) = inclusionMap p w (degree d i γ z) / inclusionMap p w γ := by
  have := H.fieldDerivation_eq i hz 0
  simpa using this

theorem exists_denominator {x y : tiltMaximalIdeal p w} (hx : x ∈ lattice L τb) (hy : y ∈ lattice L τb) :
    ∃ z ∈ valuationBound L τb, ∃ z' ∈ valuationBound L τb, ∃ j : ℕ, x = inclusionMap p w z / inclusionMap p w π ^ j ∧ y = inclusionMap p w z' / inclusionMap p w π ^ j := by
  have hπV : π ∈ valuationBound L τb := openBall_le_closedBall _ H.πC
  obtain ⟨z, hz, j, rfl⟩ := H.T.exists_denominator hπV H.π0 H.π1 hx
  obtain ⟨z', hz', j', rfl⟩ := H.T.exists_denominator hπV H.π0 H.π1 hy
  have hπ : inclusionMap p w π ≠ 0 := inclusion_ne_zero H.π0
  refine ⟨z * π ^ j', (valuationBound L τb).mul_mem hz ((valuationBound L τb).pow_mem hπV _), z' * π ^ j,
    (valuationBound L τb).mul_mem hz' ((valuationBound L τb).pow_mem hπV _), j + j', ?_, ?_⟩
  · rw [map_mul, map_pow, pow_add]; field_simp
  · rw [map_mul, map_pow, pow_add]; field_simp

theorem fieldDerivation_mem {x : tiltMaximalIdeal p w} (hx : x ∈ lattice L τb) : differential d i γ π x ∈ lattice L τb := by
  have hπV : π ∈ valuationBound L τb := openBall_le_closedBall _ H.πC
  obtain ⟨z, hz, j, rfl⟩ := H.T.exists_denominator hπV H.π0 H.π1 hx
  rw [H.fieldDerivation_eq i hz]
  exact div_mem (inclusion_mem_lattice (H.T.derivation_mem H.G i hz))
    (mul_mem (inclusion_mem_lattice (openBall_le_closedBall _ (const_mem_openBall H.G.const))) (pow_mem (inclusion_mem_lattice hπV) j))

theorem fieldDerivation_add {x y : tiltMaximalIdeal p w} (hx : x ∈ lattice L τb) (hy : y ∈ lattice L τb) :
    differential d i γ π (x + y) = differential d i γ π x + differential d i γ π y := by
  obtain ⟨z, hz, z', hz', j, rfl, rfl⟩ := H.exists_denominator hx hy
  rw [← add_div, ← map_add, H.fieldDerivation_eq i ((valuationBound L τb).add_mem hz hz'), H.fieldDerivation_eq i hz, H.fieldDerivation_eq i hz',
    H.T.derivation_add H.G i hz hz', map_add, add_div]

theorem fieldDerivation_mul {x y : tiltMaximalIdeal p w} (hx : x ∈ lattice L τb) (hy : y ∈ lattice L τb) :
    differential d i γ π (x * y) = x * differential d i γ π y + y * differential d i γ π x := by
  obtain ⟨z, hz, z', hz', j, rfl, rfl⟩ := H.exists_denominator hx hy
  have hπ : inclusionMap p w π ≠ 0 := inclusion_ne_zero H.π0
  have hγ : inclusionMap p w γ ≠ 0 := inclusion_ne_zero H.γ0
  rw [div_mul_div_comm, ← map_mul, ← pow_add, H.fieldDerivation_eq i ((valuationBound L τb).mul_mem hz hz'), H.fieldDerivation_eq i hz, H.fieldDerivation_eq i hz',
    H.T.derivation_mul H.G i hz hz', map_add, map_mul, map_mul, pow_add]
  field_simp

theorem fieldDerivation_const {c : tiltMaximalIdeal p w} (hc : c ∈ TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) : differential d i γ π c = 0 := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := ball_div_mem hc
  have haV := openBall_le_closedBall (level L τb) ha
  have hbV := openBall_le_closedBall (level L τb) hb
  have h1 : differential d i γ π (inclusionMap p w a) = 0 := by rw [H.fieldDerivation_inclusion i haV, H.T.derivation_const H.G i ha, map_zero, zero_div]
  have h2 : differential d i γ π (inclusionMap p w b) = 0 := by rw [H.fieldDerivation_inclusion i hbV, H.T.derivation_const H.G i hb, map_zero, zero_div]
  have h3 := H.fieldDerivation_mul i (inclusion_mem_lattice hbV) (div_mem (inclusion_mem_lattice haV) (inclusion_mem_lattice hbV))
  rw [mul_div_cancel₀ _ (inclusion_ne_zero hb0), h1, h2, mul_zero, add_zero] at h3
  exact (mul_eq_zero.1 h3.symm).resolve_left (inclusion_ne_zero hb0)

theorem fieldDerivation_generator (j : Fin n) : differential d i γ π (inclusionMap p w (τb j)) = if i = j then inclusionMap p w (τb j) else 0 := by
  have hτ : τb j ∈ valuationBound L τb := fun N => ⟨tauPow τb N j, H.T.generatorAt_mem N j, by simp [tauPow]⟩
  rw [H.fieldDerivation_inclusion i hτ, H.T.derivation_generator H.G i j]
  split_ifs with h
  · rw [map_mul, mul_div_cancel_left₀ _ (inclusion_ne_zero H.γ0)]
  · rw [map_zero, zero_div]

theorem fieldDerivation_norm_le {x : tiltMaximalIdeal p w} (hx : x ∈ lattice L τb) : tiltFieldValuation p w (differential d i γ π x) ≤ E * tiltFieldValuation p w x := by
  have hπV : π ∈ valuationBound L τb := openBall_le_closedBall _ H.πC
  obtain ⟨z, hz, j, rfl⟩ := H.T.exists_denominator hπV H.π0 H.π1 hx
  have hγ : 0 < tiltValuation p w γ := pos_iff_ne_zero.2 (mt tiltValuation_eq_zero.1 H.γ0)
  have hπ : 0 < tiltValuation p w π ^ j := pow_pos (pos_iff_ne_zero.2 (mt tiltValuation_eq_zero.1 H.π0)) j
  rw [H.fieldDerivation_eq i hz, map_div₀, map_div₀, map_mul, map_pow, fracValuation_algebraMap, fracValuation_algebraMap, fracValuation_algebraMap,
    fracValuation_algebraMap, div_le_iff₀ (mul_pos hγ hπ)]
  calc tiltValuation p w (degree d i γ z) ≤ tiltValuation p w γ * E * tiltValuation p w z := H.T.derivation_norm_le H.G i hz
    _ = E * (tiltValuation p w z / tiltValuation p w π ^ j) * (tiltValuation p w γ * tiltValuation p w π ^ j) := by
        field_simp

noncomputable def derivation : Derivation (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (lattice L τb) (lattice L τb) :=
  Derivation.mk'
    { toFun := fun x => ⟨differential d i γ π x, H.fieldDerivation_mem i x.2⟩
      map_add' := fun x y => Subtype.ext (H.fieldDerivation_add i x.2 y.2)
      map_smul' := fun c x => Subtype.ext (by
        have h := H.fieldDerivation_mul i ((lattice L τb).algebraMap_mem c) x.2
        have h0 : differential d i γ π (algebraMap (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (tiltMaximalIdeal p w) c) = 0 := H.fieldDerivation_const i c.2
        rw [h0, mul_zero, add_zero] at h
        exact h) }
    (fun x y => Subtype.ext (H.fieldDerivation_mul i x.2 y.2))

theorem derivation_apply (x : lattice L τb) : ((H.derivation i x : lattice L τb) : tiltMaximalIdeal p w) = differential d i γ π x := rfl

end DerivationData

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower

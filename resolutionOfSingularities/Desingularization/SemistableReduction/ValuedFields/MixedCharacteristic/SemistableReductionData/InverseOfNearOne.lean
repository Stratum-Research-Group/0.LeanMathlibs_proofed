import Mathlib
open scoped NNReal
open Matrix
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTransfer

variable {K : Type u} [Field K] (v : Valuation K ℝ≥0) {n : ℕ}

theorem exists_inv_of_valuation_sub_one_lt (M : Matrix (Fin n) (Fin n) K) (h : ∀ i l, v (M i l - (1 : Matrix (Fin n) (Fin n) K) i l) < 1) :
    ∃ U : Matrix (Fin n) (Fin n) K, M * U = 1 ∧ ∀ i l, v (U i l) ≤ 1 := by
  have hle : ∀ i l, v (M i l) ≤ 1 := by
    intro i l
    have h1 : v ((1 : Matrix (Fin n) (Fin n) K) i l) ≤ 1 := by
      rw [Matrix.one_apply]; split_ifs <;> simp
    have := v.map_add (M i l - (1 : Matrix (Fin n) (Fin n) K) i l) ((1 : Matrix (Fin n) (Fin n) K) i l)
    rw [sub_add_cancel] at this
    exact this.trans (max_le (h i l).le h1)
  let MV : Matrix (Fin n) (Fin n) v.integer := fun i l => ⟨M i l, hle i l⟩
  have hres : MV.map (IsLocalRing.residue v.integer) = 1 := by
    ext i l
    rw [Matrix.map_apply, ← sub_eq_zero]
    have : (1 : Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField v.integer)) i l
        = IsLocalRing.residue v.integer ((1 : Matrix (Fin n) (Fin n) v.integer) i l) := by
      rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    rw [this, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    have e : (((MV i l - (1 : Matrix (Fin n) (Fin n) v.integer) i l : v.integer)) : K)
        = M i l - (1 : Matrix (Fin n) (Fin n) K) i l := by
      rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp [MV]
    rw [e]; exact h i l
  have hdet : IsUnit MV.det := by
    have : IsLocalRing.residue v.integer MV.det = 1 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hres, det_one]
    exact (isUnit_map_iff (IsLocalRing.residue v.integer) _).1 (by rw [this]; exact isUnit_one)
  refine ⟨(MV⁻¹).map v.integer.subtype, ?_, fun i l => (MV⁻¹ i l).2⟩
  have h1 : MV * MV⁻¹ = 1 := Matrix.mul_nonsing_inv MV hdet
  have h2 := congrArg (fun X : Matrix (Fin n) (Fin n) v.integer => X.map v.integer.subtype) h1
  simp only [Matrix.map_mul] at h2
  have h3 : MV.map v.integer.subtype = M := by ext i l; rfl
  rw [h3] at h2
  rw [h2]
  ext i l
  rw [Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTransfer

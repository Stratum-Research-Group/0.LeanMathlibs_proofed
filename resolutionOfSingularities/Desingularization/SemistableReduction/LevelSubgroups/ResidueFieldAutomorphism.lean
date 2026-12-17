import Desingularization.SemistableReduction.LevelSubgroups.LowerTriangularExpansion
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.ReductionLiftModIdeal
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

section
variable {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
  (h : P ≃ₐ[k] P) (hiso : ∀ z, ‖h z‖ = ‖z‖)

noncomputable def restrictValuationRing : valuationRing P →+* valuationRing P where
  toFun a := ⟨h a, mem_valuationSubring_iff.2 (by rw [hiso]; exact mem_valuationSubring_iff.1 a.2)⟩
  map_one' := by ext1; simp
  map_mul' a b := by ext1; simp
  map_zero' := by ext1; simp
  map_add' a b := by ext1; simp

instance instIsLocalHomRestrictValuationRing : IsLocalHom (restrictValuationRing h hiso) where
  map_nonunit a ha := by
    rw [isUnit_iff_norm_eq_one] at ha ⊢
    change ‖h (a : P)‖ = 1 at ha
    rwa [hiso] at ha

noncomputable def residueFieldAut : Desingularization.NonarchimedeanAnalysis.NormResidueField P →+* Desingularization.NonarchimedeanAnalysis.NormResidueField P := IsLocalRing.ResidueField.map (restrictValuationRing h hiso)

lemma residueFieldAut_residue {z : P} (hz : ‖z‖ ≤ 1) : residueFieldAut h hiso (residue z) = residue (h z) := by
  rw [residue_eq_residue_mk hz, residueFieldAut, IsLocalRing.ResidueField.map_residue, residue_eq_residue_mk (by rw [hiso]; exact hz)]; rfl
end

lemma mul_lt_one_of_lt_one_of_le_one {c r : ℝ} (hc : c < 1) (hr0 : 0 ≤ r) (hr : r ≤ 1) : c * r < 1 := by
  rcases le_or_gt c 0 with h0 | h0
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg h0 hr0) one_pos
  · exact lt_of_le_of_lt (mul_le_of_le_one_right h0.le hr) hc

lemma norm_eq_of_norm_sub_le_mul_norm {P : Type u} [NormedField P] [IsUltrametricDist P] {a b : P} {c : ℝ} (hc : c < 1)
    (h : ‖a - b‖ ≤ c * ‖b‖) : ‖a‖ = ‖b‖ := by
  by_cases hb0 : b = 0
  · subst hb0; rw [sub_zero, norm_zero, mul_zero] at h; rw [norm_zero]; exact le_antisymm h (norm_nonneg _)
  have hb : 0 < ‖b‖ := norm_pos_iff.2 hb0
  have hlt : ‖a - b‖ < ‖b‖ := lt_of_le_of_lt h (by nlinarith)
  have : a = b + (a - b) := by ring
  rw [this]
  exact IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hlt) |>.trans (max_eq_left hlt.le)

lemma charP_residueField_subfield {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
    {p : ℕ} [CharP k p] [CharP P p] (htriv : ∀ c : k, c ≠ 0 → ‖algebraMap k P c‖ = 1) (K' : Subfield P) :
    CharP (Desingularization.NonarchimedeanAnalysis.NormResidueField K') p := by
  refine ⟨fun n => ?_⟩
  have e : (n : Desingularization.NonarchimedeanAnalysis.NormResidueField K') = IsLocalRing.residue (valuationSubring K') (n : valuationSubring K') := by simp
  rw [e, residue_valuationSubring_eq_zero_iff]
  have e2 : ‖(((n : valuationSubring K') : K') : P)‖ = ‖(n : P)‖ := by simp
  change ‖(((n : valuationSubring K') : K') : P)‖ < 1 ↔ p ∣ n
  rw [e2]
  constructor
  · intro hlt
    by_contra hnd
    have hk : (n : k) ≠ 0 := by rwa [Ne, CharP.cast_eq_zero_iff k p]
    have := htriv _ hk
    rw [map_natCast] at this
    rw [this] at hlt; exact lt_irrefl _ hlt
  · intro hd
    rw [(CharP.cast_eq_zero_iff P p n).2 hd, norm_zero]; exact one_pos
end Desingularization.SemistableReduction.AnalyticFrames.ReductionLiftModIdeal

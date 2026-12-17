import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.TriangularGeneration
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GoodReductionLifting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

section
variable {k : Type u} [Field k] {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
  (h : P ≃ₐ[k] P) (hiso : ∀ z, ‖h z‖ = ‖z‖)

noncomputable def valuationHeight : valuationPolyhedron P →+* valuationPolyhedron P where
  toFun a := ⟨h a, mem_valuationSubring_iff_norm_le_one.2 (by rw [hiso]; exact mem_valuationSubring_iff_norm_le_one.1 a.2)⟩
  map_one' := by ext1; simp
  map_mul' a b := by ext1; simp
  map_zero' := by ext1; simp
  map_add' a b := by ext1; simp

instance instIsLocalHomValuationHeight : IsLocalHom (valuationHeight h hiso) where
  map_nonunit a ha := by
    rw [isUnit_iff_norm_eq_one] at ha ⊢
    change ‖h (a : P)‖ = 1 at ha
    rwa [hiso] at ha

noncomputable def heightBound : residue P →+* residue P := IsLocalRing.ResidueField.map (valuationHeight h hiso)

lemma residue_le_bound {z : P} (hz : ‖z‖ ≤ 1) : heightBound h hiso (restrictScalars z) = restrictScalars (h z) := by
  rw [residue_mk hz, heightBound, IsLocalRing.ResidueField.map_residue, residue_mk (by rw [hiso]; exact hz)]; rfl
end

lemma dist_lt_of_near {c r : ℝ} (hc : c < 1) (hr0 : 0 ≤ r) (hr : r ≤ 1) : c * r < 1 := by
  rcases le_or_gt c 0 with h0 | h0
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg h0 hr0) one_pos
  · exact lt_of_le_of_lt (mul_le_of_le_one_right h0.le hr) hc

lemma norm_eq_of_near {P : Type u} [NormedField P] [IsUltrametricDist P] {a b : P} {c : ℝ} (hc : c < 1)
    (h : ‖a - b‖ ≤ c * ‖b‖) : ‖a‖ = ‖b‖ := by
  by_cases hb0 : b = 0
  · subst hb0; rw [sub_zero, norm_zero, mul_zero] at h; rw [norm_zero]; exact le_antisymm h (norm_nonneg _)
  have hb : 0 < ‖b‖ := norm_pos_iff.2 hb0
  have hlt : ‖a - b‖ < ‖b‖ := lt_of_le_of_lt h (by nlinarith)
  have : a = b + (a - b) := by ring
  rw [this]
  exact IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hlt) |>.trans (max_eq_left hlt.le)

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GoodReductionLifting

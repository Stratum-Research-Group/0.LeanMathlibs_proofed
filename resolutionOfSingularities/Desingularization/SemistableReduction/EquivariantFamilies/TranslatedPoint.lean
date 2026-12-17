import Desingularization.SemistableReduction.ChartsOfValuations.ProductCharts
import Desingularization.SemistableReduction.StableCharts.IsometricFamilies
import Desingularization.SemistableReduction.ChartsOfValuations.PolynomialEvalSubring
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.EquivariantActions.TranslatedPoint
open Desingularization.SemistableReduction.LocalMonomialization

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem coe_normValuation (x : Ω) : ((FormalFlows.normValuation Ω x : ℝ≥0) : ℝ) = ‖x‖ := rfl

theorem normValuation_le_iff {x y : Ω} : FormalFlows.normValuation Ω x ≤ FormalFlows.normValuation Ω y ↔ ‖x‖ ≤ ‖y‖ := by
  rw [← NNReal.coe_le_coe, coe_normValuation, coe_normValuation]

theorem normValuation_lt_one_iff {x : Ω} : FormalFlows.normValuation Ω x < 1 ↔ ‖x‖ < 1 := by
  rw [← NNReal.coe_lt_coe, coe_normValuation, NNReal.coe_one]

theorem normValuation_le_one_iff {x : Ω} : FormalFlows.normValuation Ω x ≤ 1 ↔ ‖x‖ ≤ 1 := by
  rw [← NNReal.coe_le_coe, coe_normValuation, NNReal.coe_one]

theorem normValuation_eq_one_iff {x : Ω} : FormalFlows.normValuation Ω x = 1 ↔ ‖x‖ = 1 := by
  rw [← NNReal.coe_inj, coe_normValuation, NNReal.coe_one]

variable {K : IntermediateField k Ω} (C : MonomialChart (FormalFlows.normValuation Ω) K)

theorem norm_le_one_of_mem_localRing {f : Ω} (hf : f ∈ C.R) : ‖f‖ ≤ 1 := by
  obtain ⟨B, hB, hR⟩ := C.aff
  have : f ∈ (C.R : Set Ω) := hf
  rw [hR] at this
  obtain ⟨g, hg, h, -, h1, rfl⟩ := this
  rw [norm_div, (normValuation_eq_one_iff.1 h1), div_one]
  exact normValuation_le_one_iff.1 (hB.2.1 g hg)

theorem mem_of_mem_localRing {f : Ω} (hf : f ∈ C.R) : f ∈ K := by
  obtain ⟨B, hB, hR⟩ := C.aff
  have : f ∈ (C.R : Set Ω) := hf
  rw [hR] at this
  obtain ⟨g, hg, h, hh, -, rfl⟩ := this
  have hg' : g ∈ K := (hB.2.2 g).2 ⟨g, hg, 1, B.one_mem, by simp⟩
  have hh' : h ∈ K := (hB.2.2 h).2 ⟨h, hh, 1, B.one_mem, by simp⟩
  exact div_mem hg' hh'

theorem coordinates_mem_localRing (i : C.CoordinateIndex) : C.coordinates i ∈ C.R := by
  rcases i with i | i | i
  · exact (C.x_mem i).1
  · exact (C.y_mem i).1
  · exact C.W_mem i

theorem norm_coordinates_le_one (i : C.CoordinateIndex) : ‖C.coordinates i‖ ≤ 1 := norm_le_one_of_mem_localRing C (coordinates_mem_localRing C i)

noncomputable def translatedCoordinates (j : Fin C.c) (b : Ω) (i : C.CoordinateIndex) : Ω :=
  C.coordinates i + if i = Sum.inr (Sum.inl j) then b else 0

theorem norm_translatedCoordinates_sub_le (j : Fin C.c) (b : Ω) (i : C.CoordinateIndex) : ‖translatedCoordinates C j b i - C.coordinates i‖ ≤ ‖b‖ := by
  unfold translatedCoordinates
  split_ifs <;> simp

theorem norm_translatedCoordinates_le_one (j : Fin C.c) {b : Ω} (hb : ‖b‖ ≤ 1) (i : C.CoordinateIndex) : ‖translatedCoordinates C j b i‖ ≤ 1 := by
  unfold translatedCoordinates
  split_ifs
  · exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_coordinates_le_one C i) hb)
  · simpa using norm_coordinates_le_one C i

def IsTranslatedPoint (j : Fin C.c) (b : Ω) (Q : C.R →ₐ[k] Ω) : Prop :=
  (∀ i (f : C.R), (f : Ω) = C.coordinates i → Q f = translatedCoordinates C j b i) ∧ ∀ f : C.R, ‖Q f - f‖ < 1

theorem isCentred_val : Charts.IsCentred (FormalFlows.normValuation Ω) C C.R.val := fun f =>
  ⟨normValuation_le_one_iff.2 (norm_le_one_of_mem_localRing C f.2), fun h => h⟩

variable [IsAlgClosed Ω]

theorem existsUnique_isTranslatedPoint (hS : Charts.ExistsUniquePointOfCoordinates k Ω (FormalFlows.normValuation Ω)) (j : Fin C.c) {b : Ω} (hb : ‖b‖ < 1) : ∃! Q, IsTranslatedPoint C j b Q := by
  obtain ⟨Q, ⟨h1, h2⟩, h3⟩ := hS K C Ω (FormalFlows.normValuation Ω) C.R.val (isCentred_val C) (translatedCoordinates C j b) fun i f hf => by
    rw [normValuation_lt_one_iff]
    change ‖translatedCoordinates C j b i - (f : Ω)‖ < 1
    rw [hf]
    exact (norm_translatedCoordinates_sub_le C j b i).trans_lt hb
  exact ⟨Q, ⟨h1, fun f => normValuation_lt_one_iff.1 (h2 f)⟩, fun Q' hQ' =>
    h3 Q' ⟨hQ'.1, fun f => normValuation_lt_one_iff.2 (hQ'.2 f)⟩⟩

noncomputable def translatedPoint (hS : Charts.ExistsUniquePointOfCoordinates k Ω (FormalFlows.normValuation Ω)) (j : Fin C.c) (b : Ω) : C.R →ₐ[k] Ω :=
  if hb : ‖b‖ < 1 then (existsUnique_isTranslatedPoint C hS j hb).exists.choose else C.R.val

variable {C} {hS : Charts.ExistsUniquePointOfCoordinates k Ω (FormalFlows.normValuation Ω)}

theorem isTranslatedPoint_translatedPoint {j : Fin C.c} {b : Ω} (hb : ‖b‖ < 1) : IsTranslatedPoint C j b (translatedPoint C hS j b) := by
  unfold translatedPoint
  rw [dif_pos hb]
  exact (existsUnique_isTranslatedPoint C hS j hb).exists.choose_spec

theorem eq_translatedPoint_of_isTranslatedPoint {j : Fin C.c} {b : Ω} (hb : ‖b‖ < 1) {Q : C.R →ₐ[k] Ω} (hQ : IsTranslatedPoint C j b Q) :
    Q = translatedPoint C hS j b :=
  (existsUnique_isTranslatedPoint C hS j hb).unique hQ (isTranslatedPoint_translatedPoint hb)

theorem translatedPoint_zero (j : Fin C.c) : translatedPoint C hS j 0 = C.R.val := by
  refine (eq_translatedPoint_of_isTranslatedPoint (by simp) ⟨fun i f hf => ?_, fun f => by simp⟩).symm
  simp [translatedCoordinates, hf]

theorem translatedPoint_coordinates {j : Fin C.c} {b : Ω} (hb : ‖b‖ < 1) (i : C.CoordinateIndex) :
    translatedPoint C hS j b ⟨C.coordinates i, coordinates_mem_localRing C i⟩ = translatedCoordinates C j b i := (isTranslatedPoint_translatedPoint hb).1 i _ rfl

theorem norm_translatedPoint_sub_lt_one {j : Fin C.c} {b : Ω} (hb : ‖b‖ < 1) (f : C.R) :
    ‖translatedPoint C hS j b f - f‖ < 1 := (isTranslatedPoint_translatedPoint hb).2 f

theorem norm_translatedPoint_le_one {j : Fin C.c} {b : Ω} (hb : ‖b‖ < 1) (f : C.R) : ‖translatedPoint C hS j b f‖ ≤ 1 := by
  have h := IsUltrametricDist.norm_add_le_max (translatedPoint C hS j b f - f) (f : Ω)
  rw [sub_add_cancel] at h
  exact h.trans (max_le (norm_translatedPoint_sub_lt_one hb f).le (norm_le_one_of_mem_localRing C f.2))

end
end Desingularization.SemistableReduction.EquivariantActions.TranslatedPoint

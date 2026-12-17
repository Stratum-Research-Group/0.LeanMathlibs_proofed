import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PrimitiveElementLift

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

abbrev residueRing (Q : Type u) [NormedField Q] [IsUltrametricDist Q] : Type u := IsLocalRing.ResidueField (stalk Q)

noncomputable def restriction (x : Q) : residueRing Q := by
  classical
  exact if h : ‖x‖ ≤ 1 then IsLocalRing.residue (stalk Q) ⟨x, mem_integers.2 h⟩ else 0

lemma residue_algebraMap (x : Q) (h : ‖x‖ ≤ 1) : restriction x = IsLocalRing.residue (stalk Q) ⟨x, mem_integers.2 h⟩ := by
  simp [restriction, h]

lemma residue_eq_zero_iff {x : Q} (h : ‖x‖ ≤ 1) : restriction x = 0 ↔ ‖x‖ < 1 := by
  rw [residue_algebraMap x h]
  constructor
  · intro h0
    by_contra hc
    exact (residue_ne_zero_iff (⟨x, mem_integers.2 h⟩ : stalk Q)).2 (le_antisymm h (not_lt.1 hc)) h0
  · intro hl
    by_contra h0
    exact absurd ((residue_ne_zero_iff (⟨x, mem_integers.2 h⟩ : stalk Q)).1 h0) hl.ne

lemma residue_add {x y : Q} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : restriction (x + y) = restriction x + restriction y := by
  have hxy : ‖x + y‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  rw [residue_algebraMap _ hxy, residue_algebraMap _ hx, residue_algebraMap _ hy, ← map_add]; rfl

lemma residue_mul {x y : Q} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : restriction (x * y) = restriction x * restriction y := by
  have hxy : ‖x * y‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy
  rw [residue_algebraMap _ hxy, residue_algebraMap _ hx, residue_algebraMap _ hy, ← map_mul]; rfl

lemma residue_neg {x : Q} (hx : ‖x‖ ≤ 1) : restriction (-x) = - restriction x := by
  have : ‖-x‖ ≤ 1 := by rwa [norm_neg]
  rw [residue_algebraMap _ this, residue_algebraMap _ hx, ← map_neg]; rfl

lemma residue_sub {x y : Q} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : restriction (x - y) = restriction x - restriction y := by
  rw [sub_eq_add_neg, residue_add hx (by rwa [norm_neg]), residue_neg hy, ← sub_eq_add_neg]

lemma residue_one : restriction (1 : Q) = 1 := by
  rw [residue_algebraMap _ (by simp)]
  exact (map_one (IsLocalRing.residue (stalk Q)) : _ = _) ▸ rfl

lemma residue_zero : restriction (0 : Q) = 0 := by
  rw [residue_eq_zero_iff (by simp)]; simp

lemma residue_eq_iff {x y : Q} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : restriction x = restriction y ↔ ‖x - y‖ < 1 := by
  have hxy : ‖x - y‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rwa [norm_neg]))
  rw [← residue_eq_zero_iff hxy, residue_sub hx hy, sub_eq_zero]

lemma residue_pow {x : Q} (hx : ‖x‖ ≤ 1) (n : ℕ) : restriction (x ^ n) = restriction x ^ n := by
  induction n with
  | zero => simp [residue_one]
  | succ n ih =>
    rw [pow_succ, residue_mul (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx) hx, ih, pow_succ]

lemma residue_inv {x : Q} (hx : ‖x‖ = 1) : restriction x⁻¹ = (restriction x)⁻¹ := by
  have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hx; exact zero_ne_one hx
  have h1 : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv, hx, inv_one]
  have : restriction x * restriction x⁻¹ = 1 := by rw [← residue_mul hx.le h1, mul_inv_cancel₀ hx0, residue_one]
  exact (eq_inv_of_mul_eq_one_right this)

lemma residue_ne_zero_iff {x : Q} (hx : ‖x‖ ≤ 1) : restriction x ≠ 0 ↔ ‖x‖ = 1 := by
  rw [Ne, residue_eq_zero_iff hx, not_lt]; exact ⟨fun h => le_antisymm hx h, fun h => h.ge⟩

lemma exists_residue (θ : residueRing Q) : ∃ x : Q, ‖x‖ ≤ 1 ∧ restriction x = θ := by
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective θ
  exact ⟨y.1, mem_integers.1 y.2, by rw [residue_algebraMap _ (mem_integers.1 y.2)]⟩

lemma norm_sum_le_one {ι : Type*} (s : Finset ι) (f : ι → Q) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one h

lemma norm_sum_lt_one {ι : Type*} (s : Finset ι) (f : ι → Q) (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · simp [hs]
  · obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun i => ‖f i‖) hs
    exact lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      fun j hj => hmax j hj) (h i hi)

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.PrimitiveElementLift

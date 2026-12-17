import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.PlacesAndEmbeddings.EmbeddingsAndLevels
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FinsetAdjoinSubfield
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

namespace ExistsCommonUniformizer

def IsUniformizer {E : Type*} [Field E] (w : Valuation E ℝ≥0) (ϖ : E) : Prop :=
  ϖ ≠ 0 ∧ w ϖ < 1 ∧ ∀ x : E, w x < 1 → w x ≤ w ϖ

noncomputable def toAbsoluteValue {E : Type*} [Field E] (w : Valuation E ℝ≥0) : AbsoluteValue E ℝ where
  toFun x := (w x : ℝ)
  map_mul' x y := by simp
  nonneg' x := NNReal.coe_nonneg _
  eq_zero' x := by simp
  add_le' x y := by
    have h : w (x + y) ≤ w x + w y := (w.map_add x y).trans (max_le (le_add_of_nonneg_right zero_le) (le_add_of_nonneg_left zero_le))
    exact_mod_cast h

theorem toAbsoluteValue_apply {E : Type*} [Field E] (w : Valuation E ℝ≥0) (x : E) : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsCommonUniformizer.toAbsoluteValue w x = (w x : ℝ) := rfl

theorem weak_approximation {E : Type*} [Field E] {J : Type*} [Finite J] (v : J → AbsoluteValue E ℝ)
    (h : ∀ j, (v j).IsNontrivial) (hv : Pairwise fun i j => ¬ (v i).IsEquiv (v j)) (u : J → E) (hu : ∀ j, u j ≠ 0) :
    ∃ ϖ : E, ∀ j, v j (ϖ - u j) < v j (u j) := by
  classical
  have := Fintype.ofFinite J
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ∀ j, r ≤ v j (u j) := by
    rcases isEmpty_or_nonempty J with hJ | hJ
    · exact ⟨1, one_pos, fun j => hJ.elim j⟩
    · obtain ⟨j₀, hj₀⟩ := Finite.exists_min (fun j => v j (u j))
      exact ⟨_, (v j₀).pos (hu j₀), hj₀⟩
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp (AbsoluteValue.denseRange_algebraMap_pi h hv)
    (fun j => WithAbs.toAbs (v j) (u j)) r hr0
  refine ⟨y, fun j => ?_⟩
  have h1 := (dist_pi_lt_iff hr0).1 hy j
  rw [dist_comm, dist_eq_norm] at h1
  exact lt_of_lt_of_le h1 (hr j)

theorem IsUniformizer.of_isEquiv {E : Type*} [Field E] {w w' : Valuation E ℝ≥0} (h : (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsCommonUniformizer.toAbsoluteValue w).IsEquiv (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsCommonUniformizer.toAbsoluteValue w')) {ϖ : E} (hϖ : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsCommonUniformizer.IsUniformizer w ϖ) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsCommonUniformizer.IsUniformizer w' ϖ := by
  have h1 : ∀ x, w x < 1 ↔ w' x < 1 := fun x => by
    have := h.lt_one_iff (x := x)
    simpa [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsCommonUniformizer.toAbsoluteValue_apply] using this
  have h2 : ∀ x y, w x ≤ w y ↔ w' x ≤ w' y := fun x y => by
    have := h.le_iff_le (x := x) (y := y)
    simpa [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsCommonUniformizer.toAbsoluteValue_apply] using this
  exact ⟨hϖ.1, (h1 _).1 hϖ.2.1, fun x hx => (h2 _ _).1 (hϖ.2.2 x ((h1 x).2 hx))⟩

theorem IsUniformizer.of_valuation_eq {E : Type*} [Field E] {w : Valuation E ℝ≥0} {u ϖ : E} (hu : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsCommonUniformizer.IsUniformizer w u) (h : w ϖ = w u) : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsCommonUniformizer.IsUniformizer w ϖ := by
  refine ⟨fun h0 => ?_, h ▸ hu.2.1, fun x hx => h ▸ hu.2.2 x hx⟩
  rw [h0, map_zero] at h
  exact hu.1 ((w.zero_iff).1 h.symm)

theorem exists_common_isUniformizer {E : Type*} [Field E] {J : Type*} [Finite J] (w : J → Valuation E ℝ≥0) (u : J → E) (hu : ∀ j, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsCommonUniformizer.IsUniformizer (w j) (u j)) :
    ∃ ϖ : E, ∀ j, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsCommonUniformizer.IsUniformizer (w j) ϖ := by
  classical
  let s : Setoid J :=
    { r := fun i j => (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsCommonUniformizer.toAbsoluteValue (w i)).IsEquiv (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsCommonUniformizer.toAbsoluteValue (w j))
      iseqv := ⟨fun _ => AbsoluteValue.IsEquiv.refl _, fun h => h.symm, fun h h' => h.trans h'⟩ }
  let rep : Quotient s → J := Quotient.out
  obtain ⟨ϖ, hϖ⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsCommonUniformizer.weak_approximation (fun q : Quotient s => Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsCommonUniformizer.toAbsoluteValue (w (rep q)))
    (fun q => ⟨u (rep q), (hu _).1, by
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsCommonUniformizer.toAbsoluteValue_apply]
      exact_mod_cast (hu (rep q)).2.1.ne⟩)
    (fun q q' hne heq => hne (by
      have : s.r (rep q) (rep q') := heq
      exact Quotient.out_equiv_out.1 this))
    (fun q => u (rep q)) (fun q => (hu _).1)
  refine ⟨ϖ, fun j => ?_⟩
  have h1 : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsCommonUniformizer.IsUniformizer (w (rep ⟦j⟧)) ϖ := by
    refine (hu _).of_valuation_eq (Valuation.map_eq_of_sub_lt _ ?_)
    have := hϖ ⟦j⟧
    simpa [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsCommonUniformizer.toAbsoluteValue_apply] using this
  have h2 : s.r (rep ⟦j⟧) j := Quotient.mk_out (s := s) j
  exact h1.of_isEquiv h2

theorem exists_isUniformizerAt (k : Type u) [Field k] (F : Type u) [Field F] [Algebra k F] (O : Type u) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra k O] [Algebra O F] [IsScalarTower k O F] [IsFractionRing O F] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround k) (ι : O →ₐ[k] g.Eb)
    (hG : Desingularization.SemistableReduction.LevelSubrings.IsGroundOf O g ι) (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E] (τ : E →+* g.Eb)
    (hτ : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsEmbeddingOver (F := F) g ι τ) : ∃ ϖ : E, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsUniformizerAt g τ ϖ := by
  classical
  obtain ⟨hinj, hE₀, hval, hint, -⟩ := hG
  have hF : ∀ r : F, τ (algebraMap F E r) ∈ g.E₀ := by
    intro r
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := O) r
    rw [map_div₀, map_div₀, hτ, hτ]
    exact (hE₀ _).2 ⟨a, b, nonZeroDivisors.ne_zero hb, rfl⟩
  let R : IntermediateField k g.Eb := Subfield.toIntermediateField τ.fieldRange
    (fun c => ⟨algebraMap F E (algebraMap O F (algebraMap k O c)), by rw [hτ]; exact ι.commutes c⟩)
  have hle : g.E₀ ≤ R := by
    intro x hx
    obtain ⟨a, b, hb, rfl⟩ := (hE₀ x).1 hx
    exact ⟨algebraMap F E (algebraMap O F a) / algebraMap F E (algebraMap O F b), by rw [map_div₀, hτ, hτ]⟩
  let B := Module.finBasis F E
  let s : Finset g.Eb := Finset.univ.image (fun i => τ (B i))
  obtain ⟨L, hL⟩ := Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield.exists_subfield_eq_adjoin_finset g s
  have hin : ∀ y : E, τ y ∈ L.E := by
    intro y
    rw [hL, ← B.sum_repr y, map_sum]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, map_mul]
    refine mul_mem (IntermediateField.subset_adjoin _ _ (Or.inl (hF _))) (IntermediateField.subset_adjoin _ _ (Or.inr ?_))
    simp [s]
  have hout : L.E ≤ R := by
    rw [hL]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro x (hx | hx)
    · exact hle hx
    · simp only [s, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
      obtain ⟨i, rfl⟩ := hx
      exact ⟨B i, rfl⟩
  obtain ⟨ϖ, hϖ⟩ : ∃ ϖ : E, τ ϖ = L.ϖ := hout L.mem
  refine ⟨ϖ, fun h0 => L.ne (by rw [← hϖ, h0, map_zero]), hϖ ▸ L.lt, fun x hx => ?_⟩
  obtain ⟨y, -, hy1, hy⟩ := L.unif (τ x) (hin x) hx
  rw [hy, hϖ, map_mul]
  exact mul_le_of_le_one_right zero_le hy1

end ExistsCommonUniformizer

open Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsCommonUniformizer in
theorem exists_common_uniformizer : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsCommonUniformizer.{u} := by
  intro k _ F _ _ m O _ _ _ _ _ _ _ g ι hG E₂ _ _ _
  classical
  have hfin : ∀ i, Finite {τ : E₂ →+* (g i).Eb // Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsEmbeddingOver (F := F) (g i) (ι i) τ} := fun i =>
    Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.finite_embeddings_over k F (O i) (g i) (ι i) (hG i) E₂
  let J := Σ i : Fin m, {τ : E₂ →+* (g i).Eb // Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsEmbeddingOver (F := F) (g i) (ι i) τ}
  have hex : ∀ j : J, ∃ ϖ : E₂, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsUniformizerAt (g j.1) j.2.1 ϖ := fun j =>
    Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsCommonUniformizer.exists_isUniformizerAt k F (O j.1) (g j.1) (ι j.1) (hG j.1) E₂ j.2.1 j.2.2
  choose u hu using hex
  obtain ⟨ϖ, hϖ⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsCommonUniformizer.exists_common_isUniformizer (J := J) (fun j => (g j.1).vE.comap j.2.1) u hu
  exact ⟨ϖ, fun i τ hτ => hϖ ⟨i, τ, hτ⟩⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr

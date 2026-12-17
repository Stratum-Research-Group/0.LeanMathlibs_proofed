import Desingularization.LogResolution.ThickLocalUniformization.LaurentMonomialValuation
import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.ThickLocalUniformization.ChartProperties.ValueGroupSpans
open Desingularization.LogResolution.ValuationCenters

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

def ValIndepBounded (w : Valuation Ω ℝ≥0) (K : IntermediateField k Ω) : Prop :=
  BddAbove {m | ∃ x : Fin m → K, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w K) x}

def ValueSpans (w : Valuation Ω ℝ≥0) (K : IntermediateField k Ω) {ι : Type} [Fintype ι] (x : ι → Ω) : Prop :=
  ∀ f ∈ K, f ≠ 0 → ∃ n : ℕ, 0 < n ∧ ∃ α : ι → ℤ, w f ^ n = w (laurentMonomial x α)

theorem valueSpans_monomialParams_of_valIndepBounded {K : IntermediateField k Ω} (C : Chart w K) (hB : ValIndepBounded w K) : ValueSpans w K C.x := by
  intro f hf h0
  by_contra hne
  push Not at hne
  have hw0 : ∀ i, w (C.x i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (C.monomialParams_ne_zero i)
  have hI : Desingularization.MultiplicativelyIndependentValues w (Fin.cons f C.x : Fin (C.r + 1) → Ω) := by
    refine ⟨fun i => Fin.cases h0 (fun j => C.monomialParams_ne_zero j) i, fun a ha => ?_⟩
    rw [Fin.prod_univ_succ] at ha
    simp only [Fin.cons_zero, Fin.cons_succ] at ha
    have ha0 : a 0 = 0 := by
      by_contra h
      rcases lt_or_gt_of_ne h with h | h
      · refine hne (-(a 0)).toNat (by omega) (fun i => a i.succ) ?_
        rw [valuation_laurentMonomial, ← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg]
        exact (eq_inv_of_mul_eq_one_right ha).symm
      · refine hne (a 0).toNat (by omega) (-fun i => a i.succ) ?_
        rw [laurentMonomial_neg, map_inv₀, valuation_laurentMonomial, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
        exact eq_inv_of_mul_eq_one_left ha
    rw [ha0, zpow_zero, one_mul] at ha
    have := C.valIndep.2 _ ha
    funext i
    exact Fin.cases ha0 (fun j => congrFun this j) i
  have hm : ∀ i, (Fin.cons f C.x : Fin (C.r + 1) → Ω) i ∈ K := fun i =>
    Fin.cases hf (fun j => C.mem_field_of_mem_ring (C.x_mem j).1) i
  have h1 : C.r + 1 ≤ Desingularization.rationalRank (Desingularization.restrict w K) :=
    le_csSup hB ⟨fun i => ⟨_, hm i⟩, (Desingularization.LogResolution.Henselization.AbhyankarIndependence.multiplicativelyIndependentValues_restrict_iff _).2 hI⟩
  rw [← C.r_eq] at h1
  omega

def toIntermediateFieldOverGround (κ : Subfield Ω) (K : IntermediateField k Ω) (h : ∀ c ∈ κ, c ∈ K) : IntermediateField κ Ω :=
  K.toSubfield.toIntermediateField fun c => h c c.2

theorem valuation_algebraMap_ground_eq_one {κ : Subfield Ω} {K : IntermediateField k Ω} {A : Subalgebra k Ω} (hA : IsAffineModel κ w K A) :
    ∀ c : κ, c ≠ 0 → w (algebraMap κ Ω c) = 1 := fun c hc => by
  have h1 : w (c : Ω) ≤ 1 := hA.2.1 _ (hA.ground_mem _ c.2)
  have h2 : w (c : Ω)⁻¹ ≤ 1 := hA.2.1 _ (hA.ground_mem _ (κ.inv_mem c.2))
  have h0 : w (c : Ω) ≠ 0 := (Valuation.ne_zero_iff w).2 fun h => hc (Subtype.ext h)
  rw [map_inv₀] at h2
  exact le_antisymm h1 ((inv_le_one₀ (pos_iff_ne_zero.2 h0)).1 h2)

theorem exists_toIntermediateFieldOverGround_eq_adjoin (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {κ : Subfield Ω} {K : IntermediateField k Ω}
    {A : Subalgebra k Ω} (hA : IsAffineModel κ w K A) : ∃ S : Finset Ω,
    toIntermediateFieldOverGround κ K (fun c hc => hA.le (hA.ground_mem c hc)) = IntermediateField.adjoin κ (S : Set Ω) := by
  obtain ⟨S, hS⟩ := hA.exists_finset_eq_adjoin
  refine ⟨S, le_antisymm (fun f hf => ?_) (IntermediateField.adjoin_le_iff.2 fun z hz => ?_)⟩
  · let D : Subalgebra k Ω := { (IntermediateField.adjoin κ (S : Set Ω)).toSubring with
      algebraMap_mem' := fun c => (IntermediateField.adjoin κ (S : Set Ω)).algebraMap_mem
        ⟨_, (bot_le : (⊥ : Subfield Ω) ≤ κ) (hk c)⟩ }
    have hAD : A ≤ D := by
      rw [hS]
      refine Algebra.adjoin_le ?_
      rintro z (hz | hz)
      · exact (IntermediateField.adjoin κ (S : Set Ω)).algebraMap_mem ⟨z, hz⟩
      · exact IntermediateField.subset_adjoin κ _ hz
    obtain ⟨g, hg, h, hh, rfl⟩ := (hA.2.2 f).1 hf
    exact (IntermediateField.adjoin κ (S : Set Ω)).div_mem (hAD hg) (hAD hh)
  · exact hA.le (hS ▸ Algebra.subset_adjoin (Or.inr hz))

theorem essFiniteType_toIntermediateFieldOverGround (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {κ : Subfield Ω} {K : IntermediateField k Ω}
    {A : Subalgebra k Ω} (hA : IsAffineModel κ w K A) :
    Algebra.EssFiniteType κ (toIntermediateFieldOverGround κ K (fun c hc => hA.le (hA.ground_mem c hc))) := by
  obtain ⟨S, hS⟩ := exists_toIntermediateFieldOverGround_eq_adjoin hk hA
  rw [hS]
  exact IntermediateField.essFiniteType_iff.2 ⟨S, rfl⟩

theorem valIndepBounded_of_isAffineModel (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {κ : Subfield Ω} {K : IntermediateField k Ω}
    {A : Subalgebra k Ω} (hA : IsAffineModel κ w K A) : ValIndepBounded w K := by
  haveI := essFiniteType_toIntermediateFieldOverGround hk hA
  exact (Desingularization.LogResolution.Henselization.AbhyankarIndependence.bddAbove_card_independent_values_residues (w := w) (valuation_algebraMap_ground_eq_one hA) (toIntermediateFieldOverGround κ K (fun c hc => hA.le (hA.ground_mem c hc)))).1

theorem valueSpans_monomialParams (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {K : IntermediateField k Ω} (C : Chart w K) :
    ValueSpans w K C.x := by
  obtain ⟨κ, B, hB, -⟩ := C.exists_isAffineModel
  exact valueSpans_monomialParams_of_valIndepBounded C (valIndepBounded_of_isAffineModel hk hB)

end Desingularization.LogResolution.ThickLocalUniformization.ChartProperties.ValueGroupSpans

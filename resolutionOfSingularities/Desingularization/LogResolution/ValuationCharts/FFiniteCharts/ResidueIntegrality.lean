import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.AdaptedMonomialBasis
import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

def BddValIndep (w : Valuation Ω ℝ≥0) (K : IntermediateField k Ω) : Prop :=
  BddAbove {m | ∃ x : Fin m → K, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w K) x}

def MonomialValuesSpan (w : Valuation Ω ℝ≥0) (K : IntermediateField k Ω) {ι : Type} [Fintype ι] (x : ι → Ω) : Prop :=
  ∀ f ∈ K, f ≠ 0 → ∃ n : ℕ, 0 < n ∧ ∃ α : ι → ℤ, w f ^ n = w (laurentMonomial x α)

theorem monomialValuesSpan_monomialCoords_of_bddValIndep {K : IntermediateField k Ω} (C : ValuationChart w K) (hB : BddValIndep w K) : MonomialValuesSpan w K C.x := by
  intro f hf h0
  by_contra hne
  push Not at hne
  have hw0 : ∀ i, w (C.x i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (C.monomialCoords_ne_zero i)
  have hwf : w f ≠ 0 := (Valuation.ne_zero_iff w).2 h0
  have hI : Desingularization.MultiplicativelyIndependentValues w (Fin.cons f C.x : Fin (C.r + 1) → Ω) := by
    refine ⟨fun i => Fin.cases h0 (fun j => C.monomialCoords_ne_zero j) i, fun a ha => ?_⟩
    rw [Fin.prod_univ_succ] at ha
    simp only [Fin.cons_zero, Fin.cons_succ] at ha
    have hP : (∏ i, w (C.x i) ^ a i.succ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hw0 i)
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
    Fin.cases hf (fun j => C.mem_of_mem_centerRing (C.x_mem j).1) i
  have h1 : C.r + 1 ≤ Desingularization.rationalRank (Desingularization.restrict w K) :=
    le_csSup hB ⟨fun i => ⟨_, hm i⟩, (Desingularization.LogResolution.Henselization.AbhyankarIndependence.multiplicativelyIndependentValues_restrict_iff _).2 hI⟩
  rw [← C.r_eq] at h1
  omega

theorem le_of_monomialValuesSpan {K : IntermediateField k Ω} {r : ℕ} {x : Fin r → Ω} (hx0 : ∀ i, x i ≠ 0) (hS : MonomialValuesSpan w K x)
    {m : ℕ} (y : Fin m → K) (hy : Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w K) y) : m ≤ r := by
  have hy' := (Desingularization.LogResolution.Henselization.AbhyankarIndependence.multiplicativelyIndependentValues_restrict_iff y).1 hy
  choose n hn α hα using fun j => hS (y j) (y j).2 (hy'.1 j)
  have hwx : ∀ i, w (x i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (hx0 i)
  have hli : LinearIndependent ℤ α := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h1 : ∏ j, w (y j : Ω) ^ (g j * n j) = 1 := by
      have e : ∀ j, w (y j : Ω) ^ (g j * n j) = w (laurentMonomial x (g j • α j)) := fun j => by
        rw [laurentMonomial_zsmul, map_zpow₀, ← hα, mul_comm, zpow_mul, zpow_natCast]
      simp only [e]
      rw [← map_prod]
      have : ∏ j, laurentMonomial x (g j • α j) = laurentMonomial x (∑ j, g j • α j) := by
        induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
        | empty => simp [laurentMonomial_zero]
        | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, laurentMonomial_add hx0, ih]
      rw [this, hg, laurentMonomial_zero, map_one]
    have := congrFun (hy'.2 _ h1) j
    simp only [Pi.zero_apply, mul_eq_zero, Nat.cast_eq_zero] at this
    rcases this with h | h
    · exact h
    · exact absurd h (hn j).ne'
  simpa using hli.fintype_card_le_finrank

theorem eq_rationalRank_restrict {K : IntermediateField k Ω} {r : ℕ} {x : Fin r → Ω} (hxK : ∀ i, x i ∈ K) (hx : Desingularization.MultiplicativelyIndependentValues w x)
    (hS : MonomialValuesSpan w K x) : r = Desingularization.rationalRank (Desingularization.restrict w K) := by
  have hb : ∀ m ∈ {m | ∃ y : Fin m → K, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w K) y}, m ≤ r := fun m ⟨y, hy⟩ => le_of_monomialValuesSpan hx.1 hS y hy
  have hm : r ∈ {m | ∃ y : Fin m → K, Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w K) y} :=
    ⟨fun i => ⟨_, hxK i⟩, (Desingularization.LogResolution.Henselization.AbhyankarIndependence.multiplicativelyIndependentValues_restrict_iff _).2 hx⟩
  exact le_antisymm (le_csSup ⟨r, hb⟩ hm) (csSup_le ⟨r, hm⟩ hb)

def overGround (κ : Subfield Ω) (K : IntermediateField k Ω) (h : ∀ c ∈ κ, c ∈ K) : IntermediateField κ Ω :=
  K.toSubfield.toIntermediateField fun c => h c c.2

theorem valuation_algebraMap_eq_one_of_isAffineModel {κ : Subfield Ω} {K : IntermediateField k Ω} {A : Subalgebra k Ω} (hA : IsAffineModel κ w K A) :
    ∀ c : κ, c ≠ 0 → w (algebraMap κ Ω c) = 1 := fun c hc => by
  have h1 : w (c : Ω) ≤ 1 := hA.2.1 _ (hA.ground_subset _ c.2)
  have h2 : w (c : Ω)⁻¹ ≤ 1 := hA.2.1 _ (hA.ground_subset _ (κ.inv_mem c.2))
  have h0 : w (c : Ω) ≠ 0 := (Valuation.ne_zero_iff w).2 fun h => hc (Subtype.ext h)
  rw [map_inv₀] at h2
  exact le_antisymm h1 ((inv_le_one₀ (pos_iff_ne_zero.2 h0)).1 h2)

theorem exists_overGround_eq_adjoin_finset (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {κ : Subfield Ω} {K : IntermediateField k Ω}
    {A : Subalgebra k Ω} (hA : IsAffineModel κ w K A) : ∃ S : Finset Ω,
    overGround κ K (fun c hc => hA.le_toSubalgebra (hA.ground_subset c hc)) = IntermediateField.adjoin κ (S : Set Ω) := by
  obtain ⟨S, hS⟩ := hA.exists_finset_eq_adjoin_union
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
  · exact hA.le_toSubalgebra (hS ▸ Algebra.subset_adjoin (Or.inr hz))

theorem essFiniteType_overGround (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {κ : Subfield Ω} {K : IntermediateField k Ω}
    {A : Subalgebra k Ω} (hA : IsAffineModel κ w K A) :
    Algebra.EssFiniteType κ (overGround κ K (fun c hc => hA.le_toSubalgebra (hA.ground_subset c hc))) := by
  obtain ⟨S, hS⟩ := exists_overGround_eq_adjoin_finset hk hA
  rw [hS]
  exact IntermediateField.essFiniteType_iff.2 ⟨S, rfl⟩

theorem bddValIndep_of_isAffineModel (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {κ : Subfield Ω} {K : IntermediateField k Ω}
    {A : Subalgebra k Ω} (hA : IsAffineModel κ w K A) : BddValIndep w K := by
  haveI := essFiniteType_overGround hk hA
  exact (Desingularization.LogResolution.Henselization.AbhyankarIndependence.bddAbove_card_independent_values_residues (w := w) (valuation_algebraMap_eq_one_of_isAffineModel hA) (overGround κ K (fun c hc => hA.le_toSubalgebra (hA.ground_subset c hc)))).1

theorem monomialValuesSpan_monomialCoords_of_algebraMap_mem_bot (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {K : IntermediateField k Ω} (C : ValuationChart w K) :
    MonomialValuesSpan w K C.x := by
  obtain ⟨κ, B, hB, -⟩ := C.exists_isAffineModel
  exact monomialValuesSpan_monomialCoords_of_bddValIndep C (bddValIndep_of_isAffineModel hk hB)

section
variable {R : Subalgebra k Ω} (hR : ∀ f ∈ R, w f ≤ 1) (hi : ∀ f ∈ R, w f = 1 → f⁻¹ ∈ R)

def IsResidueIntegral (w : Valuation Ω ℝ≥0) (R : Subalgebra k Ω) (g : Ω) : Prop :=
  w g ≤ 1 ∧ ∃ G : Polynomial Ω, G.Monic ∧ (∀ i, G.coeff i ∈ R) ∧ w (G.eval g) < 1

noncomputable abbrev valuationResidue (w : Valuation Ω ℝ≥0) := IsLocalRing.residue w.valuationSubring

theorem valuationResidue_eq_zero_iff (g : w.valuationSubring) : valuationResidue w g = 0 ↔ w (g : Ω) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]

noncomputable def residueSubfield (hR : ∀ f ∈ R, w f ≤ 1) (hi : ∀ f ∈ R, w f = 1 → f⁻¹ ∈ R) :
    Subfield (IsLocalRing.ResidueField w.valuationSubring) where
  carrier := {z | ∃ f, ∃ hf : f ∈ R, z = valuationResidue w ⟨f, hR f hf⟩}
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, mul_mem hf hg, by rw [← map_mul]; rfl⟩
  one_mem' := ⟨1, one_mem _, by rw [← map_one (valuationResidue w)]; rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, add_mem hf hg, by rw [← map_add]; rfl⟩
  zero_mem' := ⟨0, zero_mem _, by rw [← map_zero (valuationResidue w)]; rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, neg_mem hf, by rw [← map_neg]; rfl⟩
  inv_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    rcases (hR f hf).lt_or_eq with h | h
    · rw [(valuationResidue_eq_zero_iff ⟨f, hR f hf⟩).2 h, inv_zero]
      exact ⟨0, zero_mem _, by rw [← map_zero (valuationResidue w)]; rfl⟩
    · have h0 : f ≠ 0 := by rintro rfl; simp at h
      refine ⟨f⁻¹, hi f hf h, (eq_inv_of_mul_eq_one_left ?_).symm⟩
      rw [← map_mul, ← map_one (valuationResidue w)]
      congr 1
      exact Subtype.ext (inv_mul_cancel₀ h0)

theorem isResidueIntegral_iff_isIntegral_valuationResidue (g : Ω) (hg : w g ≤ 1) : IsResidueIntegral w R g ↔ IsIntegral (residueSubfield hR hi) (valuationResidue w ⟨g, hg⟩) := by
  let ι : R →+* w.valuationSubring := (R.val.toRingHom).codRestrict _ fun f => hR f f.2
  let φ : R →+* residueSubfield hR hi := ((valuationResidue w).comp ι).codRestrict _ fun f => ⟨f, f.2, rfl⟩
  have hφ : Function.Surjective φ := by rintro ⟨_, f, hf, rfl⟩; exact ⟨⟨f, hf⟩, rfl⟩
  have key : ∀ G : Polynomial R, (aeval (valuationResidue w ⟨g, hg⟩) (G.map φ) = 0 ↔ w ((G.map R.val.toRingHom).eval g) < 1) := by
    intro G
    have e1 : aeval (valuationResidue w ⟨g, hg⟩) (G.map φ) = valuationResidue w (G.eval₂ ι ⟨g, hg⟩) := by
      rw [aeval_def, eval₂_map, hom_eval₂]; rfl
    have e2 : ((G.eval₂ ι ⟨g, hg⟩ : w.valuationSubring) : Ω) = (G.map R.val.toRingHom).eval g := by
      rw [eval_map]
      exact (hom_eval₂ G ι w.valuationSubring.subtype ⟨g, hg⟩)
    rw [e1, valuationResidue_eq_zero_iff, e2]
  constructor
  · rintro ⟨-, G, hG, hc, h1⟩
    obtain ⟨G₀, hG₀, -, hm⟩ := lifts_and_degree_eq_and_monic (f := R.val.toRingHom)
      ((lifts_iff_coeff_lifts G).2 fun i => ⟨⟨_, hc i⟩, rfl⟩) hG
    exact ⟨G₀.map φ, hm.map φ, by rw [← aeval_def]; exact (key G₀).2 (by rwa [hG₀])⟩
  · rintro ⟨G, hG, h0⟩
    obtain ⟨G₀, hG₀, -, hm⟩ := lifts_and_degree_eq_and_monic (f := φ)
      ((lifts_iff_coeff_lifts G).2 fun i => hφ _) hG
    refine ⟨hg, G₀.map R.val.toRingHom, hm.map _, fun i => ?_, (key G₀).1 (by rw [hG₀, aeval_def]; exact h0)⟩
    rw [coeff_map]; exact (G₀.coeff i).2

include hR hi
theorem IsResidueIntegral.add {f g : Ω} (hf : IsResidueIntegral w R f) (hg : IsResidueIntegral w R g) : IsResidueIntegral w R (f + g) := by
  have h : w (f + g) ≤ 1 := (w.map_add _ _).trans (max_le hf.1 hg.1)
  have := ((isResidueIntegral_iff_isIntegral_valuationResidue hR hi f hf.1).1 hf).add ((isResidueIntegral_iff_isIntegral_valuationResidue hR hi g hg.1).1 hg)
  rw [← map_add] at this
  exact (isResidueIntegral_iff_isIntegral_valuationResidue hR hi _ h).2 this

theorem IsResidueIntegral.mul {f g : Ω} (hf : IsResidueIntegral w R f) (hg : IsResidueIntegral w R g) : IsResidueIntegral w R (f * g) := by
  have h : w (f * g) ≤ 1 := by rw [map_mul]; exact mul_le_one' hf.1 hg.1
  have := ((isResidueIntegral_iff_isIntegral_valuationResidue hR hi f hf.1).1 hf).mul ((isResidueIntegral_iff_isIntegral_valuationResidue hR hi g hg.1).1 hg)
  rw [← map_mul] at this
  exact (isResidueIntegral_iff_isIntegral_valuationResidue hR hi _ h).2 this

theorem IsResidueIntegral.of_pow {f : Ω} {n : ℕ} (hn : 0 < n) (hf : IsResidueIntegral w R (f ^ n)) : IsResidueIntegral w R f := by
  have h : w f ≤ 1 := by
    have := hf.1
    rw [map_pow] at this
    exact (pow_le_one_iff_of_nonneg zero_le hn.ne').1 this
  refine (isResidueIntegral_iff_isIntegral_valuationResidue hR hi _ h).2 (IsIntegral.of_pow hn ?_)
  rw [← map_pow]
  exact (isResidueIntegral_iff_isIntegral_valuationResidue hR hi _ hf.1).1 hf

theorem IsResidueIntegral.inv_of_eq_one {f : Ω} (hf : IsResidueIntegral w R f) (h1 : w f = 1) : IsResidueIntegral w R f⁻¹ := by
  have h : w f⁻¹ ≤ 1 := by rw [map_inv₀, h1, inv_one]
  have h0 : f ≠ 0 := by rintro rfl; simp at h1
  have e : valuationResidue w ⟨f⁻¹, h⟩ = (valuationResidue w ⟨f, hf.1⟩)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, ← map_one (valuationResidue w)]
    congr 1
    exact Subtype.ext (inv_mul_cancel₀ h0)
  refine (isResidueIntegral_iff_isIntegral_valuationResidue hR hi _ h).2 ?_
  rw [e]
  exact ((isResidueIntegral_iff_isIntegral_valuationResidue hR hi f hf.1).1 hf).isAlgebraic.inv.isIntegral

omit hi in
theorem IsResidueIntegral.of_mem {f : Ω} (hf : f ∈ R) : IsResidueIntegral w R f :=
  ⟨hR f hf, X - C f, monic_X_sub_C f, fun i => by
    rw [coeff_sub, coeff_X, coeff_C]
    exact sub_mem (by split_ifs; exacts [one_mem _, zero_mem _]) (by split_ifs; exacts [hf, zero_mem _]), by simp⟩

omit hR hi in
theorem IsResidueIntegral.of_lt_one {f : Ω} (hf : w f < 1) : IsResidueIntegral w R f :=
  ⟨hf.le, X, monic_X, fun i => by rw [coeff_X]; split_ifs; exacts [one_mem _, zero_mem _], by simpa using hf⟩

theorem IsResidueIntegral.sum {α : Type*} (s : Finset α) {F : α → Ω} (h : ∀ a ∈ s, IsResidueIntegral w R (F a)) : IsResidueIntegral w R (∑ a ∈ s, F a) :=
  Finset.sum_induction F (IsResidueIntegral w R) (fun _ _ => IsResidueIntegral.add hR hi) (IsResidueIntegral.of_lt_one (by simp)) h
end

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions

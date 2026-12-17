import Desingularization.SemistableReduction.LogChartAlgebra.RealValuation
namespace Desingularization.SemistableReduction.BirationalAlgebra.ValuativeCriterion
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses IsLocalRing Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_dvr_dominating_of_finset (R : Subring K) [IsLocalRing R] [IsNoetherianRing R] [IsFractionRing R K]
    (V₀ : ValuationSubring K) (h : R ≤ V₀.toSubring) (hl : ∀ x : R, x ∈ maximalIdeal R → V₀.valuation (x : K) < 1)
    (S : Finset K) (hS : ∀ t ∈ S, V₀.valuation t < 1) (t₀ : K) (ht₀ : t₀ ∈ S) (h0 : t₀ ≠ 0) :
    ∃ V : ValuationSubring K, IsDiscreteValuationRing V ∧ R ≤ V.toSubring ∧
      (∀ x : R, x ∈ maximalIdeal R → V.valuation (x : K) < 1) ∧ ∀ t ∈ S, V.valuation t < 1 := by
  classical
  have hR : GeneratesFractionField R := fun z => by
    obtain ⟨c, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    have : (d : K) ≠ 0 := fun e => nonZeroDivisors.ne_zero hd (Subtype.ext e)
    exact ⟨c, c.2, d, d.2, this, mul_div_cancel₀ _ this⟩
  obtain ⟨T, hT⟩ := IsNoetherian.noetherian (maximalIdeal R)
  obtain ⟨V, a1, a2, a3⟩ := exists_dvr_valuation_lt_one_of_finset R hR V₀ h (S ∪ T.image Subtype.val) (fun t ht => by
    simp only [Finset.mem_union, Finset.mem_image] at ht
    rcases ht with ht | ⟨t, ht, rfl⟩
    · exact hS t ht
    · exact hl t (hT ▸ subset_span ht)) t₀ (Finset.mem_union_left _ ht₀) h0
  refine ⟨V, a1, a2, fun x hx => ?_, fun t ht => a3 t (Finset.mem_union_left _ ht)⟩
  have : maximalIdeal R ≤ (maximalIdeal V).comap (Subring.inclusion a2) := by
    conv_lhs => rw [← hT]
    rw [span_le]
    intro t ht
    exact (V.valuation_lt_one_iff (Subring.inclusion a2 t)).2
      (a3 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)))
  exact (V.valuation_lt_one_iff (Subring.inclusion a2 x)).1 (this hx)

theorem isLocalRing_isNoetherianRing_of_isPoint {R : Subalgebra k K} (hR : IsPoint R) :
    IsLocalRing R.toSubring ∧ IsNoetherianRing R.toSubring ∧ IsFractionRing R.toSubring K ∧
      IsIntegrallyClosed R.toSubring := by
  obtain ⟨hL, -, -, hN, hF, hI, -⟩ := Localizations.isLocal_isNormal_essFiniteType_of_isPoint hR
  exact ⟨Localizations.isLocalSubalgebra_iff_isLocalRing.1 hL, hN, hF, hI⟩

theorem mem_maximalIdeal_of_not_isUnit {R : Subalgebra k K} (hL : IsLocalRing R.toSubring) {x : K} (hx : x ∈ R) (hu : ¬ Desingularization.LogRegularModels.IsUnitIn R x) :
    (⟨x, hx⟩ : R.toSubring) ∈ maximalIdeal R.toSubring := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  exact fun h => hu ((Localizations.isUnitIn_coe_iff_isUnit (⟨x, hx⟩ : R)).2 h)

theorem inv_not_mem_of_valuation_lt_one {V : ValuationSubring K} {x : K} (hx : x ≠ 0) (h : V.valuation x < 1) : x⁻¹ ∉ V := by
  intro hi
  have e : V.valuation x * V.valuation x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  exact (mul_lt_one_of_lt_of_le h ((V.valuation_le_one_iff _).2 hi)).ne e

theorem valuation_lt_one_of_inv_not_mem {V : ValuationSubring K} {x : K} (hx : x ∈ V) (h : x⁻¹ ∉ V) : V.valuation x < 1 := by
  refine lt_of_le_of_ne ((V.valuation_le_one_iff _).2 hx) fun e => h ?_
  rw [← V.valuation_le_one_iff, map_inv₀, e, inv_one]

theorem exists_dvr_dominating_excluding_of_not_mem {R : Subalgebra k K} (hR : IsPoint R) {f : K} (hf : f ∉ R) :
    ∃ V : ValuationSubring K, IsDiscreteValuationRing V ∧ (R : Set K) ⊆ V ∧
      (∀ x ∈ R, ¬ Desingularization.LogRegularModels.IsUnitIn R x → V.valuation x < 1) ∧ f ∉ V := by
  obtain ⟨h1, h2, h3, h4⟩ := isLocalRing_isNoetherianRing_of_isPoint hR
  obtain ⟨V, a1, a2, a3, a4⟩ := exists_dvr_dominating_not_mem R.toSubring f hf
  exact ⟨V, a1, fun x hx => a2 hx, fun x hx hu => a3 ⟨x, hx⟩ (mem_maximalIdeal_of_not_isUnit h1 hx hu), a4⟩

theorem v_lt_one_of_inv_not_mem {w : Desingularization.LogRegularModels.SeminormPoint k K} (hw : w.R = ⊤) {O : Set K} (hO : ∀ x, w.v x ≤ 1 ↔ x ∈ O) {x : K} (hx : x ≠ 0)
    (h : x⁻¹ ∉ O) : w.v x < 1 := by
  have h1 : w.v x * w.v x⁻¹ = 1 := by
    rw [← w.mul _ (mem_R_of_R_eq_top hw _) _ (mem_R_of_R_eq_top hw _), mul_inv_cancel₀ hx, w.one]
  have hgt : 1 < w.v x⁻¹ := lt_of_not_ge fun h' => h ((hO _).1 h')
  nlinarith [w.nonneg x, w.nonneg x⁻¹]

theorem exists_point_hasCenter_of_dominates {R : Subalgebra k K} (V : ValuationSubring K) [IsDiscreteValuationRing V] (hRV : (R : Set K) ⊆ V)
    (hdom : ∀ x ∈ R, ¬ Desingularization.LogRegularModels.IsUnitIn R x → V.valuation x < 1) :
    ∃ w : Desingularization.LogRegularModels.SeminormPoint k K, w.R = ⊤ ∧ w.HasCenter R ∧ ∀ x, w.v x ≤ 1 ↔ x ∈ V := by
  obtain ⟨w, hw, hv⟩ := exists_point_of_valuationSubring_dvr (k := k) V (fun c => hRV (R.algebraMap_mem c))
  exact ⟨w, hw, hasCenter_of_subset_of_inv_notMem hw hv hRV fun f hf hu h0 => inv_not_mem_of_valuation_lt_one h0 (hdom f hf hu), hv⟩

open Classical in
noncomputable def trivialPoint : Desingularization.LogRegularModels.SeminormPoint k K where
  R := ⊤
  v := fun x => if x = 0 then 0 else 1
  junk := fun _ hx => absurd Algebra.mem_top hx
  nonneg := fun x => by split_ifs <;> norm_num
  one := by simp
  mul := fun x _ y _ => by by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]
  add := fun x _ y _ => by
    by_cases hx : x = 0
    · subst hx; simp
    · simp only [hx, if_false]
      split_ifs <;> norm_num
  triv := fun c => by split_ifs <;> norm_num
  supp := fun x _ => by
    by_cases hx : x = 0
    · simp only [hx, if_true, true_iff]; exact fun h => h.2.1 rfl
    · simp only [hx, if_false, one_ne_zero, false_iff, not_not]; exact ⟨Algebra.mem_top, hx, Algebra.mem_top⟩

open Classical in
theorem trivialPoint_v_le_one (x : K) : (trivialPoint : Desingularization.LogRegularModels.SeminormPoint k K).v x ≤ 1 := by
  simp only [trivialPoint]; split_ifs <;> norm_num

theorem trivialPoint_ring_eq_top_and_hasCenter_top : (trivialPoint : Desingularization.LogRegularModels.SeminormPoint k K).R = ⊤ ∧ (trivialPoint : Desingularization.LogRegularModels.SeminormPoint k K).HasCenter ⊤ :=
  ⟨rfl, hasCenter_of_subset_of_inv_notMem (O := Set.univ) rfl (fun x => iff_of_true (trivialPoint_v_le_one x) trivial) (Set.subset_univ _)
    fun f _ hu h0 _ => hu ⟨Algebra.mem_top, h0, Algebra.mem_top⟩⟩

end Desingularization.SemistableReduction.BirationalAlgebra.ValuativeCriterion

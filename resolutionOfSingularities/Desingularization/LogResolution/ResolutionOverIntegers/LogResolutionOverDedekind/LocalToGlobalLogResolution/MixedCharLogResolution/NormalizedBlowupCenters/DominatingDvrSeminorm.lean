import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.DvrLocalSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ValuativeCriterion
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses IsLocalRing Submodule
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem exists_dvr_dominating_of_valuation_lt_one (R : Subring K) [IsLocalRing R] [IsNoetherianRing R] [IsFractionRing R K]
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

theorem isLocalRing_isNoetherianRing_isIntegrallyClosed [IsNoetherianRing k] {R : Subalgebra k K} (hR : IsChartPoint R) :
    IsLocalRing R.toSubring ∧ IsNoetherianRing R.toSubring ∧ IsFractionRing R.toSubring K ∧
      IsIntegrallyClosed R.toSubring := by
  obtain ⟨hL, -, -, hN, hF, hI, -⟩ := LocalSubalgebra.isLocalSubalgebra_and_isNoetherianRing_of_isChartPoint hR
  exact ⟨LocalSubalgebra.isLocalSubalgebra_iff_isLocalRing.1 hL, hN, hF, hI⟩

theorem mem_maximalIdeal_of_not_isUnitIn {R : Subalgebra k K} (hL : IsLocalRing R.toSubring) {x : K} (hx : x ∈ R) (hu : ¬ IsUnitIn R x) :
    (⟨x, hx⟩ : R.toSubring) ∈ maximalIdeal R.toSubring := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  exact fun h => hu ((LocalSubalgebra.isUnitIn_coe_iff (⟨x, hx⟩ : R)).2 h)

theorem inv_notMem_of_valuation_lt_one {V : ValuationSubring K} {x : K} (hx : x ≠ 0) (h : V.valuation x < 1) : x⁻¹ ∉ V := by
  intro hi
  have e : V.valuation x * V.valuation x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  exact (mul_lt_one_of_lt_of_le h ((V.valuation_le_one_iff _).2 hi)).ne e

theorem valuation_lt_one_of_inv_notMem {V : ValuationSubring K} {x : K} (hx : x ∈ V) (h : x⁻¹ ∉ V) : V.valuation x < 1 := by
  refine lt_of_le_of_ne ((V.valuation_le_one_iff _).2 hx) fun e => h ?_
  rw [← V.valuation_le_one_iff, map_inv₀, e, inv_one]

theorem exists_dvr_dominating_notMem [IsNoetherianRing k] {R : Subalgebra k K} (hR : IsChartPoint R) {f : K} (hf : f ∉ R) :
    ∃ V : ValuationSubring K, IsDiscreteValuationRing V ∧ (R : Set K) ⊆ V ∧
      (∀ x ∈ R, ¬ IsUnitIn R x → V.valuation x < 1) ∧ f ∉ V := by
  obtain ⟨h1, h2, h3, h4⟩ := isLocalRing_isNoetherianRing_isIntegrallyClosed hR
  obtain ⟨V, a1, a2, a3, a4⟩ := exists_dvr_dominating_not_mem R.toSubring f hf
  exact ⟨V, a1, fun x hx => a2 hx, fun x hx hu => a3 ⟨x, hx⟩ (mem_maximalIdeal_of_not_isUnitIn h1 hx hu), a4⟩

theorem toFun_lt_one_of_inv_notMem {w : LocalSeminorm k K} (hw : w.R = ⊤) {O : Set K} (hO : ∀ x, w.v x ≤ 1 ↔ x ∈ O) {x : K} (hx : x ≠ 0)
    (h : x⁻¹ ∉ O) : w.v x < 1 := by
  have h1 : w.v x * w.v x⁻¹ = 1 := by
    rw [← w.mul _ (mem_point_of_point_eq_top hw _) _ (mem_point_of_point_eq_top hw _), mul_inv_cancel₀ hx, w.one]
  have hgt : 1 < w.v x⁻¹ := lt_of_not_ge fun h' => h ((hO _).1 h')
  nlinarith [w.nonneg x, w.nonneg x⁻¹]

theorem exists_localSeminorm_isCentredAt_of_dominating {R : Subalgebra k K} (V : ValuationSubring K) [IsDiscreteValuationRing V] (hRV : (R : Set K) ⊆ V)
    (hdom : ∀ x ∈ R, ¬ IsUnitIn R x → V.valuation x < 1) :
    ∃ w : LocalSeminorm k K, w.R = ⊤ ∧ w.IsCentredAt R ∧ ∀ x, w.v x ≤ 1 ↔ x ∈ V := by
  obtain ⟨w, hw, hv⟩ := exists_localSeminorm_of_dvr_valuationSubring (k := k) V (fun c => hRV (R.algebraMap_mem c))
  exact ⟨w, hw, isCentredAt_of_subset hw hv hRV fun f hf hu h0 => inv_notMem_of_valuation_lt_one h0 (hdom f hf hu), hv⟩

open Classical in
noncomputable def trivialSeminorm : LocalSeminorm k K where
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
theorem trivialSeminorm_le_one (x : K) : (trivialSeminorm : LocalSeminorm k K).v x ≤ 1 := by
  simp only [trivialSeminorm]; split_ifs <;> norm_num

theorem trivialSeminorm_isCentredAt_top : (trivialSeminorm : LocalSeminorm k K).R = ⊤ ∧ (trivialSeminorm : LocalSeminorm k K).IsCentredAt ⊤ :=
  ⟨rfl, isCentredAt_of_subset (O := Set.univ) rfl (fun x => iff_of_true (trivialSeminorm_le_one x) trivial) (Set.subset_univ _)
    fun f _ hu h0 _ => hu ⟨Algebra.mem_top, h0, Algebra.mem_top⟩⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.ValuativeCriterion

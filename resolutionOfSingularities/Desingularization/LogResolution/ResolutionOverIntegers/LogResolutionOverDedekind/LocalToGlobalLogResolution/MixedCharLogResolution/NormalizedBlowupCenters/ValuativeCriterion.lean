import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.DominatingDvrSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.IntegralClosureAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses IsLocalRing Submodule
universe u

namespace ValuativeCriterion
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem exists_ne_zero_not_isUnitIn [IsNoetherianRing k] {R : Subalgebra k K} (hR : IsChartPoint R) (hne : R ≠ ⊤) : ∃ g ∈ R, g ≠ 0 ∧ ¬ IsUnitIn R g := by
  by_contra h
  push_neg at h
  apply hne
  rw [eq_top_iff]
  intro x _
  obtain ⟨-, -, hF, -⟩ := LocalSubalgebra.isLocalSubalgebra_and_isNoetherianRing_of_isChartPoint hR
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hF x
  rw [div_eq_mul_inv]; exact mul_mem ha (h b hb hb0).2.2

theorem exists_dvr_dominates [IsNoetherianRing k] {R : Subalgebra k K} (hR : IsChartPoint R) (hne : R ≠ ⊤) :
    ∃ O, IsValuationSubalgebra O ∧ IsDiscreteValuationRing O ∧ Dominates O R := by
  obtain ⟨g, hg, hg0, hgu⟩ := exists_ne_zero_not_isUnitIn hR hne
  have hf : g⁻¹ ∉ R := fun h => hgu ⟨hg, hg0, h⟩
  obtain ⟨V, h1, h2, h3, -⟩ := exists_dvr_dominating_notMem hR hf
  have hk : ∀ c : k, algebraMap k K c ∈ V := fun c => h2 (R.algebraMap_mem c)
  exact ⟨toSubalgebra V hk, isValuationSubalgebra_toSubalgebra V hk, toSubalgebra_isDiscreteValuationRing V hk, fun x hx => h2 hx,
    fun x hx => ⟨h2 hx.1, fun hu => inv_notMem_of_valuation_lt_one hu.2.1 (h3 x hx.1 hx.2) hu.2.2⟩⟩

theorem exists_localSeminorm_isCentredAt_of_dvr {O : Subalgebra k K} (hO : IsValuationSubalgebra O) (hD : IsDiscreteValuationRing O) :
    ∃ w : LocalSeminorm k K, w.R = ⊤ ∧ w.IsCentredAt O ∧ ∀ x, x ∈ O ↔ w.v x ≤ 1 := by
  obtain ⟨w, hw, hv⟩ := exists_localSeminorm_of_dvr_subalgebra O hO
  exact ⟨w, hw, isCentredAt_of_subset hw hv subset_rfl fun f hf hu h0 hi => hu ⟨hf, h0, hi⟩, fun x => (hv x).symm⟩

theorem exists_localSeminorm_isCentredAt [IsNoetherianRing k] {R : Subalgebra k K} (hR : IsChartPoint R) : ∃ w : LocalSeminorm k K, w.R = ⊤ ∧ w.IsCentredAt R := by
  by_cases hne : R = ⊤
  · subst hne; exact ⟨trivialSeminorm, trivialSeminorm_isCentredAt_top⟩
  · obtain ⟨O, hO, hD, hdom⟩ := exists_dvr_dominates hR hne
    obtain ⟨w, hw, hc, -⟩ := exists_localSeminorm_isCentredAt_of_dvr hO hD
    exact ⟨w, hw, isCentredAt_of_dominates hc hdom⟩

theorem mem_iff_forall_localSeminorm_le_one [IsNoetherianRing k] {R : Subalgebra k K} {f : K} (hR : IsChartPoint R) :
    f ∈ R ↔ ∀ w : LocalSeminorm k K, w.R = ⊤ → w.IsCentredAt R → w.v f ≤ 1 := by
  refine ⟨fun hf w _ hc => (hc.2 f hf).1, fun h => by_contra fun hf => ?_⟩
  obtain ⟨V, h1, h2, h3, h4⟩ := exists_dvr_dominating_notMem hR hf
  obtain ⟨w, hw, hc, hv⟩ := exists_localSeminorm_isCentredAt_of_dominating V h2 h3
  exact h4 ((hv f).1 (h w hw hc))

def toValuationSubring (O : Subalgebra k K) (hO : IsValuationSubalgebra O) : ValuationSubring K :=
  { O.toSubring with mem_or_inv_mem' := hO }

theorem valuation_lt_one_of_mem_nonUnitsIn {O : Subalgebra k K} (hO : IsValuationSubalgebra O) {x : K} (h : x ∈ nonUnitsIn O) :
    (toValuationSubring O hO).valuation x < 1 := by
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact zero_lt_one
  · exact valuation_lt_one_of_inv_notMem h.1 fun hi => h.2 ⟨h.1, hx, hi⟩

theorem toFun_pos_of_ne_zero {w : LocalSeminorm k K} (hw : w.R = ⊤) {x : K} (hx : x ≠ 0) : 0 < w.v x := by
  refine lt_of_le_of_ne (w.nonneg x) fun e => ?_
  have := (w.supp x (mem_point_of_point_eq_top hw x)).1 e.symm
  exact this ⟨mem_point_of_point_eq_top hw x, hx, mem_point_of_point_eq_top hw _⟩

theorem mem_idealIntegralClosure_iff_forall_localSeminorm [IsNoetherianRing k] (hB : SpecAxioms k) (hI : IntegralClosureAxioms k) {R : Subalgebra k K} {T : Set K} {f : K} (hR : IsChartPoint R)
    (hT : T.Finite) (hT0 : ∃ g ∈ T, g ≠ 0) :
    (f ∈ idealIntegralClosure R T ↔ ∀ w : LocalSeminorm k K, w.R = ⊤ → w.IsCentredAt R → ∃ g ∈ T, w.v f ≤ w.v g) := by
  classical
  obtain ⟨g1, hg1, hg10⟩ := hT0
  constructor
  · intro hf w hw hc
    obtain ⟨g₀, hg₀, hmax⟩ := hT.toFinset.exists_max_image w.v ⟨g1, hT.mem_toFinset.2 hg1⟩
    rw [Set.Finite.mem_toFinset] at hg₀
    exact ⟨g₀, hg₀, hI.norm hc (fun x _ => mem_point_of_point_eq_top hw x) (mem_point_of_point_eq_top hw f) hf (w.nonneg g₀)
      fun g hg => hmax g (hT.mem_toFinset.2 hg)⟩
  · intro h
    by_contra hf
    obtain ⟨hL, -⟩ := LocalSubalgebra.isLocalSubalgebra_and_isNoetherianRing_of_isChartPoint hR
    rw [hI.val_dom hL] at hf
    push_neg at hf
    obtain ⟨O, hO, hdom, hfO⟩ := hf
    obtain ⟨g0, hg0, hsp⟩ := (hB.val hO).2.2 T hT ⟨g1, hg1⟩
    have memsp : ∀ t ∈ T, ∃ o ∈ O, t = o * g0 := fun t ht => by
      have : t ∈ spanIn O {g0} := by rw [← hsp]; exact subset_span ht
      obtain ⟨o, ho⟩ := mem_span_singleton.1 this
      exact ⟨o, o.2, ho.symm⟩
    have hg00 : g0 ≠ 0 := by
      rintro rfl
      obtain ⟨o, -, e⟩ := memsp g1 hg1
      exact hg10 (by rw [e, mul_zero])
    have hf0 : f ≠ 0 := by
      rintro rfl; exact hfO (zero_mem (span O T))
    have hfg : f / g0 ∉ O := fun h => hfO (by
      rw [show (spanIn O T) = spanIn O {g0} from hsp]
      exact mem_span_singleton.2 ⟨⟨f / g0, h⟩, show f / g0 * g0 = f from div_mul_cancel₀ f hg00⟩)
    have hgf : g0 / f ∈ O := by
      rcases hO (f / g0) with h' | h'
      · exact absurd h' hfg
      · rwa [inv_div] at h'
    let V₀ := toValuationSubring O hO
    have hS : ∀ t ∈ hT.toFinset.image (· / f), V₀.valuation t < 1 := by
      intro t ht
      simp only [Finset.mem_image, Set.Finite.mem_toFinset] at ht
      obtain ⟨t, ht, rfl⟩ := ht
      obtain ⟨o, ho, rfl⟩ := memsp t ht
      rw [mul_div_assoc, map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right ((V₀.valuation_le_one_iff _).2 ho) zero_le
        (valuation_lt_one_of_inv_notMem hgf (by rw [inv_div]; exact hfg))
    obtain ⟨h1, h2, h3, h4⟩ := isLocalRing_isNoetherianRing_isIntegrallyClosed hR
    obtain ⟨V, a1, a2, a3, a4⟩ := exists_dvr_dominating_of_valuation_lt_one R.toSubring V₀ (fun x hx => hdom.1 hx)
      (fun x hx => valuation_lt_one_of_mem_nonUnitsIn hO (hdom.2 ⟨x.2, fun hu => (mem_maximalIdeal _).1 hx ((LocalSubalgebra.isUnitIn_coe_iff (⟨x, x.2⟩ : R)).1 hu)⟩))
      (hT.toFinset.image (· / f)) hS (g0 / f) (Finset.mem_image.2 ⟨g0, hT.mem_toFinset.2 hg0, rfl⟩)
      (div_ne_zero hg00 hf0)
    obtain ⟨w, hw, hc, hv⟩ := exists_localSeminorm_isCentredAt_of_dominating (R := R) V (fun x hx => a2 hx)
      (fun x hx hu => a3 ⟨x, hx⟩ (mem_maximalIdeal_of_not_isUnitIn h1 hx hu))
    obtain ⟨g, hg, hle⟩ := h w hw hc
    have hlt : w.v (g / f) * w.v f < w.v f := by
      by_cases hg0' : g = 0
      · rw [hg0', zero_div, (w.supp 0 (mem_point_of_point_eq_top hw 0)).2 (fun h => h.2.1 rfl), zero_mul]; exact toFun_pos_of_ne_zero hw hf0
      · have := toFun_lt_one_of_inv_notMem hw hv (div_ne_zero hg0' hf0)
          (inv_notMem_of_valuation_lt_one (div_ne_zero hg0' hf0) (a4 _ (Finset.mem_image.2 ⟨g, hT.mem_toFinset.2 hg, rfl⟩)))
        nlinarith [toFun_pos_of_ne_zero hw hf0]
    rw [← w.mul _ (mem_point_of_point_eq_top hw _) _ (mem_point_of_point_eq_top hw _), div_mul_cancel₀ g hf0] at hlt
    linarith

end ValuativeCriterion

theorem valuativeCriterion (k : Type u) [CommRing k] [IsNoetherianRing k] (hB : SpecAxioms k) (hI : IntegralClosureAxioms k) : ValuativeCriterion k where
  dvr := fun hR hne => ValuativeCriterion.exists_dvr_dominates hR hne
  ofDvr := fun hO hD => ValuativeCriterion.exists_localSeminorm_isCentredAt_of_dvr hO hD
  ex := fun hR => ValuativeCriterion.exists_localSeminorm_isCentredAt hR
  test := fun hR hT hT0 => ValuativeCriterion.mem_idealIntegralClosure_iff_forall_localSeminorm hB hI hR hT hT0
  mem := fun hR => ValuativeCriterion.mem_iff_forall_localSeminorm_le_one hR

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses

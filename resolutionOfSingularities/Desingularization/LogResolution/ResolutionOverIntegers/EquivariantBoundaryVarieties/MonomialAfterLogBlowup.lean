import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SpanInAndPointValues
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
namespace PrincipalIdealNorm
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

lemma idealNorm_eq_toFun_and_le (hp : ValuativePointProperties k) {W A : PointSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K} (hW : IsNormalVariety W)
    (hA : A ⊆ W) (hR : R ∈ A) {w : LocalSeminorm k K} (hc : w.IsCentredAt R) {T : Set K} (hT : T.Finite)
    (hTn : T.Nonempty) (hTR : T ⊆ R) (hJ : J R = spanIn R T) :
    (∃ g ∈ T, idealNorm A J w = w.v g) ∧ ∀ f ∈ J R, w.v f ≤ idealNorm A J w := by
  rw [hp.norm_res hW hA ⟨R, hR, hc⟩]
  exact hp.norm hW (hA hR) hc hT hTn hTR hJ

end PrincipalIdealNorm

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PrincipalIdealNorm in
theorem principalOfNormPowEqMonomial {k : Type u} [CommRing k] (hm : ModelProperties k) (hv : ValuativeCriterion k) (hp : ValuativePointProperties k) (hi : IdealSheafProperties k)
    (hV : VarietyProperties k) : PrincipalOfNormPowEqMonomial k := by
  intro K _ _ _ j F W A J R m D hW hA hR hJ _hcos hmR hm0 hD hnorm
  have hWv : IsNormalVariety W := (hm.var hW).1
  have hRW : R ∈ W := hA.1 hR
  have hPR : IsChartPoint R := isChartPoint_of_mem hV hWv hRW
  have hAA : IsOpenSubspace A A := ⟨subset_rfl, fun R' hR' => hA.2 R' hR'⟩
  obtain ⟨hJR, hJspan, T0, hT0fin, ⟨f0, hf0T, hf0⟩, hT0⟩ := hi.at_pt hAA hJ hR
  have hT0R : T0 ⊆ R := fun x hx => hJR (hT0 ▸ subset_spanIn T0 hx)
  have hT0n : T0.Nonempty := ⟨f0, hf0T⟩
  have hN : ∀ w : LocalSeminorm k K, w.R = ⊤ → w.IsCentredAt R → ∀ f ∈ J R, w.v f ^ D ≤ w.v m := by
    intro w hw hc f hf
    have ht : w ∈ F.tube {R} := mem_tube_of_point_eq_top hm hW hRW hw hc (Set.mem_singleton R)
    rw [← hnorm w ht]
    exact pow_le_pow_left₀ (w.nonneg f) ((idealNorm_eq_toFun_and_le hp hWv hA.1 hR hc hT0fin hT0n hT0R hT0).2 f hf) D
  have hB : ∀ g ∈ J R, g ^ D / m ∈ R := by
    intro g hg
    rw [hv.mem hPR]
    intro w hw hc
    have hmp := toFun_pos w hw hm0
    rw [toFun_div w hw _ hm0, toFun_pow w hw, div_le_one hmp]
    exact hN w hw hc g hg
  refine ⟨?_, ?_⟩
  · intro T hT hJT
    by_contra hno'
    have hno : ∀ g ∈ T, ¬ IsUnitIn R (g ^ D / m) := fun g hg h => hno' ⟨g, hg, h⟩
    have hTJ : T ⊆ J R := fun x hx => hJT ▸ subset_spanIn T hx
    have hTR : T ⊆ R := hTJ.trans hJR
    have hTn : T.Nonempty := by
      rcases Set.eq_empty_or_nonempty T with he | he
      · exfalso
        have hf0J : f0 ∈ J R := hT0 ▸ subset_spanIn T0 hf0T
        rw [hJT, he, spanIn_empty] at hf0J
        exact hf0 hf0J
      · exact he
    obtain ⟨w, hw, hc⟩ := hv.ex hPR
    have ht : w ∈ F.tube {R} := mem_tube_of_point_eq_top hm hW hRW hw hc (Set.mem_singleton R)
    obtain ⟨g, hgT, hg⟩ := (idealNorm_eq_toFun_and_le hp hWv hA.1 hR hc hT hTn hTR hJT).1
    have h1 : w.v g ^ D = w.v m := by rw [← hg]; exact hnorm w ht
    have hgm : g ^ D / m ∈ R := hB g (hTJ hgT)
    have h2 : w.v (g ^ D / m) < 1 := ((hc.2 _ hgm).2).2 (hno g hgT)
    rw [toFun_div w hw _ hm0, toFun_pow w hw, h1, div_self (toFun_ne_zero w hw hm0)] at h2
    exact lt_irrefl _ h2
  · intro g hg hu
    have hg0 : g ≠ 0 := by
      rintro rfl
      apply hu.2.1
      rw [zero_pow (Nat.pos_iff_ne_zero.mp hD), zero_div]
    have hgv : ∀ w : LocalSeminorm k K, w.R = ⊤ → w.IsCentredAt R → w.v g ^ D = w.v m := by
      intro w hw hc
      have h1 : w.v (g ^ D / m) = 1 := by
        obtain ⟨hle, hlt⟩ := hc.2 _ hu.1
        exact le_antisymm hle (not_lt.mp fun h => hlt.mp h hu)
      rw [toFun_div w hw _ hm0, toFun_pow w hw, div_eq_one_iff_eq (toFun_ne_zero w hw hm0)] at h1
      exact h1
    apply Set.Subset.antisymm
    · intro h hh
      rw [mem_spanIn_singleton]
      refine ⟨h / g, ?_, (div_mul_cancel₀ h hg0).symm⟩
      rw [hv.mem hPR]
      intro w hw hc
      rw [toFun_div w hw _ hg0, div_le_one (toFun_pos w hw hg0)]
      have h3 := hN w hw hc h hh
      rw [← hgv w hw hc] at h3
      exact (pow_le_pow_iff_left₀ (w.nonneg h) (w.nonneg g) (Nat.pos_iff_ne_zero.mp hD)).mp h3
    · rw [← hJspan]
      exact spanIn_mono (Set.singleton_subset_iff.mpr hg)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

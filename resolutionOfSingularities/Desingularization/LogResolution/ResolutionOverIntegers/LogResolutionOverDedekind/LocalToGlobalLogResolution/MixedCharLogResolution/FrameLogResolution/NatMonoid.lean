import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DVRPointCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents

def natMonoid : AddSubmonoid (Fin 1 → ℤ) where
  carrier := {a | 0 ≤ a 0}
  add_mem' {a b} ha hb := by simp only [Set.mem_setOf_eq, Pi.add_apply] at *; omega
  zero_mem' := by simp

theorem mem_natMonoid_iff {a : Fin 1 → ℤ} : a ∈ natMonoid ↔ 0 ≤ a 0 := Iff.rfl

theorem eq_apply_zero_smul_one (a : Fin 1 → ℤ) : a = a 0 • (fun _ => (1 : ℤ)) := by
  funext i
  rw [Fin.fin_one_eq_zero i]
  simp

theorem dvrPointIsLogRegular (k : Type u) [CommRing k] : DVRPointIsLogRegular k := by
  intro K _ _ _ π ξ g _ hgξ hg0 hgu hall hrad
  haveI := isDiscreteValuationRing_of_exists_isUnitIn_div_pow hgξ hg0 hgu hall
  let e : Fin 1 → Kˣ := fun _ => Units.mk0 g hg0
  have hprod : ∀ a : Fin 1 → ℤ, ((∏ i, e i ^ a i : Kˣ) : K) = g ^ (a 0) := by
    intro a
    simp [e, Fin.prod_univ_one]
  have hone : (fun _ => (1 : ℤ)) ∈ natMonoid := by
    rw [mem_natMonoid_iff]
    norm_num
  have hspan : spanIn ξ {g} ⊆ nonUnitsIn ξ := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := LocalToricChart.mem_spanIn_singleton.1 hx
    exact ⟨ξ.mul_mem hw hgξ, fun h => hgu (LocalToricChart.isUnitIn_right_of_isUnitIn_mul hw hgξ h)⟩
  have hmono : nonUnitMonomialIdeal ξ e natMonoid = IsLocalRing.maximalIdeal ξ := by
    apply le_antisymm
    · unfold nonUnitMonomialIdeal
      rw [Ideal.span_le]
      rintro x ⟨a, ha, ha0, hx⟩
      rw [hprod] at hx
      have h1 : 1 ≤ a 0 := by
        rcases (mem_natMonoid_iff.1 ha).eq_or_lt with h | h
        · exact absurd (by rw [eq_apply_zero_smul_one a, ← h, zero_smul]) ha0
        · omega
      rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        ← LocalToricChart.isUnitIn_coe_iff, hx]
      intro hu
      apply hgu
      have hsplit : g ^ a 0 = g ^ (a 0 - 1) * g := by
        rw [← zpow_add_one₀ hg0, sub_add_cancel]
      rw [hsplit] at hu
      exact LocalToricChart.isUnitIn_right_of_isUnitIn_mul (zpow_mem_of_nonneg hgξ (by omega)) hgξ hu
    · intro x hx
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← LocalToricChart.isUnitIn_coe_iff] at hx
      obtain ⟨w, hw, hxw⟩ :=
        LocalToricChart.mem_spanIn_singleton.1 (mem_spanIn_singleton_of_mem_nonUnitsIn hgξ hg0 hgu hall ⟨x.2, hx⟩)
      have hxe : x = ⟨w, hw⟩ * ⟨g, hgξ⟩ := Subtype.ext hxw
      rw [hxe]
      refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨fun _ => 1, hone, ?_, ?_⟩)
      · intro h
        have h0 := congrFun h 0
        norm_num at h0
      · rw [hprod]
        simp
  refine ⟨LogCoordinates.mk 1 0 e natMonoid Fin.elim0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · let s : Set (Fin 1 → ℤ) := {fun _ => 1}
    refine (AddSubmonoid.fg_iff natMonoid).2 ⟨s, le_antisymm ?_ ?_, Set.finite_singleton _⟩
    · rw [AddSubmonoid.closure_le]
      exact Set.singleton_subset_iff.mpr hone
    · intro a ha
      rw [eq_apply_zero_smul_one a, ← Int.toNat_of_nonneg (mem_natMonoid_iff.1 ha), natCast_zsmul]
      exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_singleton _)) _
  · intro a n hn h
    rw [mem_natMonoid_iff] at h ⊢
    simp only [Pi.smul_apply, nsmul_eq_mul] at h
    exact (mul_nonneg_iff_of_pos_left (by exact_mod_cast hn)).1 h
  · rw [eq_top_iff]
    intro a _
    rw [eq_apply_zero_smul_one a]
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure hone) _
  · intro a ha
    rw [hprod]
    exact zpow_mem_of_nonneg hgξ (mem_natMonoid_iff.1 ha)
  · intro i
    exact i.elim0
  · apply Set.Subset.antisymm
    · intro f hf
      have hs := mem_spanIn_singleton_of_mem_nonUnitsIn hgξ hg0 hgu hall hf
      unfold spanIn at hs ⊢
      refine Submodule.span_mono ?_ hs
      rintro _ rfl
      refine Or.inl ⟨fun _ => 1, hone, ?_, ?_⟩
      · intro h
        have h0 := congrFun h 0
        norm_num at h0
      · rw [hprod]
        simp
    · refine le_trans ?_ hspan
      unfold spanIn
      refine SetLike.coe_subset_coe.2 (Submodule.span_le.2 ?_)
      rintro f (⟨a, ha, ha0, rfl⟩ | ⟨i, _⟩)
      · rw [hprod]
        have h1 : 1 ≤ a 0 := by
          rcases (mem_natMonoid_iff.1 ha).eq_or_lt with h | h
          · exact absurd (by rw [eq_apply_zero_smul_one a, ← h, zero_smul]) ha0
          · omega
        refine LocalToricChart.mem_spanIn_singleton.2
          ⟨g ^ (a 0 - 1), zpow_mem_of_nonneg hgξ (by omega), ?_⟩
        rw [← zpow_add_one₀ hg0, sub_add_cancel]
      · exact i.elim0
  · rw [hmono, ringKrullDim_eq_zero_of_isField
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1
        (IsLocalRing.maximalIdeal.isMaximal ξ))]
    rfl
  · rw [IsDiscreteValuationRing.ringKrullDim_eq_one]
    rfl
  · intro m hm hm0 _
    obtain ⟨n, hn⟩ := hall m hm0
    refine ⟨fun _ => n, nonneg_of_isUnitIn_div_zpow hgξ hgu hm hn, m / g ^ n, hn, ?_⟩
    rw [hprod]
    field_simp
  · intro a _ b _ u hu h
    rw [hprod, hprod] at h
    have hu' : IsUnitIn ξ (g ^ (a 0 - b 0)) := by
      rw [zpow_sub₀ hg0, h, mul_div_assoc, div_self (zpow_ne_zero _ hg0), mul_one]
      exact hu
    have hz := LocalToricChart.eq_zero_of_isUnitIn_zpow hgξ hgu hu'
    rw [eq_apply_zero_smul_one a, eq_apply_zero_smul_one b]
    congr 1
    omega
  · refine ⟨fun _ => 1, hone, fun a ha => ⟨(a 0).toNat, ?_⟩, ?_⟩
    · rw [mem_natMonoid_iff]
      simp [Int.toNat_of_nonneg (mem_natMonoid_iff.1 ha)]
    · rw [hprod]
      simpa using hrad

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents

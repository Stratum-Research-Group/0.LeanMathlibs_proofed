import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BumpFunctions
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableNorm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialAfterLogBlowup
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BumpFunction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PrincipalIdealNorm
universe u

theorem toFun_pow {k K : Type u} [CommRing k] [Field K] [Algebra k K] (w : LocalSeminorm k K) {x : K} (hx : x ∈ w.R) :
    ∀ n : ℕ, w.v (x ^ n) = w.v x ^ n
  | 0 => by simp [w.one]
  | n + 1 => by rw [pow_succ, w.mul _ (pow_mem hx n) _ hx, toFun_pow w hx n, pow_succ]

theorem idealNorm_pos_of_mem_tube {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ} (hV : VarietyProperties k)
    (hM : ModelProperties k) {F : EquivariantBoundaryVariety k K j} {A : IdealSheaf k K} (hA : F.IsAdmissibleIdeal F.X A) {x : LocalSeminorm k K} (hx : x ∈ F.tube F.X) :
    0 < idealNorm F.X A x :=
  hM.pos (hM.self F).1 (CoherentIdeal.isOpenSubspace_self hV F.var) hA.1 hA.2.2 hx

variable (k : Type u) [CommRing k]

theorem isPrincipalOfNormPowBoundedByMonomial_of_valuativeCriterion (hm : ModelProperties k) (hv : ValuativeCriterion k) (hp : ValuativePointProperties k) (hi : IdealSheafProperties k) (hV : VarietyProperties k) : IsPrincipalOfNormPowBoundedByMonomial k := by
  intro K _ _ _ j F W ξ J m e hW hξ hJ hmono he hle ⟨w0, hw0, heq⟩
  have hWv : IsNormalVariety W := (hm.var hW).1
  have hOv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver W F.X := (hm.var hW).2.2.1.1
  have hPt : IsChartPoint ξ := isChartPoint_of_mem hV hWv hξ
  have hWW : IsOpenSubspace W W := isOpenSubspace_self hV hWv
  have hJ' : IsCoherentIdeal W (pullback F.X J) := (hm.pullbackIdealQuasiCoherent K j F W W J hW hWW hJ).1
  have hm0 : m ≠ 0 := hmono.2.1
  obtain ⟨R0, hR0, hc0⟩ := hw0.1.2.2
  rw [Set.mem_singleton_iff] at hR0; subst hR0
  have hpull : ∀ w : LocalSeminorm k K, w.IsCentredAt R0 → idealNorm W (pullback F.X J) w = idealNorm F.X J w := fun w hc =>
    hp.norm_pull F.var hWv hOv hJ.1 ⟨R0, hξ, hc⟩
  have hπW : IsCoherentIdeal W (pullback F.X F.π) := (hm.var hW).2.2.2.1.1
  have hz : ∀ w : LocalSeminorm k K, w.R = ⊤ → w.IsCentredAt R0 → w ∈ boundaryTube F {R0} := by
    intro w hw hc
    refine ⟨mem_tube_of_point_eq_top hm hW hξ hw hc (Set.mem_singleton R0), ?_⟩
    have e1 := hp.norm_pull F.var hWv hOv F.idl ⟨R0, hξ, hc⟩
    have e0 := hp.norm_pull F.var hWv hOv F.idl ⟨R0, hξ, hc0⟩
    have o1 := hp.norm_ops hWv hπW hπW ⟨R0, hξ, hc⟩
    have o0 := hp.norm_ops hWv hπW hπW ⟨R0, hξ, hc0⟩
    have h0 : idealNorm W (pullback F.X F.π) w0 ≠ 1 := by rw [e0]; exact hw0.2.ne
    have hn1 : (1 : K) ∉ pullback F.X F.π R0 := fun h => h0 ((o0.2.2.2.2.2.2 R0 hξ hc0).mpr h)
    rw [← e1]
    exact lt_of_le_of_ne o1.2.2.2.2.2.1 fun h => hn1 ((o1.2.2.2.2.2.2 R0 hξ hc).mp h)
  obtain ⟨hJR, hJspan, T0, hT0fin, ⟨f0, hf0T, hf0⟩, hT0⟩ := hi.at_pt hWW hJ' hξ
  have hT0R : T0 ⊆ R0 := fun x hx => hJR (hT0 ▸ subset_spanIn T0 hx)
  have hT0n : T0.Nonempty := ⟨f0, hf0T⟩
  have hN : ∀ w : LocalSeminorm k K, w.R = ⊤ → w.IsCentredAt R0 → ∀ f ∈ pullback F.X J R0, w.v f ^ e ≤ w.v m := by
    intro w hw hc f hf
    refine (pow_le_pow_left₀ (w.nonneg f) ?_ e).trans (hle w (hz w hw hc))
    rw [← hpull w hc]
    exact (idealNorm_eq_toFun_and_le hp hWv subset_rfl hξ hc hT0fin hT0n hT0R hT0).2 f hf
  have hB : ∀ g ∈ pullback F.X J R0, g ^ e / m ∈ R0 := by
    intro g hg
    rw [hv.mem hPt]
    intro w hw hc
    rw [toFun_div w hw _ hm0, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PrincipalIdealNorm.toFun_pow w hw, div_le_one (toFun_pos w hw hm0)]
    exact hN w hw hc g hg
  obtain ⟨g, hgT, hg⟩ := (idealNorm_eq_toFun_and_le hp hWv subset_rfl hξ hc0 hT0fin hT0n hT0R hT0).1
  have hgJ : g ∈ pullback F.X J R0 := hT0 ▸ subset_spanIn T0 hgT
  have hgR : g ∈ R0 := hJR hgJ
  have hgm := hB g hgJ
  have hw0X : w0 ∈ F.tube F.X := by
    rw [← (hm.var hW).2.2.2.2.1]; exact ⟨hw0.1.1, hw0.1.2.1, R0, hξ, hc0⟩
  have hpos : 0 < idealNorm F.X J w0 := idealNorm_pos_of_mem_tube hV hm hJ hw0X
  have hvg : w0.v g ^ e = w0.v m := by rw [← hg, hpull w0 hc0]; exact heq
  have hu : IsUnitIn R0 (g ^ e / m) := by
    by_contra hnu
    have hlt := ((hc0.2 _ hgm).2).mpr hnu
    have hmul := w0.mul _ (hc0.1 hgm) m (hc0.1 hmono.1)
    rw [div_mul_cancel₀ _ hm0, toFun_pow w0 (hc0.1 hgR), hvg] at hmul
    have hmpos : 0 < w0.v m := by rw [← heq]; exact pow_pos hpos e
    nlinarith [w0.nonneg (g ^ e / m)]
  have hg0 : g ≠ 0 := by
    rintro rfl
    apply hu.2.1
    rw [zero_pow he.ne', zero_div]
  have hgv : ∀ w : LocalSeminorm k K, w.R = ⊤ → w.IsCentredAt R0 → w.v g ^ e = w.v m := by
    intro w hw hc
    have h1 : w.v (g ^ e / m) = 1 := by
      obtain ⟨hle', hlt⟩ := hc.2 _ hu.1
      exact le_antisymm hle' (not_lt.mp fun h => hlt.mp h hu)
    rw [toFun_div w hw _ hm0, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PrincipalIdealNorm.toFun_pow w hw, div_eq_one_iff_eq (toFun_ne_zero w hw hm0)] at h1
    exact h1
  refine ⟨g, Set.Subset.antisymm ?_ ?_⟩
  · intro h hh
    rw [mem_spanIn_singleton]
    refine ⟨h / g, ?_, (div_mul_cancel₀ h hg0).symm⟩
    rw [hv.mem hPt]
    intro w hw hc
    rw [toFun_div w hw _ hg0, div_le_one (toFun_pos w hw hg0)]
    have h3 := hN w hw hc h hh
    rw [← hgv w hw hc] at h3
    exact (pow_le_pow_iff_left₀ (w.nonneg h) (w.nonneg g) he.ne').mp h3
  · rw [← hJspan]
    exact spanIn_mono (Set.singleton_subset_iff.mpr hgJ)

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BumpFunction

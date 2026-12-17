import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltNormTeichmullerSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DistinguishedPowerSeries end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DistinguishedPowerSeries
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistinguishedPowerSeriesSpans
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal Polynomial

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistinguishedPowerSeriesSpans.teichmuller_mem_nonZeroDivisors_quotient (V : PerfectCompleteValuation p O) {n : ℕ} (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O))
    (hπ : V.v π₀ < 1) {a : O} (ha : a ≠ 0) :
    Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h})
        (algebraMap (WittVector p O) _ (WittVector.teichmuller p a)) ∈
      nonZeroDivisors (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries π₀ h}) := by
  have H : ∀ x, Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h})
      (algebraMap (WittVector p O) _ (WittVector.teichmuller p a)) * x = 0 → x = 0 := by
    intro x hx
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_of_teichmuller_mul_mem_span V π₀ h hπ ha x hx)
  exact mem_nonZeroDivisors_iff.mpr ⟨H, fun x hx => H x (by rw [mul_comm]; exact hx)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistinguishedPowerSeriesSpans.exists_ringHom_comp_eq_of_injective {S T G : Type*} [CommRing S] [CommRing T] [CommRing G] (θ : S →+* T) (β : G →+* T)
    (hβ : Function.Injective β) (hθ : ∀ s, θ s ∈ β.range) :
    ∃ κ : S →+* G, ∀ s, β (κ s) = θ s := by
  classical
  refine ⟨(RingEquiv.ofLeftInverse (Function.leftInverse_invFun hβ)).symm.toRingHom.comp
    (θ.codRestrict β.range hθ), fun s => ?_⟩
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, RingEquiv.ofLeftInverse_symm_apply, RingHom.codRestrict_apply]
  exact Function.invFun_eq (hθ s)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistinguishedPowerSeriesSpans.mem_range_of_isIntegral_localization (V : PerfectCompleteValuation p O) {n : ℕ} (π₀ : O) (h : MvPowerSeries (Fin n) (WittVector p O))
    (hπ : V.v π₀ < 1) {a : O} (ha : a ≠ 0)
    (z : Localization.Away (Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h})
      (algebraMap (WittVector p O) _ (WittVector.teichmuller p a))))
    (hz : IsIntegral (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries π₀ h}) z) :
    z ∈ (algebraMap (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries π₀ h}) _).range := by
  obtain ⟨⟨g, ⟨s, hs⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers
    (Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h}) (algebraMap (WittVector p O)
      (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p a)))) z
  have hinj : Function.Injective (algebraMap
      (MvPowerSeries (Fin n) (WittVector p O) ⧸ (Ideal.span {distinguishedPowerSeries π₀ h}))
      (Localization.Away (Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h}) (algebraMap (WittVector p O)
        (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p a))))) :=
    IsLocalization.injective _ (Submonoid.powers_le.mpr (teichmuller_mem_nonZeroDivisors_quotient V π₀ h hπ ha))
  obtain ⟨k, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp hs
  obtain ⟨P, hPm, hPe⟩ := hz
  have h1 := scaleRoots_eval₂_eq_zero (algebraMap
      (MvPowerSeries (Fin n) (WittVector p O) ⧸ (Ideal.span {distinguishedPowerSeries π₀ h}))
      (Localization.Away (Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h}) (algebraMap (WittVector p O)
        (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p a)))))
    (s := (Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h}) (algebraMap (WittVector p O)
      (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p a))) ^ k) hPe
  rw [mul_comm, IsLocalization.mk'_spec, eval₂_at_apply, ← map_zero (algebraMap
      (MvPowerSeries (Fin n) (WittVector p O) ⧸ (Ideal.span {distinguishedPowerSeries π₀ h}))
      (Localization.Away (Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h}) (algebraMap (WittVector p O)
        (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p a)))))] at h1
  have h2 := hinj h1
  rw [eval_eq_sum_range' (n := P.natDegree + 1) (by rw [natDegree_scaleRoots]; omega)] at h2
  simp only [coeff_scaleRoots] at h2
  obtain ⟨c, hc⟩ : ∃ c : ℕ → MvPowerSeries (Fin n) (WittVector p O),
      ∀ j, Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h}) (c j) = P.coeff j :=
    ⟨fun j => Function.surjInv Ideal.Quotient.mk_surjective (P.coeff j),
      fun j => Function.surjInv_eq _ _⟩
  obtain ⟨g', hg'⟩ := Ideal.Quotient.mk_surjective g
  have hd : c P.natDegree - 1 ∈ (Ideal.span {distinguishedPowerSeries π₀ h}) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hc, hPm.coeff_natDegree, map_one, sub_self]
  have hrel : ∑ j ∈ Finset.range (P.natDegree + 1),
      c j * (algebraMap (WittVector p O) _ (WittVector.teichmuller p a) ^ k) ^ (P.natDegree - j)
        * g' ^ j ∈ (Ideal.span {distinguishedPowerSeries π₀ h}) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
    simp only [map_mul, map_pow, hc, hg']
    exact h2
  obtain ⟨y, t, e⟩ := Ideal.mem_span_pair.mp (mem_span_teichmuller_pow_of_integral_relation V π₀ h hπ ha k P.natDegree c g' hd hrel)
  have hg : g = (Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h}) (algebraMap (WittVector p O)
      (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p a))) ^ k *
        Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h}) y := by
    rw [← hg', ← e, map_add, map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton_self (distinguishedPowerSeries π₀ h)), mul_zero, add_zero,
      map_pow (WittVector.teichmuller p : O →* WittVector p O) a k, map_pow,
      map_pow, mul_comm]
  refine ⟨Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h}) y, ?_⟩
  rw [IsLocalization.eq_mk'_iff_mul_eq, hg, mul_comm ((Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h})
    (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
      (WittVector.teichmuller p a))) ^ k), map_mul]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistinguishedPowerSeriesSpans

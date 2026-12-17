import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupTowerProperness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.WeightSpanOfCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.LocalPrincipality
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.ColoredRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.GeneratorUnits
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.zpow_mem_grade {S : Type*} [CommRing S] (𝒜 : ℤ → AddSubgroup S) [SetLike.GradedMonoid 𝒜] (u : Sˣ) {m : ℤ}
    (hu : (u : S) ∈ 𝒜 m) (hu' : ((u⁻¹ : Sˣ) : S) ∈ 𝒜 (-m)) : ∀ d : ℤ, ((u ^ d : Sˣ) : S) ∈ 𝒜 (m * d)
  | Int.ofNat n => by
    have h := SetLike.pow_mem_graded n hu
    rw [nsmul_eq_mul] at h
    simp only [Int.ofNat_eq_coe, zpow_natCast, Units.val_pow_eq_pow_val]
    convert h using 2
    ring
  | Int.negSucc n => by
    have h := SetLike.pow_mem_graded (n + 1) hu'
    rw [nsmul_eq_mul] at h
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    convert h using 2
    rw [Int.negSucc_eq]
    push_cast
    ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.exists_generator_unit_at {Y : Scheme.{u}} (W : Y.affineOpens) {x : Y} (hx : x ∈ W.1) (G : Set Γ(Y, W.1))
    {k : Γ(Y, W.1)} (hk : k ∈ nonZeroDivisors Γ(Y, W.1)) (hspan : Ideal.span G = Ideal.span {k}) :
    ∃ g ∈ G, ∃ c : Γ(Y, W.1), g = c * k ∧ x ∈ Y.basicOpen c := by
  classical
  have hkG : k ∈ Submodule.span Γ(Y, W.1) G := by
    show k ∈ Ideal.span G
    rw [hspan]
    exact Ideal.mem_span_singleton_self k
  obtain ⟨n, a, g, hsum⟩ := Submodule.mem_span_set'.mp hkG
  have hc : ∀ i, ∃ c : Γ(Y, W.1), (g i : Γ(Y, W.1)) = c * k := fun i => by
    have hmem : (g i : Γ(Y, W.1)) ∈ Ideal.span {k} := hspan ▸ Ideal.subset_span (g i).2
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
    exact ⟨c, hc.symm⟩
  choose c hc using hc
  have h1 : k * (∑ i, a i * c i) = k * 1 := by
    conv_rhs => rw [mul_one, ← hsum]
    simp only [smul_eq_mul, hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i, a i * c i = 1 := (mul_cancel_left_mem_nonZeroDivisors hk).mp h1
  by_contra hne
  push_neg at hne
  have hm : ∀ i, Y.presheaf.germ W.1 x hx (c i) ∈ IsLocalRing.maximalIdeal (Y.presheaf.stalk x) :=
    fun i => by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← Scheme.mem_basicOpen Y (c i) x hx]
      exact hne (g i) (g i).2 (c i) (hc i)
  have h3 : Y.presheaf.germ W.1 x hx (∑ i, a i * c i) ∈
      IsLocalRing.maximalIdeal (Y.presheaf.stalk x) := by
    rw [map_sum]
    exact Ideal.sum_mem _ fun i _ => by
      rw [map_mul]
      exact Ideal.mul_mem_left _ _ (hm i)
  rw [h2, map_one] at h3
  exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).mpr h3)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.GeneratorUnits

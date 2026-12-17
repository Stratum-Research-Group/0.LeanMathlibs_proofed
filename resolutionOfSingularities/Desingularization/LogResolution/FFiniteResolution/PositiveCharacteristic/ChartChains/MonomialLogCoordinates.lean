import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.RadicalInSingleton
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ThetaCubeExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem isUnitIn_one {R : Subalgebra k K} : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by simp [R.one_mem]⟩

theorem prod_zpow_eq_div {r : ℕ} (x : Fin r → K) (hx : ∀ i, x i ≠ 0) (e : Fin r → ℤ) :
    ∏ i, x i ^ e i = (∏ i, x i ^ (e i).toNat) / ∏ i, x i ^ (-e i).toNat := by
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hx i)]
  congr 1
  omega

theorem prod_zpow_natCast {r : ℕ} (x : Fin r → K) (n : Fin r → ℕ) :
    ∏ i, x i ^ ((n i : ℕ) : ℤ) = ∏ i, x i ^ n i := by
  simp [zpow_natCast]

variable (hR : RegularChartLogCoord k) {η : SeminormPoint k K} (C : LogRegularLocalRing η)
include hR

theorem prod_logCoord_mem : ∏ i, C.x i ∈ C.R := C.R.prod_mem fun i _ => ((hR.mon C).1 i).1

theorem isMonomial_prod_logCoord_pow (n : Fin C.r → ℕ) : C.IsMonomial (∏ i, C.x i ^ n i) :=
  ⟨fun i => (n i : ℤ), by
    rw [prod_zpow_natCast, div_self (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (C.x_ne i))]
    exact isUnitIn_one⟩

theorem isMonomial_iff_mem_monomials {π : IdealSheaf k K} {g : K} (hπ : π C.R = spanIn C.R {g}) (hg : g ∈ C.R)
    (hg1 : g ∈ radicalIn C.R {∏ i, C.x i}) (hg2 : ∏ i, C.x i ∈ radicalIn C.R {g}) :
    ∀ m ∈ C.R, C.IsMonomial m ↔ m ∈ monomials π C.R := by
  intro m hm
  rw [mem_monomials_iff_of_eq_spanIn_singleton hπ, (hR.mon C).2.1 m hm, mem_monomials_principalIdeal_congr (prod_logCoord_mem hR C) hg hg2 hg1]

theorem exists_div_eq_of_isMonomial {m : K} (hm : C.IsMonomial m) : ∃ a b, C.IsMonomial a ∧ C.IsMonomial b ∧ a ∈ C.R ∧ b ∈ C.R ∧ m = a / b := by
  obtain ⟨e, hu⟩ := hm
  have hx : ∀ i, C.x i ≠ 0 := C.x_ne
  have hne : ∏ i, C.x i ^ e i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx i)
  set U := m / ∏ i, C.x i ^ e i
  refine ⟨U * ∏ i, C.x i ^ (e i).toNat, ∏ i, C.x i ^ (-e i).toNat, ?_, isMonomial_prod_logCoord_pow hR C _, ?_, ?_, ?_⟩
  · refine ⟨fun i => ((e i).toNat : ℤ), ?_⟩
    rw [prod_zpow_natCast, mul_div_assoc,
      div_self (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx i)), mul_one]
    exact hu
  · exact C.R.mul_mem hu.1 (C.R.prod_mem fun i _ => C.R.pow_mem ((hR.mon C).1 i).1 _)
  · exact C.R.prod_mem fun i _ => C.R.pow_mem ((hR.mon C).1 i).1 _
  · rw [mul_div_assoc, ← prod_zpow_eq_div _ hx, div_mul_cancel₀ _ hne]

theorem preserves_of_preservesRingAndMonomials_of_eq_spanIn {π : IdealSheaf k K} {g : K} (hπ : π C.R = spanIn C.R {g}) (hg : g ∈ C.R)
    (hg1 : g ∈ radicalIn C.R {∏ i, C.x i}) (hg2 : ∏ i, C.x i ∈ radicalIn C.R {g}) {σ : Type} (τ : PowerSeriesHom k K σ)
    (hmv : IsConstantCoeffSection τ) (hK : C.PreservesRingAndMonomials τ) :
    Preserves τ C.R ∧ (∀ m ∈ monomials π C.R, IsUnitMultiple C.R τ m) ∧
      (MovesVisibly C.R {m | C.IsMonomial m} τ → MovesVisibly C.R {m | ∃ a ∈ monomials π C.R, ∃ b ∈ monomials π C.R, m = a / b} τ) := by
  have hiff := isMonomial_iff_mem_monomials hR C hπ hg hg1 hg2
  refine ⟨hK.1, fun m hm => (hR.mon C).2.2.2.2 τ hmv hK m ((hiff m hm.1).2 hm), ?_⟩
  rintro ⟨d, hd, h | ⟨m, hm, hu⟩⟩
  · exact ⟨d, hd, Or.inl h⟩
  · obtain ⟨a, b, ha, hb, haR, hbR, rfl⟩ := exists_div_eq_of_isMonomial hR C hm
    exact ⟨d, hd, Or.inr ⟨a / b, ⟨a, (hiff a haR).1 ha, b, (hiff b hbR).1 hb, rfl⟩, hu⟩⟩

theorem isLogRegular_of_eq_spanIn_singleton {π : IdealSheaf k K} {g : K} (hπ : π C.R = spanIn C.R {g})
    (hg1 : g ∈ radicalIn C.R {∏ i, C.x i}) (hg2 : ∏ i, C.x i ∈ radicalIn C.R {g}) : IsLogRegular π C.R := by
  obtain ⟨L, -⟩ := hR.toLog C (π C.R) (by rw [hπ]; exact radicalIn_spanIn_singleton_eq_of_mem_radicalIn hg1 hg2)
  exact ⟨L⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ThetaCubeExists

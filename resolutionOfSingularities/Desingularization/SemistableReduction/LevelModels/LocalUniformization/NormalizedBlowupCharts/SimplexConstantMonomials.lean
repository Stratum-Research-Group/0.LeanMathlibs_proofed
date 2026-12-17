import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.PrincipalIdealMonomials
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsThetaCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem isUnitIn_one {R : Subalgebra vk.integer K} : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by simp [R.one_mem]⟩

theorem prod_zpow_eq_div {r : ℕ} (x : Fin r → K) (hx : ∀ i, x i ≠ 0) (e : Fin r → ℤ) :
    ∏ i, x i ^ e i = (∏ i, x i ^ (e i).toNat) / ∏ i, x i ^ (-e i).toNat := by
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hx i)]
  congr 1
  omega

theorem prod_pow_natCast {r : ℕ} (x : Fin r → K) (n : Fin r → ℕ) :
    ∏ i, x i ^ ((n i : ℕ) : ℤ) = ∏ i, x i ^ n i := by
  simp [zpow_natCast]

theorem algebraMap_mem_of_valuation_le_one (R : Subalgebra vk.integer K) {a : k} (ha : vk a ≤ 1) : algebraMap k K a ∈ R :=
  R.algebraMap_mem (⟨a, ha⟩ : vk.integer)

theorem frameCoord_mem {η : SeminormPoint vk K} (C : FramedSemistableRing η) (j : Fin C.s) : C.x' j ∈ C.R := by
  have : C.x' j ∈ nonunitsIn C.R := by rw [C.maxl]; exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  exact this.1

theorem isMonomial_of_isUnitIn_mul {η : SeminormPoint vk K} (C : FramedSemistableRing η) {γ : k} (hγ : γ ≠ 0) (n : Fin C.r → ℕ) (n' : Fin C.s → ℕ) {U : K}
    (hU : IsUnitIn C.R U) : C.IsMonomial (U * (algebraMap k K γ * (∏ i, C.x i ^ n i) * ∏ j, C.x' j ^ n' j)) := by
  refine ⟨γ, fun i => (n i : ℤ), fun j => (n' j : ℤ), hγ, ?_⟩
  have hne : algebraMap k K γ * (∏ i, C.x i ^ n i) * ∏ j, C.x' j ^ n' j ≠ 0 :=
    mul_ne_zero (mul_ne_zero ((map_ne_zero _).2 hγ) (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (C.x_ne i)))
      (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (C.x'unit j).2.1)
  rw [prod_pow_natCast, prod_pow_natCast, mul_div_assoc, div_self hne, mul_one]
  exact hU

theorem simplexConstant_mul_prod_frameCoord_mem {η : SeminormPoint vk K} (C : FramedSemistableRing η) : algebraMap k K C.ϖ * ∏ j, C.x' j ∈ C.R :=
  C.R.mul_mem (algebraMap_mem_of_valuation_le_one C.R C.ϖlt.le) (C.R.prod_mem fun j _ => frameCoord_mem C j)

theorem isMonomial_simplexConstant_mul_prod_frameCoord {η : SeminormPoint vk K} (C : FramedSemistableRing η) : C.IsMonomial (algebraMap k K C.ϖ * ∏ j, C.x' j) := by
  simpa using isMonomial_of_isUnitIn_mul C C.ϖne (fun _ => 0) (fun _ => 1) isUnitIn_one

variable (hR : SemistableChartLogCoordinates vk) {η : SeminormPoint vk K} (C : FramedSemistableRing η)
include hR

theorem isMonomial_iff_mem_monomials {π : IdealSheaf vk K} {g : K} (hπ : π C.R = span C.R {g}) (hg : g ∈ C.R)
    (hg1 : g ∈ radical C.R {algebraMap k K C.ϖ * ∏ j, C.x' j}) (hg2 : algebraMap k K C.ϖ * ∏ j, C.x' j ∈ radical C.R {g}) :
    ∀ m ∈ C.R, C.IsMonomial m ↔ m ∈ monomials π C.R := by
  intro m hm
  rw [mem_monomials_iff_of_eq_span_singleton hπ, (hR.mon C).2.1 m hm, mem_monomials_principalIdeal_congr (simplexConstant_mul_prod_frameCoord_mem C) hg hg2 hg1]

theorem exists_isMonomial_div_of_isMonomial {m : K} (hm : C.IsMonomial m) : ∃ a b, C.IsMonomial a ∧ C.IsMonomial b ∧ a ∈ C.R ∧ b ∈ C.R ∧ m = a / b := by
  obtain ⟨γ, e, e', hγ, hu⟩ := hm
  have hx : ∀ i, C.x i ≠ 0 := C.x_ne
  have hx' : ∀ j, C.x' j ≠ 0 := fun j => (C.x'unit j).2.1
  obtain ⟨γ₁, γ₂, h1, h2, hγ₁, hγ₂, hγe⟩ : ∃ γ₁ γ₂ : k, vk γ₁ ≤ 1 ∧ vk γ₂ ≤ 1 ∧ γ₁ ≠ 0 ∧ γ₂ ≠ 0 ∧ γ = γ₁ / γ₂ := by
    rcases le_total (vk γ) 1 with h | h
    · exact ⟨γ, 1, h, by simp, hγ, one_ne_zero, by simp⟩
    · refine ⟨1, γ⁻¹, by simp, ?_, one_ne_zero, inv_ne_zero hγ, by simp⟩
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ h
  have hne : algebraMap k K γ * (∏ i, C.x i ^ e i) * ∏ j, C.x' j ^ e' j ≠ 0 :=
    mul_ne_zero (mul_ne_zero ((map_ne_zero _).2 hγ) (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx i)))
      (Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hx' j))
  set U := m / (algebraMap k K γ * (∏ i, C.x i ^ e i) * ∏ j, C.x' j ^ e' j) with hU
  have hmem : ∀ (c : k) (n : Fin C.r → ℕ) (n' : Fin C.s → ℕ), vk c ≤ 1 →
      algebraMap k K c * (∏ i, C.x i ^ n i) * ∏ j, C.x' j ^ n' j ∈ C.R := fun c n n' hc =>
    C.R.mul_mem (C.R.mul_mem (algebraMap_mem_of_valuation_le_one C.R hc) (C.R.prod_mem fun i _ => C.R.pow_mem ((hR.mon C).1 i).1 _))
      (C.R.prod_mem fun j _ => C.R.pow_mem (frameCoord_mem C j) _)
  refine ⟨U * (algebraMap k K γ₁ * (∏ i, C.x i ^ (e i).toNat) * ∏ j, C.x' j ^ (e' j).toNat),
    algebraMap k K γ₂ * (∏ i, C.x i ^ (-e i).toNat) * ∏ j, C.x' j ^ (-e' j).toNat,
    isMonomial_of_isUnitIn_mul C hγ₁ _ _ hu, ?_, C.R.mul_mem hu.1 (hmem _ _ _ h1), hmem _ _ _ h2, ?_⟩
  · simpa using isMonomial_of_isUnitIn_mul C hγ₂ (fun i => (-e i).toNat) (fun j => (-e' j).toNat) isUnitIn_one
  · have e1 : m = U * (algebraMap k K γ * (∏ i, C.x i ^ e i) * ∏ j, C.x' j ^ e' j) := by
      rw [hU, div_mul_cancel₀ _ hne]
    have hb1 : ∏ i, C.x i ^ (-e i).toNat ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx i)
    have hb2 : ∏ j, C.x' j ^ (-e' j).toNat ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hx' j)
    have hb3 : algebraMap k K γ₂ ≠ 0 := (map_ne_zero _).2 hγ₂
    rw [e1, prod_zpow_eq_div _ hx, prod_zpow_eq_div _ hx', hγe, map_div₀]
    field_simp

theorem mapsCoeffsInto_and_scalesByUnit_of_preservesCoordinates {π : IdealSheaf vk K} {g : K} (hπ : π C.R = span C.R {g}) (hg : g ∈ C.R)
    (hg1 : g ∈ radical C.R {algebraMap k K C.ϖ * ∏ j, C.x' j}) (hg2 : algebraMap k K C.ϖ * ∏ j, C.x' j ∈ radical C.R {g})
    {σ : Type} (τ : PowerSeriesHom vk K σ) (hmv : IsDeformationMap τ) (hK : C.PreservesCoordinates τ) :
    MapsCoeffsInto τ C.R ∧ (∀ m ∈ monomials π C.R, ScalesByUnit C.R τ m) ∧
      (MovesVisibly C.R {m | C.IsMonomial m} τ → MovesVisibly C.R {m | ∃ a ∈ monomials π C.R, ∃ b ∈ monomials π C.R, m = a / b} τ) := by
  have hiff := isMonomial_iff_mem_monomials hR C hπ hg hg1 hg2
  refine ⟨hK.1, fun m hm => (hR.mon C).2.2.2.2 τ hmv hK m ((hiff m hm.1).2 hm), ?_⟩
  rintro ⟨d, hd, h | ⟨m, hm, hu⟩⟩
  · exact ⟨d, hd, Or.inl h⟩
  · obtain ⟨a, b, ha, hb, haR, hbR, rfl⟩ := exists_isMonomial_div_of_isMonomial hR C hm
    exact ⟨d, hd, Or.inr ⟨a / b, ⟨a, (hiff a haR).1 ha, b, (hiff b hbR).1 hb, rfl⟩, hu⟩⟩

theorem hasLogCoordinates_of_numFrame_eq_zero {π : IdealSheaf vk K} {g : K} (hs : C.s = 0) (hπ : π C.R = span C.R {g})
    (hg1 : g ∈ radical C.R {algebraMap k K C.ϖ * ∏ j, C.x' j}) (hg2 : algebraMap k K C.ϖ * ∏ j, C.x' j ∈ radical C.R {g}) :
    HasLogCoordinates π C.R := by
  obtain ⟨L, -⟩ := hR.toLog C (π C.R) hs (by rw [hπ]; exact radical_span_eq_of_mem_radical hg1 hg2)
  exact ⟨L⟩
end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsThetaCube

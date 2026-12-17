import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.HomogeneousResiduePBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalityOfNormalizedBlowup
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData
namespace HomogeneousOrbitCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties IsLocalRing

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem eq_of_dominates_normalizedBlowup (hb : ChartAxioms Λ) (hv : VarietyProperties Λ) (hi : IdealSheafProperties Λ) {W : PointSpace Λ K} {J : IdealSheaf Λ K} (hW : IsNormalVariety W)
    (hJ : IsCoherentIdeal W J) {R₁ R₂ O : Subalgebra Λ K} (h₁ : R₁ ∈ normalizedBlowup W J) (h₂ : R₂ ∈ normalizedBlowup W J)
    (hO : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) (hd₁ : Dominates O R₁) (hd₂ : Dominates O R₂) : R₁ = R₂ := by
  obtain ⟨R, hR, -, -, -, -, -, -, hR₁⟩ := id h₁
  obtain ⟨R', hR', -, -, -, -, -, -, hR₂⟩ := id h₂
  have e : R = R' := hW.2 R hR R' hR' O hO (dominates_trans hR₁ hd₁) (dominates_trans hR₂ hd₂)
  subst e
  obtain ⟨-, -, T, -, -, hT⟩ := hi.at_pt (isOpenSubspace_self hv hW) hJ hR
  obtain ⟨s₁, hs₁, hs10, k₁⟩ := (mem_normalizedBlowup_and_le_iff_of_eq_spanIn hb hv hi hW hJ hR hT).1 ⟨h₁, hR₁.1⟩
  obtain ⟨s₂, hs₂, hs20, k₂⟩ := (mem_normalizedBlowup_and_le_iff_of_eq_spanIn hb hv hi hW hJ hR hT).1 ⟨h₂, hR₂.1⟩
  have k₁' := mem_spec_normalizedBlowupChart_of_dominates hb hs₁ hs₂ k₁ k₂ hd₁ hd₂ hs10 hs20
  have hOl : IsLocalSubalgebra O := (hb.val hO).1
  exact (hb.centre hOl ((le_of_mem_spec k₂).trans hd₂.1)).unique ⟨k₁', hd₁⟩ ⟨k₂, hd₂⟩

theorem eq_of_dominates_of_isBlowupModel (hb : ChartAxioms Λ) (hv : VarietyProperties Λ) (hi : IdealSheafProperties Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {W : PointSpace Λ K}
    (hW : F.IsBlowupModel W) {R₁ R₂ O : Subalgebra Λ K} (h₁ : R₁ ∈ W) (h₂ : R₂ ∈ W) (hO : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O)
    (hd₁ : Dominates O R₁) (hd₂ : Dominates O R₂) : R₁ = R₂ := by
  obtain ⟨J, hJ, rfl⟩ := hW
  exact eq_of_dominates_normalizedBlowup hb hv hi F.var hJ.1 h₁ h₂ hO hd₁ hd₂

theorem sub_mem_nonUnitsIn (hb : ChartAxioms Λ) {x : Subalgebra Λ K} (hxl : IsLocalSubalgebra x) {a b : K} (ha : a ∈ nonUnitsIn x) (hb' : b ∈ nonUnitsIn x) :
    a - b ∈ nonUnitsIn x := by
  have e := hb.nonU_add hxl
  rw [← e] at ha hb' ⊢
  exact Submodule.sub_mem _ ha hb'

theorem mul_mem_nonUnitsIn (hb : ChartAxioms Λ) {x : Subalgebra Λ K} (hxl : IsLocalSubalgebra x) {r a : K} (hr : r ∈ x) (ha : a ∈ nonUnitsIn x) :
    r * a ∈ nonUnitsIn x := by
  have e := hb.nonU_add hxl
  rw [← e] at ha ⊢
  have := Submodule.smul_mem (Submodule.span x (nonUnitsIn x)) (⟨r, hr⟩ : x) ha
  exact this

theorem isUnitIn_algebraMap_of_isUnit {x : Subalgebra Λ K} {c : Λ} (hc : IsUnit c) : IsUnitIn x (algebraMap Λ K c) := by
  obtain ⟨u, rfl⟩ := hc
  have h1 : algebraMap Λ K (u : Λ) * algebraMap Λ K ((u⁻¹ : Λˣ) : Λ) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  refine ⟨x.algebraMap_mem _, left_ne_zero_of_mul_eq_one h1, ?_⟩
  rw [inv_eq_of_mul_eq_one_right h1]; exact x.algebraMap_mem _

def IsIntegralResidueField (x : Subalgebra Λ K) : Prop :=
  ∀ a ∈ x, ∃ (n : ℕ) (c : ℕ → Λ), a ^ n + ∑ i ∈ Finset.range n, algebraMap Λ K (c i) * a ^ i ∈ nonUnitsIn x

theorem pow_add_sum_mul_pow_mem {x : Subalgebra Λ K} {a : K} (ha : a ∈ x) (m : ℕ) (c : ℕ → Λ) :
    a ^ m + ∑ i ∈ Finset.range m, algebraMap Λ K (c i) * a ^ i ∈ x :=
  x.add_mem (x.pow_mem ha m) (x.sum_mem fun i _ => x.mul_mem (x.algebraMap_mem _) (x.pow_mem ha i))

theorem exists_mul_add_unit_mem_nonUnitsIn [IsLocalRing Λ] (hb : ChartAxioms Λ) {x : Subalgebra Λ K} (hxl : IsLocalSubalgebra x)
    (hmΛ : ∀ c ∈ maximalIdeal Λ, algebraMap Λ K c ∈ nonUnitsIn x) {a : K} (ha : a ∈ x) (hu : IsUnitIn x a) :
    ∀ (n : ℕ) (c : ℕ → Λ), a ^ n + ∑ i ∈ Finset.range n, algebraMap Λ K (c i) * a ^ i ∈ nonUnitsIn x →
      ∃ (m : ℕ) (c' : ℕ → Λ) (c0 : Λ), IsUnit c0 ∧
        a * (a ^ m + ∑ i ∈ Finset.range m, algebraMap Λ K (c' i) * a ^ i) + algebraMap Λ K c0 ∈ nonUnitsIn x := by
  intro n
  induction n with
  | zero =>
    intro c h
    simp only [pow_zero, Finset.range_zero, Finset.sum_empty, add_zero] at h
    exact absurd ⟨x.one_mem, one_ne_zero, by rw [inv_one]; exact x.one_mem⟩ h.2
  | succ m ih =>
    intro c h
    have e : a ^ (m + 1) + ∑ i ∈ Finset.range (m + 1), algebraMap Λ K (c i) * a ^ i =
        a * (a ^ m + ∑ i ∈ Finset.range m, algebraMap Λ K (c (i + 1)) * a ^ i) + algebraMap Λ K (c 0) := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, mul_add, Finset.mul_sum, pow_succ]
      simp only [pow_succ]
      ring_nf
    rw [e] at h
    by_cases hc : IsUnit (c 0)
    · exact ⟨m, fun i => c (i + 1), c 0, hc, h⟩
    · have hc0 : algebraMap Λ K (c 0) ∈ nonUnitsIn x := hmΛ _ ((mem_maximalIdeal _).2 hc)
      have h1 := sub_mem_nonUnitsIn hb hxl h hc0
      rw [add_sub_cancel_right] at h1
      have h2 := mul_mem_nonUnitsIn hb hxl hu.2.2 h1
      rw [← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul] at h2
      exact ih _ h2

theorem dominates_of_isIntegralResidueField [IsLocalRing Λ] (hb : ChartAxioms Λ) {x y : Subalgebra Λ K} (hxl : IsLocalSubalgebra x) (hyl : IsLocalSubalgebra y)
    (hmΛ : ∀ c ∈ maximalIdeal Λ, algebraMap Λ K c ∈ nonUnitsIn x) (hI : IsIntegralResidueField x) (hyx : y ≤ x) : Dominates x y := by
  refine ⟨hyx, fun a ha => ⟨hyx ha.1, fun hux => ?_⟩⟩
  obtain ⟨n, c, hn⟩ := hI a (hyx ha.1)
  obtain ⟨m, c', c0, hc0, hE⟩ := exists_mul_add_unit_mem_nonUnitsIn hb hxl hmΛ (hyx ha.1) hux n c hn
  have hQy := pow_add_sum_mul_pow_mem ha.1 m c'
  have hEy : a * (a ^ m + ∑ i ∈ Finset.range m, algebraMap Λ K (c' i) * a ^ i) + algebraMap Λ K c0 ∈ nonUnitsIn y :=
    ⟨y.add_mem (y.mul_mem ha.1 hQy) (y.algebraMap_mem _), fun hu =>
      hE.2 ⟨hyx hu.1, hu.2.1, hyx hu.2.2⟩⟩
  have haQ : a * (a ^ m + ∑ i ∈ Finset.range m, algebraMap Λ K (c' i) * a ^ i) ∈ nonUnitsIn y := by
    rw [mul_comm]; exact mul_mem_nonUnitsIn hb hyl hQy ha
  have hc0y := sub_mem_nonUnitsIn hb hyl hEy haQ
  rw [add_sub_cancel_left] at hc0y
  exact hc0y.2 (isUnitIn_algebraMap_of_isUnit hc0)

theorem isClosedBoundaryPoint_of_isIntegralResidueField [IsLocalRing Λ] (hb : ChartAxioms Λ) (hv : VarietyProperties Λ) (hi : IdealSheafProperties Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)
    {W V : PointSpace Λ K} (hW : F.IsBlowupModel W) (hV : IsOpenSubspace V W) {x : Subalgebra Λ K} (hxV : x ∈ V)
    (h1x : (1 : K) ∉ pullback F.X F.π x) (hmΛ : ∀ c ∈ maximalIdeal Λ, algebraMap Λ K c ∈ nonUnitsIn x) (hI : IsIntegralResidueField x) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.IsClosedBoundaryPoint F V x := by
  have hloc : ∀ y ∈ V, IsLocalSubalgebra y := fun y hy => by
    obtain ⟨A, hA, hyA, -⟩ := hV.2 y hy
    exact (hb.pt ⟨A, hA, hyA⟩).1
  refine ⟨hxV, h1x, fun y hyV _ hyx => ?_⟩
  have hd := dominates_of_isIntegralResidueField hb (hloc x hxV) (hloc y hyV) hmΛ hI hyx
  obtain ⟨O, hO, hdO⟩ := hb.val_ex (hloc x hxV)
  exact eq_of_dominates_of_isBlowupModel hb hv hi F hW (hV.1 hyV) (hV.1 hxV) hO (dominates_trans hd hdO) hdO

end

end HomogeneousOrbitCharts
end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

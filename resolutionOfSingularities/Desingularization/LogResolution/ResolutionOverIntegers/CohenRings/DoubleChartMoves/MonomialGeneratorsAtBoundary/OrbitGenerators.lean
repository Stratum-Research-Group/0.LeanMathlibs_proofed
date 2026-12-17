import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.OrbitRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.TruncationIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.HomogeneousIdealPowers
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.OrbitGrading

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators DirectSum
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation (awayGrading gradedRingAway algebraMap_mem_awayGrading mem_awayGrading_iff imageGrading gradedRingImage map_mem_imageGrading
  mem_imageGrading_iff)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.MoveLifts (monomials)

universe u

noncomputable section

open scoped Classical

theorem units_zpow_mem_mul {A : Type*} [CommRing A] (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜] (ν : Aˣ) {d : ℤ}
    (hν : (ν : A) ∈ 𝒜 d) (k : ℤ) : ((ν ^ k : Aˣ) : A) ∈ 𝒜 (k * d) := by
  have hinv : ((ν⁻¹ : Aˣ) : A) ∈ 𝒜 (-d) := inv_mem_neg_of_mul_eq_one 𝒜 hν (Units.mul_inv ν)
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · have h := SetLike.pow_mem_graded n hν
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
    rwa [nsmul_eq_mul] at h
  · have h := SetLike.pow_mem_graded n hinv
    rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    rw [nsmul_eq_mul] at h
    convert h using 2; ring

variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {t : Fin m → Λ} {F₀ : InvertibleBoundaryVariety Λ K 0 p t} {N j : ℕ}
  {X' : FrameOverBase F₀.toEquivariantBoundaryVariety (j + 1) K'} {V : PointSpace Λ K'} {R : Subalgebra Λ K'}

section
variable (D : NaturalChartAtPoint p F₀ N X' V R) (M₀ : ℕ) (O : OrbitNaturalData p D M₀)

abbrev orbitGenerators : Finset (OrbitRing D M₀) := O.Xs.image (toOrbitRing D M₀)

abbrev orbitUnit : (OrbitRing D M₀)ˣ := (isUnit_toOrbitRing_of_mul_sub_pow_mem D M₀ O.hνinv).unit

abbrev unitLastWeight : ℤ := O.wν (Fin.last j)

theorem coe_orbitUnit : ((orbitUnit D M₀ O : (OrbitRing D M₀)ˣ) : OrbitRing D M₀) = toOrbitRing D M₀ O.ν := IsUnit.unit_spec _

theorem orbitUnit_mem_orbitRingGrading : ((orbitUnit D M₀ O : (OrbitRing D M₀)ˣ) : OrbitRing D M₀) ∈ orbitRingGrading D M₀ (unitLastWeight D M₀ O) := by
  rw [coe_orbitUnit]; exact toOrbitRing_mem D M₀ O.hνw

theorem span_orbitGenerators_eq_map : Ideal.span (↑(orbitGenerators D M₀ O) : Set (OrbitRing D M₀)) = (Ideal.span (O.Xs : Set D.S₁)).map (toOrbitRing D M₀) := by
  rw [Ideal.map_span, Finset.coe_image]

theorem map_sup_truncationIdeal_le_span_orbitGenerators : (Ideal.span (O.Xs : Set D.S₁) ⊔ truncationIdeal p D M₀).map (toOrbitRing D M₀) ≤
    Ideal.span (↑(orbitGenerators D M₀ O) : Set (OrbitRing D M₀)) := by
  rw [Ideal.map_sup, span_orbitGenerators_eq_map]
  refine sup_le le_rfl ?_
  rw [Ideal.map_le_iff_le_comap]
  intro y hy
  rw [Ideal.mem_comap, toOrbitRing_eq_zero_of_mem_truncationIdeal D M₀ hy]
  exact zero_mem _

theorem isHomogeneous_span_orbitGenerators : (Ideal.span (↑(orbitGenerators D M₀ O) : Set (OrbitRing D M₀))).IsHomogeneous (orbitRingGrading D M₀) := by
  apply Ideal.homogeneous_span
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
  exact ⟨_, toOrbitRing_mem D M₀ (O.hXs x hx)⟩

theorem unitLastWeight_ne_zero : unitLastWeight D M₀ O ≠ 0 := by have := O.hd; unfold unitLastWeight; omega

theorem exists_toOrbitRing_sub_mul_orbitUnit_zpow_mem_span {l : Fin (j + 1) → ℤ} {z : D.S₁} (hz : z ∈ D.𝒢₁.𝒜 l) :
    ∃ c₀ ∈ orbitRingGrading D M₀ 0, toOrbitRing D M₀ z - c₀ * ((orbitUnit D M₀ O ^ (l (Fin.last j) / unitLastWeight D M₀ O) : (OrbitRing D M₀)ˣ) : OrbitRing D M₀) ∈
      Ideal.span (↑(orbitGenerators D M₀ O) : Set (OrbitRing D M₀)) := by
  obtain ⟨e, kp, kn, c₀, l₀, hl₀, hc₀, hmem⟩ := O.hres l z hz
  obtain ⟨v, hv, hgv⟩ := exists_toOrbitRing_inverted_mul_eq_one D M₀
  have h1 := map_sup_truncationIdeal_le_span_orbitGenerators D M₀ O (Ideal.mem_map_of_mem (toOrbitRing D M₀) hmem)
  have hc₁ : toOrbitRing D M₀ c₀ * v ^ e ∈ orbitRingGrading D M₀ 0 := by
    have := SetLike.mul_mem_graded (toOrbitRing_mem D M₀ hc₀) (SetLike.pow_mem_graded e hv)
    simpa [hl₀] using this
  set νU := orbitUnit D M₀ O with hνU_def
  set U : OrbitRing D M₀ := ((νU ^ (-(kn : ℤ)) : (OrbitRing D M₀)ˣ) : OrbitRing D M₀) with hU
  have hNU : (νU : OrbitRing D M₀) ^ kn * U = 1 := by
    rw [hU, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
      Units.val_one]
  have hk' : ((νU ^ ((kp : ℤ) - kn) : (OrbitRing D M₀)ˣ) : OrbitRing D M₀) = (νU : OrbitRing D M₀) ^ kp * U := by
    rw [hU, sub_eq_add_neg, zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val]
  have hge : toOrbitRing D M₀ D.G.g ^ e * v ^ e = 1 := by rw [← mul_pow, hgv, one_pow]
  have key : toOrbitRing D M₀ z - (toOrbitRing D M₀ c₀ * v ^ e) * ((νU ^ ((kp : ℤ) - kn) : (OrbitRing D M₀)ˣ) : OrbitRing D M₀) ∈
      Ideal.span (↑(orbitGenerators D M₀ O) : Set (OrbitRing D M₀)) := by
    have e2 : toOrbitRing D M₀ z - (toOrbitRing D M₀ c₀ * v ^ e) * ((νU ^ ((kp : ℤ) - kn) : (OrbitRing D M₀)ˣ) : OrbitRing D M₀) =
        toOrbitRing D M₀ (z * D.G.g ^ e * O.ν ^ kn - c₀ * O.ν ^ kp) * (v ^ e * U) := by
      rw [hk']
      simp only [map_sub, map_mul, map_pow]
      rw [← coe_orbitUnit D M₀ O]
      linear_combination (-(toOrbitRing D M₀ z * ((νU : OrbitRing D M₀) ^ kn * U))) * hge - toOrbitRing D M₀ z * hNU
    rw [e2]; exact Ideal.mul_mem_right _ _ h1
  by_cases hkk : (kp : ℤ) - kn = l (Fin.last j) / unitLastWeight D M₀ O
  · exact ⟨_, hc₁, hkk ▸ key⟩
  · refine ⟨0, zero_mem _, ?_⟩
    rw [zero_mul, sub_zero]
    have hw : (toOrbitRing D M₀ c₀ * v ^ e) * ((νU ^ ((kp : ℤ) - kn) : (OrbitRing D M₀)ˣ) : OrbitRing D M₀) ∈
        orbitRingGrading D M₀ (0 + ((kp : ℤ) - kn) * unitLastWeight D M₀ O) :=
      SetLike.mul_mem_graded hc₁ (units_zpow_mem_mul _ νU (orbitUnit_mem_orbitRingGrading D M₀ O) _)
    refine mem_of_sub_mem_of_isHomogeneous (𝒜 := orbitRingGrading D M₀) (isHomogeneous_span_orbitGenerators D M₀ O) (toOrbitRing_mem D M₀ hz) hw ?_ key
    intro h
    apply hkk
    rw [h, zero_add, Int.mul_ediv_cancel _ (unitLastWeight_ne_zero D M₀ O)]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.OrbitGrading

import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.OrbitGradedQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.NakayamaSpanSup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.OpenMoveSymmetry
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase weightIdeal)

universe u

namespace OrbitMonomialGenerators

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K'] {p : ℕ} [Fact p.Prime] {m : ℕ} {t : Fin m → Λ} {F₀ : InvertibleBoundaryVariety Λ K 0 p t} {N j : ℕ}
  {X' : FrameOverBase F₀.toEquivariantBoundaryVariety (j + 1) K'} {V : PointSpace Λ K'} {R : Subalgebra Λ K'}

theorem isUnitIn_one : IsUnitIn R (1 : K') := ⟨R.one_mem, one_ne_zero, by simp⟩

theorem isUnitIn_mul {a b : K'} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isZeroSectionUnitAt_one (D : NaturalChartAtPoint p F₀ N X' V R) : IsZeroSectionUnitAt p D 1 :=
  ⟨1, by simpa using (isUnitIn_one (R := R)), 0, by simp⟩

theorem isZeroSectionUnitAt_mul (D : NaturalChartAtPoint p F₀ N X' V R) (x y : D.S₁) (hx : IsZeroSectionUnitAt p D x) (hy : IsZeroSectionUnitAt p D y) :
    IsZeroSectionUnitAt p D (x * y) := by
  obtain ⟨a, ha, y₁, h₁⟩ := hx
  obtain ⟨b, hb, y₂, h₂⟩ := hy
  obtain ⟨se, hse⟩ := Ideal.Quotient.mk_surjective
    (D.G.e (D.G.φ (Ideal.Quotient.mk (Ideal.span {D.G.FFn}) y)))
  obtain ⟨sa, hsa⟩ := Ideal.Quotient.mk_surjective (D.c.fch.ι a)
  refine ⟨a * b, by simpa using isUnitIn_mul ha hb, y₁ * se + sa * y₂, ?_⟩
  simp only [map_mul, map_add] at h₁ h₂ hse hsa ⊢
  linear_combination (D.G.e (D.G.φ (Ideal.Quotient.mk (Ideal.span {D.G.FFn}) y))) * h₁ +
    (D.c.fch.ι a) * h₂ - (Ideal.Quotient.mk _ D.c.C.monomial * Ideal.Quotient.mk _ y₁) * hse -
    (Ideal.Quotient.mk _ D.c.C.monomial * Ideal.Quotient.mk _ y₂) * hsa

theorem hasMonomialGeneratorsModAdicPower_of_orbitGradedQuotient (D : NaturalChartAtPoint p F₀ N X' V R) (hO : ∀ M₀, 1 ≤ M₀ → Nonempty (OrbitGradedQuotient p D M₀)) :
    HasMonomialGeneratorsModAdicPower p D := by
  intro M₀ w a z m ha hz
  rcases Nat.eq_zero_or_pos M₀ with rfl | hM
  · refine ⟨1, isZeroSectionUnitAt_one D, Ideal.mem_sup_right ?_⟩
    rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert _ _)) (by simp)]
    exact Submodule.mem_top
  obtain ⟨O⟩ := hO M₀ hM
  let _ := O.ring
  have _ := O.noeth
  have _ := O.gr
  exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.MoveLifts.GradedNakayamaSpan.exists_mul_mem_span_sup_of_gradedMonomialNakayama Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.MoveLifts.GradedMonomialNakayama.gradedMonomialNakayama O.𝒜 O.X O.ν O.d O.hX O.hd
    O.hν O.hres O.q (IsZeroSectionUnitAt p D) (isZeroSectionUnitAt_one D) (isZeroSectionUnitAt_mul D) O.u O.hu O.hloc _ O.hker O.hEX _ _ (O.hmono _) z
    (O.hread w a z m ha hz)
end

end OrbitMonomialGenerators

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.OrbitMonomialGenerators in
theorem monomialGeneratorsAtBoundaryExist_of_existsOrbitGraded (h : ExistsOrbitGradedAtBoundary Λ p κ red s t φ) : MonomialGeneratorsAtBoundaryExist Λ p κ red s t φ := by
  intro hB K K' _ _ _ _ _ _ _ _ F₀ N j X' V r hT hr hI hU O _ _ _ Vp hAC hBoundedSeminormsArePullbacks hStd R hR hb
  obtain ⟨D, hD⟩ := h hB K K' F₀ N X' V r hT hr hI hU O Vp hAC hBoundedSeminormsArePullbacks hStd R hR hb
  exact ⟨D, hasMonomialGeneratorsModAdicPower_of_orbitGradedQuotient D hD⟩

theorem weightIdealNormConstantOfMonomialGenerators_of_le (hLe : WeightIdealNormLeAlongMoves Λ p κ red s t φ) (hMC : OpenMovePreservesTubeAndCenter Λ p κ red s t φ)
    (hS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveSymm Λ) : WeightIdealNormConstantOfMonomialGenerators Λ p κ red s t φ := by
  intro hB K K' _ _ _ _ _ _ _ _ F₀ N j X' V r hT _ _ _ hGen O _ _ _ Vp hAC hCy hStd lw hlw P Q hP hQ
  have hQt := (hMC hB K K' F₀ N X' V hT O Vp hAC hCy hStd P Q hP hQ).1
  have hQP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' Q P true :=
    hS K K' p O Vp κ red e m s t φ hB hAC hCy F₀ (some N) (j + 1) X' hT.1 P Q hQ
  exact le_antisymm (hLe hB K K' F₀ N X' V hT hGen O Vp hAC hCy hStd (lw : ℤ) P Q hP hQ)
    (hLe hB K K' F₀ N X' V hT hGen O Vp hAC hCy hStd (lw : ℤ) Q P hQt hQP)

theorem weightIdealNormConstantAlongMoves_of_monomialGenerators (hG : WeightIdealNormConstantOfMonomialGenerators Λ p κ red s t φ) (hE : MonomialGeneratorsAtBoundaryExist Λ p κ red s t φ) :
    WeightIdealNormConstantAlongMoves Λ p κ red s t φ := by
  intro hB K K' _ _ _ _ _ _ _ _ F₀ N j X' V r hT hr hInv hU O _ _ _ Vp hAC hCy hBoundedSeminormsArePullbacks hStd lw hlw P Q hP hQ
  exact hG hB K K' F₀ N X' V r hT hr hInv hU (hE hB K K' F₀ N X' V r hT hr hInv hU O Vp hAC hBoundedSeminormsArePullbacks hStd)
    O Vp hAC hCy hStd lw hlw P Q hP hQ

theorem weightIdealNormConstantAlongMoves_of_le (hLe : WeightIdealNormLeAlongMoves Λ p κ red s t φ) (hMC : OpenMovePreservesTubeAndCenter Λ p κ red s t φ)
    (hS : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveSymm Λ) (hO : ExistsOrbitGradedAtBoundary Λ p κ red s t φ) : WeightIdealNormConstantAlongMoves Λ p κ red s t φ :=
  weightIdealNormConstantAlongMoves_of_monomialGenerators Λ p κ red s t φ (weightIdealNormConstantOfMonomialGenerators_of_le Λ p κ red s t φ hLe hMC hS) (monomialGeneratorsAtBoundaryExist_of_existsOrbitGraded Λ p κ red s t φ hO)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators

import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MonomialGeneratorsAtBoundary.OrbitGenerators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.OrbitGrading

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators DirectSum
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation (awayGrading gradedRingAway algebraMap_mem_awayGrading mem_awayGrading_iff imageGrading gradedRingImage map_mem_imageGrading
  mem_imageGrading_iff)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.MoveLifts (monomials)

universe u

noncomputable section

open scoped Classical

variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {t : Fin m → Λ} {F₀ : InvertibleBoundaryVariety Λ K 0 p t} {N j : ℕ}
  {X' : FrameOverBase F₀.toEquivariantBoundaryVariety (j + 1) K'} {V : PointSpace Λ K'} {R : Subalgebra Λ K'}

section
variable (D : NaturalChartAtPoint p F₀ N X' V R) (M₀ : ℕ) (O : OrbitNaturalData p D M₀)

theorem exists_sub_mul_orbitUnit_zpow_mem_span (i : ℤ) (c : OrbitRing D M₀) (hc : c ∈ orbitRingGrading D M₀ i) :
    ∃ (k : ℤ) (c₀ : OrbitRing D M₀), c₀ ∈ orbitRingGrading D M₀ 0 ∧
      c - c₀ * ((orbitUnit D M₀ O ^ k : (OrbitRing D M₀)ˣ) : OrbitRing D M₀) ∈ Ideal.span (↑(orbitGenerators D M₀ O) : Set (OrbitRing D M₀)) := by
  refine ⟨i / unitLastWeight D M₀ O, ?_⟩
  let P : AddSubgroup (QuotientAdicPow D M₀) :=
    { carrier := {b | ∃ c₀ ∈ orbitRingGrading D M₀ 0, Ideal.Quotient.mk (truncationIdealAway D M₀) (algebraMap _ (QuotientAway D M₀) b) -
        c₀ * ((orbitUnit D M₀ O ^ (i / unitLastWeight D M₀ O) : (OrbitRing D M₀)ˣ) : OrbitRing D M₀) ∈ Ideal.span (↑(orbitGenerators D M₀ O) : Set (OrbitRing D M₀))}
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      add_mem' := by
        rintro a b ⟨c₀, hc₀, ha⟩ ⟨c₁, hc₁, hb⟩
        refine ⟨c₀ + c₁, add_mem hc₀ hc₁, ?_⟩
        convert add_mem ha hb using 1
        rw [RingHom.map_add, RingHom.map_add]; ring
      neg_mem' := by
        rintro a ⟨c₀, hc₀, ha⟩
        refine ⟨-c₀, neg_mem hc₀, ?_⟩
        convert neg_mem ha using 1
        rw [RingHom.map_neg, RingHom.map_neg]; ring }
  obtain ⟨x, hx, rfl⟩ := (mem_imageGrading_iff _ _).1 hc
  obtain ⟨n, b, hb, hxb⟩ := hx
  simp only [smul_zero, add_zero] at hb
  have hbP : b ∈ P := by
    rw [← sum_support_decompose (quotientMultiGrading D M₀) b]
    refine AddSubgroup.sum_mem _ fun l hl => ?_
    have hli : l (Fin.last j) = i := eq_of_mem_support_decompose_of_mem_coarseGrading hb l hl
    obtain ⟨z, hz, hzb⟩ := AddSubgroup.mem_map.1 (decompose (quotientMultiGrading D M₀) b l).2
    have := exists_toOrbitRing_sub_mul_orbitUnit_zpow_mem_span D M₀ O hz
    rw [hli] at this
    obtain ⟨c₀, hc₀, h⟩ := this
    refine ⟨c₀, hc₀, ?_⟩
    rw [← hzb]
    exact h
  obtain ⟨c₀, hc₀, hP⟩ := hbP
  obtain ⟨v, hv, hgv⟩ := exists_toOrbitRing_inverted_mul_eq_one D M₀
  have hxb' : Ideal.Quotient.mk (truncationIdealAway D M₀) x * toOrbitRing D M₀ D.G.g ^ n =
      Ideal.Quotient.mk (truncationIdealAway D M₀) (algebraMap _ (QuotientAway D M₀) b) := by
    rw [← hxb]; simp [toOrbitRing, toQuotientAway, map_pow]
  have hgvn : toOrbitRing D M₀ D.G.g ^ n * v ^ n = 1 := by rw [← mul_pow, hgv, one_pow]
  refine ⟨c₀ * v ^ n, ?_, ?_⟩
  · simpa using SetLike.mul_mem_graded hc₀ (SetLike.pow_mem_graded n hv)
  · have e : Ideal.Quotient.mk (truncationIdealAway D M₀) x - c₀ * v ^ n * ((orbitUnit D M₀ O ^ (i / unitLastWeight D M₀ O) : (OrbitRing D M₀)ˣ) : OrbitRing D M₀) =
        (Ideal.Quotient.mk (truncationIdealAway D M₀) (algebraMap _ (QuotientAway D M₀) b) -
          c₀ * ((orbitUnit D M₀ O ^ (i / unitLastWeight D M₀ O) : (OrbitRing D M₀)ˣ) : OrbitRing D M₀)) * v ^ n := by
      linear_combination (-(Ideal.Quotient.mk (truncationIdealAway D M₀) x)) * hgvn + v ^ n * hxb'
    rw [e]; exact Ideal.mul_mem_right _ _ hP

theorem isZeroSectionUnitAt_of_sub_pow_mem_span (y : D.S₁) (n : ℕ)
    (h : toOrbitRing D M₀ y - toOrbitRing D M₀ D.G.g ^ n ∈ Ideal.span (↑(orbitGenerators D M₀ O) : Set (OrbitRing D M₀))) : IsZeroSectionUnitAt p D y := by
  rw [span_orbitGenerators_eq_map, ← map_pow, ← map_sub] at h
  obtain ⟨e, he⟩ := exists_pow_mul_mem_sup_of_toOrbitRing_mem_map D M₀ (span_natCast_monomial_pow_le_truncationIdeal p D M₀) h
  exact O.hEX y n e he

end

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators.OrbitGrading

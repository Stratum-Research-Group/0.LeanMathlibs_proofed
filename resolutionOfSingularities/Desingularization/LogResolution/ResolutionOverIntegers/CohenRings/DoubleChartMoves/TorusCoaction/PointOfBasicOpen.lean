import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.OpenMoveTubePredicates
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence


universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence

namespace OneAddUnit

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.OneAddUnit.v_lt_one_of_mem_span (Vp : PerfectCompleteValuation p O) {n : ℕ} (β : Fin n → O) (hβ : ∀ c, Vp.v (β c) < 1)
    {y : O} (hy : y ∈ Ideal.span (Set.range β)) : Vp.v y < 1 := by
  induction hy using Submodule.span_induction with
  | mem x hx => obtain ⟨c, rfl⟩ := hx; exact hβ c
  | zero => simp
  | add x y _ _ hx hy => exact Vp.v.map_add_lt hx hy
  | smul a x _ hx =>
    rw [smul_eq_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (Vp.le_one a)) hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.OneAddUnit.isUnit_one_add_of_v_lt_one (Vp : PerfectCompleteValuation p O) {y : O} (hy : Vp.v y < 1) : IsUnit (1 + y) := by
  have h1 : Vp.v (1 + y) = 1 := by
    rw [add_comm, Vp.v.map_add_eq_of_lt_right (by rwa [Vp.v.map_one])]
    exact Vp.v.map_one
  obtain ⟨c, hc⟩ := Vp.dvd_of_le 1 (1 + y) (by rw [h1, Vp.v.map_one])
  exact ⟨⟨1 + y, c, hc.symm, by rw [mul_comm]; exact hc.symm⟩, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.OneAddUnit.isUnit_eval_localizingPoly (Vp : PerfectCompleteValuation p O) {E : Type u} [CommRing E] {nB : ℕ} (τ : ZeroSectionNbhdMap E nB) (ϖ : O)
    (ρ : E →+* O ⧸ Ideal.span {ϖ}) (β : Fin nB → O) (hβ : ∀ c, Vp.v (β c) < 1) :
    IsUnit (MvPolynomial.eval₂Hom ρ (fun c => Ideal.Quotient.mk (Ideal.span {ϖ}) (β c)) τ.h) := by
  set K : Ideal (O ⧸ Ideal.span {ϖ}) := Ideal.map (Ideal.Quotient.mk _) (Ideal.span (Set.range β)) with hK
  have hext : (Ideal.Quotient.mk K).comp
      (MvPolynomial.eval₂Hom ρ (fun c => Ideal.Quotient.mk (Ideal.span {ϖ}) (β c))) =
      ((Ideal.Quotient.mk K).comp ρ).comp MvPolynomial.constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro c
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.constantCoeff_X, map_zero]
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨c, rfl⟩)
  have hmem : MvPolynomial.eval₂Hom ρ (fun c => Ideal.Quotient.mk (Ideal.span {ϖ}) (β c)) τ.h - 1 ∈ K := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]
    have := congrArg (fun f => f τ.h) hext
    simp only [RingHom.comp_apply, τ.h0, map_one] at this
    rw [this, sub_self]
  obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hmem
  have hu := (isUnit_one_add_of_v_lt_one Vp (v_lt_one_of_mem_span Vp β hβ hy)).map (Ideal.Quotient.mk (Ideal.span {ϖ}))
  rw [map_add, map_one, hyx, add_sub_cancel] at hu
  exact hu

end OneAddUnit

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.existsPointOfBasicOpen {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.OpenMoves.ExistsPointOfBasicOpen Vp := by
  intro E _ nB τ ϖ ρ β hβ
  refine ⟨IsLocalization.Away.lift τ.h (OneAddUnit.isUnit_eval_localizingPoly Vp τ ϖ ρ β hβ), ?_, ?_⟩
  · exact RingHom.ext fun r => by simp [ZeroSectionNbhdMap.baseMap]
  · intro c; simp [ZeroSectionNbhdMap.fiberCoord]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

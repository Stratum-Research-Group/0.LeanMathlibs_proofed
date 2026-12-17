import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.ChartFormBallRepresentation
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

namespace TorusParameterExpansion

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j} {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ}
  {om : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.UntiltPointRel Vp Λ KV t}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusParameterExpansion.apply_torusCoord_radius_eq_of_tiltChart (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) (i : yy.D.ι) (φ : yy.D.A i →+* O)
    (σ : (yy.prod.tiltChart i).S →+* O)
    (hy : ∀ (y : yy.tiltData.Kb) (hy : y ∈ (yy.prod.tiltChart i).Rb) (hy' : yy.ib y ∈ yy.D.A i) (s : (yy.prod.tiltChart i).S),
        Ideal.Quotient.mk _ s = (yy.prod.tiltChart i).ιb ⟨y, hy⟩ → φ ⟨yy.ib y, hy'⟩ = σ s)
    (e : Fin yy.tiltData.r ↪ Fin (yy.prod.tiltChart i).n) (xb : Fin (yy.prod.tiltChart i).n → (yy.prod.tiltChart i).Rb)
    (hxs : (yy.prod.tiltChart i).C.xs = Finset.univ.map e)
    (hxl : ∀ a, (yy.prod.tiltChart i).ιb (xb (e a)) = Ideal.Quotient.mk _ ((yy.prod.tiltChart i).C.coord (e a)))
    (hxe : ∀ a, ((xb (e a) : yy.tiltData.Kb)) = yy.tiltData.tiltCoord a ∧ (yy.prod.tiltChart i).C.α (e a) = yy.tiltData.α a) :
    (∀ a, e a ∈ (yy.prod.tiltChart i).C.xs) ∧
      (∀ a, φ ⟨yy.D.X a, torusCoord_mem_chartAlgebra yy.D i a⟩ = σ ((yy.prod.tiltChart i).C.coord (e (Fin.cast yy.prod.r_eq a)))) ∧
      φ ⟨yy.D.T, yy.D.T_mem i⟩ ^ yy.D.r₀ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt (yy.prod.tiltChart i).C σ := by
  classical
  have hv : ∀ l (h' : yy.ib (xb (e l) : yy.tiltData.Kb) ∈ yy.D.A i), φ ⟨yy.ib (xb (e l) : yy.tiltData.Kb), h'⟩ =
      σ ((yy.prod.tiltChart i).C.coord (e l)) := fun l h' => hy _ (xb (e l)).2 h' _ (by rw [hxl l])
  refine ⟨fun a => by rw [hxs]; exact Finset.mem_map_of_mem _ (Finset.mem_univ a), fun a => ?_, ?_⟩
  · have h1 : yy.D.X a = yy.ib (xb (e (Fin.cast yy.prod.r_eq a)) : yy.tiltData.Kb) := by
      rw [yy.prod.X_eq a, (hxe _).1]
    have hs : (⟨yy.D.X a, torusCoord_mem_chartAlgebra yy.D i a⟩ : yy.D.A i) = ⟨yy.ib (xb (e (Fin.cast yy.prod.r_eq a)) : yy.tiltData.Kb),
        h1 ▸ torusCoord_mem_chartAlgebra yy.D i a⟩ := Subtype.ext h1
    rw [hs, hv]
  · obtain ⟨γ, hγ, hT⟩ := yy.prod.T_eq
    have hT' : yy.D.T = yy.ib ((∏ a, xb (e a) ^ γ a : (yy.prod.tiltChart i).Rb) : yy.tiltData.Kb) := by
      rw [hT]; congr 1; push_cast; exact Finset.prod_congr rfl fun a _ => by rw [(hxe a).1]
    have hs : (⟨yy.D.T, yy.D.T_mem i⟩ : yy.D.A i) = ⟨_, hT' ▸ yy.D.T_mem i⟩ := Subtype.ext hT'
    rw [hs, hy _ (∏ a, xb (e a) ^ γ a).2 _ (∏ a, (yy.prod.tiltChart i).C.coord (e a) ^ γ a) (by
      rw [map_prod]; simp only [map_pow, Subtype.coe_eta]
      rw [map_prod]; exact Finset.prod_congr rfl fun a _ => by rw [map_pow, hxl])]
    rw [map_prod, ← Finset.prod_pow, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt]
    rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map e)) (fun l _ hl => by
      rw [(yy.prod.tiltChart i).C.α_zero l (by rw [hxs]; exact hl), pow_zero])]
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_pow, ← pow_mul, (hxe a).2, hγ a, mul_comm]

end TorusParameterExpansion

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

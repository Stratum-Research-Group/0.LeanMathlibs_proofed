import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.ComponentEquationCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.SectionLiftConditions
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CompatibleSectionLifts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)

theorem mk_mul_eq_mk_mul_of_sub_mul_pow_eq_mul {kb KY Kb : Type u} [Field kb] [Field KY] [Algebra kb KY] [Field Kb] [Algebra kb Kb]
    {R : Subalgebra kb KY} (ib : Kb →ₐ[kb] KY) (πR : R) (Pi : Kb) (hπ : (πR : KY) = ib Pi)
    {a₁ a₂ b₁ b₂ H c : Kb} (m₁ : ib a₁ ∈ R) (m₂ : ib a₂ ∈ R) (m₃ : ib b₁ ∈ R) (m₄ : ib b₂ ∈ R)
    (mH : ib H ∈ R) (hu : IsUnit (⟨ib H, mH⟩ : R)) (mc : ib c ∈ R) (n : ℕ)
    (e : (a₁ * a₂ - b₁ * b₂) * H ^ n = Pi * c) :
    Ideal.Quotient.mk (Ideal.span {πR}) ⟨ib a₁, m₁⟩ * Ideal.Quotient.mk _ ⟨ib a₂, m₂⟩ =
      Ideal.Quotient.mk _ ⟨ib b₁, m₃⟩ * Ideal.Quotient.mk _ ⟨ib b₂, m₄⟩ := by
  rw [← map_mul, ← map_mul]
  refine mk_eq_mk_of_sub_mul_unit_pow_eq_mul πR _ _ ⟨ib H, mH⟩ ⟨ib c, mc⟩ n hu (Subtype.ext ?_)
  have e' := congrArg ib e
  simp only [map_mul, map_sub, map_pow] at e'
  push_cast
  rw [hπ]
  exact e'

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
  [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV} {KY : Type u} [Field KY] [Algebra kb KY]

theorem lift_apply_eq_mk_tiltEmbedding (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartGeometry TD ek F₀ N X' V KY) (a : Fin G.m) {R : Subalgebra kb KY} (hA : G.A a ≤ R) {f : R}
    {u : (G.L a).CoordAlgebra →+* R ⧸ Ideal.span {f}} (hu : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LiftsAlong hA (G.πA a) (G.sE a) f u) (e : (G.L a).CoordAlgebra)
    (x : (G.L a).doubleChart.D.Rb) (hx : (G.L a).doubleChart.q e = Ideal.Quotient.mk _ x) :
    u e = Ideal.Quotient.mk _ ⟨G.ib (x : TD.Kb), hA (G.hRb a x)⟩ :=
  hu e _ (G.hsE a e x hx.symm).symm

theorem exists_lift_apply_chartElement_eq_mk_tiltEmbedding (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CorrespondenceCalculus Vp Λ kb) (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartGeometry TD ek F₀ N X' V KY) (a : Fin G.m) {R : Subalgebra kb KY}
    (hA : G.A a ≤ R) {f : R} {u : (G.L a).CoordAlgebra →+* R ⧸ Ideal.span {f}} (hu : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LiftsAlong hA (G.πA a) (G.sE a) f u)
    (s : (G.L a).doubleChart.zc.A) : ∃ xb : (G.L a).doubleChart.D.Rb,
      CorrespondModUniformizer TD (G.L a).doubleChart.g (G.L a).doubleChart.hb (TD.ι (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement (G.L a).doubleChart.zc s)) xb ∧
      u (ofChartAlgebra p (G.L a).doubleChart.zc (G.L a).doubleChart.P.J (G.L a).doubleChart.P.numUnmatched s) =
        Ideal.Quotient.mk _ ⟨G.ib (xb : TD.Kb), hA (G.hRb a xb)⟩ := by
  obtain ⟨xb, hc⟩ := exists_correspondModUniformizer (G.L a).doubleChart hC (embedding_mem_affineRing (G.L a).doubleChart s)
  exact ⟨xb, hc, lift_apply_eq_mk_tiltEmbedding G a hA hu _ xb ((G.L a).doubleChart.q_S s xb hc)⟩

theorem exists_lift_apply_coordinate_eq_mk_tiltEmbedding (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CorrespondenceCalculus Vp Λ kb) (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartGeometry TD ek F₀ N X' V KY) (a : Fin G.m) {R : Subalgebra kb KY}
    (hA : G.A a ≤ R) {f : R} {u : (G.L a).CoordAlgebra →+* R ⧸ Ideal.span {f}} (hu : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LiftsAlong hA (G.πA a) (G.sE a) f u)
    (k : Fin TD.r) : ∃ (Lk : TD.Kh) (Lb : (G.L a).doubleChart.D.Rb), CorrespondModUniformizer TD (G.L a).doubleChart.g (G.L a).doubleChart.hb Lk Lb ∧
      TD.ι (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.componentEquation (G.L a).doubleChart.zc (G.L a).doubleChart.P.J (G.L a).doubleChart.P.componentLabel k) * Lk = TD.coord k ∧
      u (torsorVar p (G.L a).doubleChart.zc.C (G.L a).doubleChart.P.J (G.L a).doubleChart.P.numUnmatched ((G.L a).doubleChart.P.componentLabel k)) =
        Ideal.Quotient.mk _ ⟨G.ib (Lb : TD.Kb), hA (G.hRb a Lb)⟩ := by
  obtain ⟨Lk, Lb, hc, hx, hq⟩ := exists_correspondModUniformizer_componentEquation_mul (G.L a).doubleChart hC k
  exact ⟨Lk, Lb, hc, hx, lift_apply_eq_mk_tiltEmbedding G a hA hu _ Lb hq⟩

theorem uniformizer_eq_tiltEmbedding_prod (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartGeometry TD ek F₀ N X' V KY) (a : Fin G.m) :
    (G.πA a : KY) = G.ib (∏ k, TD.tiltCoord k ^ TD.α k) := by
  rw [(G.hπA a).2, map_prod]
  push_cast
  simp only [G.hXA, map_pow]

theorem isUnit_tiltEmbedding_tiltDenominator (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartGeometry TD ek F₀ N X' V KY) (a : Fin G.m) {R : Subalgebra kb KY} (hA : G.A a ≤ R) :
    IsUnit (⟨G.ib ((G.L a).doubleChart.hb : TD.Kb), hA (G.hRb a ⟨_, coe_mem_tiltAffineRing (G.L a).doubleChart (G.L a).doubleChart.hb⟩)⟩ : R) := by
  refine IsUnit.of_mul_eq_one (a := (⟨G.ib ((G.L a).doubleChart.hb : TD.Kb), hA (G.hRb a ⟨_, coe_mem_tiltAffineRing (G.L a).doubleChart (G.L a).doubleChart.hb⟩)⟩ : R)) ⟨G.ib ((G.L a).doubleChart.hb : TD.Kb)⁻¹,
    hA (G.hRb a ⟨_, inv_tiltDenominator_mem_tiltAffineRing (G.L a).doubleChart⟩)⟩ (Subtype.ext ?_)
  push_cast
  rw [← map_mul, mul_inv_cancel₀ (G.L a).doubleChart.hb_ne, map_one]

theorem mk_mul_eq_of_mul_eq_of_correspondModUniformizer (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CorrespondenceCalculus Vp Λ kb) (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartGeometry TD ek F₀ N X' V KY) (i i' : Fin G.m) {R : Subalgebra kb KY}
    (hi : G.A i ≤ R) (hi' : G.A i' ≤ R) {x₁ x₂ y₁ y₂ : TD.Kh} {a₁ a₂ b₁ b₂ : TD.Kb}
    (m₁ : G.ib a₁ ∈ R) (m₂ : G.ib a₂ ∈ R) (m₃ : G.ib b₁ ∈ R) (m₄ : G.ib b₂ ∈ R)
    (c₁ : CorrespondModUniformizer TD ((G.L i).doubleChart.g * (G.L i').doubleChart.g) ((G.L i).doubleChart.hb * (G.L i').doubleChart.hb) x₁ a₁)
    (c₂ : CorrespondModUniformizer TD ((G.L i).doubleChart.g * (G.L i').doubleChart.g) ((G.L i).doubleChart.hb * (G.L i').doubleChart.hb) x₂ a₂)
    (c₃ : CorrespondModUniformizer TD ((G.L i).doubleChart.g * (G.L i').doubleChart.g) ((G.L i).doubleChart.hb * (G.L i').doubleChart.hb) y₁ b₁)
    (c₄ : CorrespondModUniformizer TD ((G.L i).doubleChart.g * (G.L i').doubleChart.g) ((G.L i).doubleChart.hb * (G.L i').doubleChart.hb) y₂ b₂)
    (he : x₁ * x₂ = y₁ * y₂) :
    Ideal.Quotient.mk (Ideal.span {(⟨G.πA i, hi (G.πA i).2⟩ : R)}) ⟨G.ib a₁, m₁⟩ * Ideal.Quotient.mk _ ⟨G.ib a₂, m₂⟩ =
      Ideal.Quotient.mk _ ⟨G.ib b₁, m₃⟩ * Ideal.Quotient.mk _ ⟨G.ib b₂, m₄⟩ := by
  obtain ⟨n, c, e⟩ := exists_sub_mul_pow_eq_of_correspondModUniformizer hC (residueEquiv_mk_mul (G.L i).doubleChart.hκ (G.L i').doubleChart.hκ)
    (by push_cast; exact mul_ne_zero (G.L i).doubleChart.hb_ne (G.L i').doubleChart.hb_ne)
    (by push_cast; exact mul_ne_zero (G.L i).doubleChart.g_ne (G.L i').doubleChart.g_ne) c₁ c₂ c₃ c₄ he
  have mH := hi (G.hRb i ⟨_, coe_mem_tiltAffineRing (G.L i).doubleChart ((G.L i).doubleChart.hb * (G.L i').doubleChart.hb)⟩)
  have hu : IsUnit (⟨_, mH⟩ : R) := by
    have h2 : (⟨_, mH⟩ : R) = ⟨G.ib ((G.L i).doubleChart.hb : TD.Kb), hi (G.hRb i ⟨_, coe_mem_tiltAffineRing (G.L i).doubleChart (G.L i).doubleChart.hb⟩)⟩ *
        ⟨G.ib ((G.L i').doubleChart.hb : TD.Kb), hi' (G.hRb i' ⟨_, coe_mem_tiltAffineRing (G.L i').doubleChart (G.L i').doubleChart.hb⟩)⟩ :=
      Subtype.ext (by push_cast; rw [map_mul])
    rw [h2]
    exact (isUnit_tiltEmbedding_tiltDenominator G i hi).mul (isUnit_tiltEmbedding_tiltDenominator G i' hi')
  exact mk_mul_eq_mk_mul_of_sub_mul_pow_eq_mul G.ib ⟨G.πA i, hi (G.πA i).2⟩ _ (uniformizer_eq_tiltEmbedding_prod G i) m₁ m₂ m₃ m₄ mH hu
    (hi (G.hRb i ⟨_, coe_mem_tiltAffineRing (G.L i).doubleChart c⟩)) n e

end

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem sectionLiftsCompatibleEquations_of_correspondenceCalculus (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] (hC : CorrespondenceCalculus.{u} Vp Λ kb) : SectionLiftsCompatibleEquations.{u} Vp Λ kb := by
  intro red mt t K₀ KV _ _ _ _ _ _ _ _ l FV TD ek F₀ N X' V KY _ _ G _ _ _ _ _ _ _ _ _ _ _ _ _ i i' R hi hi' _ _ _
    u u' hu hu'
  have w1 : ∀ {x : TD.Kh} {xb : TD.Kb}, CorrespondModUniformizer TD (G.L i).doubleChart.g (G.L i).doubleChart.hb x xb →
      CorrespondModUniformizer TD ((G.L i).doubleChart.g * (G.L i').doubleChart.g) ((G.L i).doubleChart.hb * (G.L i').doubleChart.hb) x xb := fun h =>
    correspondModUniformizer_mul_right hC (G.L i).doubleChart.hκ (G.L i').doubleChart.hκ (G.L i).doubleChart.hb_ne (G.L i).doubleChart.g_ne h
  have w2 : ∀ {x : TD.Kh} {xb : TD.Kb}, CorrespondModUniformizer TD (G.L i').doubleChart.g (G.L i').doubleChart.hb x xb →
      CorrespondModUniformizer TD ((G.L i).doubleChart.g * (G.L i').doubleChart.g) ((G.L i).doubleChart.hb * (G.L i').doubleChart.hb) x xb := fun h =>
    correspondModUniformizer_mul_left hC (G.L i).doubleChart.hκ (G.L i').doubleChart.hκ (G.L i').doubleChart.hb_ne (G.L i').doubleChart.g_ne h
  refine ⟨?_, ?_⟩
  · intro s₁ d₁ s₂ d₂ hs
    obtain ⟨a1, c1, v1⟩ := exists_lift_apply_chartElement_eq_mk_tiltEmbedding hC G i hi hu s₁
    obtain ⟨a2, c2, v2⟩ := exists_lift_apply_chartElement_eq_mk_tiltEmbedding hC G i' hi' hu' d₂
    obtain ⟨b1, c3, v3⟩ := exists_lift_apply_chartElement_eq_mk_tiltEmbedding hC G i' hi' hu' s₂
    obtain ⟨b2, c4, v4⟩ := exists_lift_apply_chartElement_eq_mk_tiltEmbedding hC G i hi hu d₁
    rw [v1, v2, v3, v4]
    exact mk_mul_eq_of_mul_eq_of_correspondModUniformizer hC G i i' hi hi' _ _ _ _ (w1 c1) (w2 c2) (w2 c3) (w1 c4) (by rw [← map_mul, ← map_mul, hs])
  · intro k s₁ d₁ hs
    obtain ⟨L1, Lb1, cl1, hx1, vl1⟩ := exists_lift_apply_coordinate_eq_mk_tiltEmbedding hC G i hi hu k
    obtain ⟨L2, Lb2, cl2, hx2, vl2⟩ := exists_lift_apply_coordinate_eq_mk_tiltEmbedding hC G i' hi' hu' k
    obtain ⟨xs, cs, vs⟩ := exists_lift_apply_chartElement_eq_mk_tiltEmbedding hC G i hi hu s₁
    obtain ⟨xd, cd, vd⟩ := exists_lift_apply_chartElement_eq_mk_tiltEmbedding hC G i hi hu d₁
    rw [vl2, vd, vl1, vs]
    have hX : TD.coord k ≠ 0 := coord_ne_zero TD k
    have h1 := congrArg TD.ι hs
    rw [map_mul, map_mul] at h1
    have h2 : TD.coord k * (L2 * TD.ι (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement (G.L i).doubleChart.zc d₁)) = TD.coord k * (L1 * TD.ι (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement (G.L i).doubleChart.zc s₁)) := by
      linear_combination (-(L1 * L2)) * h1 - (L2 * TD.ι (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement (G.L i).doubleChart.zc d₁)) * hx1 +
        (L1 * TD.ι (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.chartElement (G.L i).doubleChart.zc s₁)) * hx2
    exact mk_mul_eq_of_mul_eq_of_correspondModUniformizer hC G i i' hi hi' _ _ _ _ (w2 cl2) (w1 cd) (w1 cl1) (w1 cs) (mul_left_cancel₀ hX h2)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CompatibleSectionLifts

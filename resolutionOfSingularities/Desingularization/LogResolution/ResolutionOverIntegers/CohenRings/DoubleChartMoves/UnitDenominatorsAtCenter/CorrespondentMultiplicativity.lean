import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.UniformizerCorrespondenceConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.CorrespondenceModUniformizer
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CenterOfChartLift

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltField UntiltRing untiltNorm untiltFieldNorm UntiltFieldIsValued UntiltNormIsValuation)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace UnitRelationReading

theorem mul_sub_mem_span_of_unit_relations {O : Type u} [CommRing O] (yb yb₂ yb₃ u u' B B₂ B₃ C π : O) (m m₂ m₃ : ℕ)
    (hu : IsUnit u) (hu' : IsUnit u') (h1 : yb * u ^ m = B) (h2 : yb₂ * u' ^ m₂ = B₂) (h3 : yb₃ * u' ^ m₃ = B₃)
    (hE : B * B₂ * u' ^ m₃ - B₃ * u ^ m * u' ^ m₂ = C * π) : yb * yb₂ - yb₃ ∈ Ideal.span {π} := by
  obtain ⟨U, hU⟩ := (hu.pow m).mul (hu'.pow (m₂ + m₃))
  have hd : (yb * yb₂ - yb₃) * (U : O) = C * π := by
    rw [hU, ← hE, ← h1, ← h2, ← h3]; ring
  refine Ideal.mem_span_singleton'.2 ⟨C * ((U⁻¹ : Oˣ) : O), ?_⟩
  calc C * ((U⁻¹ : Oˣ) : O) * π = (C * π) * ((U⁻¹ : Oˣ) : O) := by ring
    _ = yb * yb₂ - yb₃ := by rw [← hd, mul_assoc, Units.mul_inv, mul_one]

end UnitRelationReading

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
  {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ}
  {FV : EquivariantBoundaryVariety Λ KV l} {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t} {F₀ : InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}

namespace UnitRelationReading

theorem le_tiltAffineRing (CD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek) : TD.AAb ≤ CD.D.Rb := by
  rw [CD.hRb]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartCoordinates.le_adjoinInverse _ _

theorem isUnit_inclusion_tiltDenominator (CD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek) : IsUnit (Subalgebra.inclusion (le_tiltAffineRing CD) CD.hb) := by
  have hm : (CD.hb : TD.Kb)⁻¹ ∈ CD.D.Rb := by rw [CD.hRb]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartCoordinates.inv_mem_adjoinInverse _ _
  refine IsUnit.of_mul_eq_one ⟨_, hm⟩ (Subtype.ext ?_)
  show (CD.hb : TD.Kb) * (CD.hb : TD.Kb)⁻¹ = 1
  exact mul_inv_cancel₀ CD.hb_ne

theorem apply_mul_pow_tiltDenominator_eq (CD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek) (ψ : CD.D.Rb →+* O) (xb : CD.D.Rb) (b : TD.AAb) (m : ℕ)
    (h : (xb : TD.Kb) * (CD.hb : TD.Kb) ^ m = b) :
    ψ xb * ψ (Subalgebra.inclusion (le_tiltAffineRing CD) CD.hb) ^ m = ψ (Subalgebra.inclusion (le_tiltAffineRing CD) b) := by
  rw [← map_pow, ← map_mul]
  congr 1
  exact Subtype.ext h

end UnitRelationReading

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CenterOfChartLift.UnitRelationReading in
theorem correspondentsMulAgree (L L' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CenterOfChartLift.CorrespondentsMulAgree L L' := by
  intro φ φ' hag x x₂ x₃ xb xb₂ xb₃ hx h1 h2 h3
  obtain ⟨m, a, b, ha, hbb, hk⟩ := h1
  obtain ⟨m₂, a₂, b₂, ha₂, hbb₂, hk₂⟩ := h2
  obtain ⟨m₃, a₃, b₃, ha₃, hbb₃, hk₃⟩ := h3
  let ψ : TD.AAb →+* O := φ.comp (Subalgebra.inclusion (le_tiltAffineRing L.doubleChart)).toRingHom
  have hψ : ∀ y, ψ y = φ (Subalgebra.inclusion (le_tiltAffineRing L.doubleChart) y) := fun y => rfl
  have hψ' : ∀ y, ψ y = φ' (Subalgebra.inclusion (le_tiltAffineRing L'.doubleChart) y) := fun y => hag y _ _ rfl rfl
  have hA : a * a₂ * L'.doubleChart.g ^ m₃ = a₃ * L.doubleChart.g ^ m * L'.doubleChart.g ^ m₂ := by
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
    rw [← ha, ← ha₂, ← ha₃, ← hx]; ring
  have hB : Ideal.Quotient.mk (Ideal.span {∏ i, TD.XbA i ^ TD.α i})
        (b * b₂ * L'.doubleChart.hb ^ m₃) = Ideal.Quotient.mk _ (b₃ * L.doubleChart.hb ^ m * L'.doubleChart.hb ^ m₂) := by
    have h := congrArg (fun z => TD.residueEquiv (Ideal.Quotient.mk _ z)) hA
    simp only [map_mul, map_pow] at h ⊢
    rw [hk, hk₂, hk₃, L.doubleChart.hκ, L'.doubleChart.hκ] at h
    exact h
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 hB)
  have hπ : Subalgebra.inclusion (le_tiltAffineRing L.doubleChart) (∏ i, TD.XbA i ^ TD.α i) = L.doubleChart.D.πRb :=
    Subtype.ext (by rw [ReductionModUniformizer.coe_uniformizer_eq_prod_coord_pow]; simp)
  refine mul_sub_mem_span_of_unit_relations (φ xb) (φ' xb₂) (φ' xb₃) (ψ L.doubleChart.hb) (ψ L'.doubleChart.hb) (ψ b) (ψ b₂) (ψ b₃) (ψ c) (φ L.doubleChart.D.πRb)
    m m₂ m₃ ((isUnit_inclusion_tiltDenominator L.doubleChart).map φ) (by rw [hψ']; exact (isUnit_inclusion_tiltDenominator L'.doubleChart).map φ')
    (apply_mul_pow_tiltDenominator_eq L.doubleChart φ xb b m hbb) (by rw [hψ', hψ']; exact apply_mul_pow_tiltDenominator_eq L'.doubleChart φ' xb₂ b₂ m₂ hbb₂)
    (by rw [hψ', hψ']; exact apply_mul_pow_tiltDenominator_eq L'.doubleChart φ' xb₃ b₃ m₃ hbb₃) ?_
  rw [← hπ, ← hψ, ← map_mul ψ c, hc]
  simp only [map_sub, map_mul, map_pow]

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CenterOfChartLift

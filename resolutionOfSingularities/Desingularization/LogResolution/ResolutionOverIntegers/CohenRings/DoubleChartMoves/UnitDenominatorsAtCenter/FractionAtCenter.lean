import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.UniformizerCorrespondenceConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.CorrespondenceModUniformizer
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.FractionsOfLocalization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltField UntiltRing untiltNorm untiltFieldNorm UntiltFieldIsValued UntiltNormIsValuation)

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem le_localization (A : Subalgebra Λ K) (P : Ideal A) : A ≤ localizationAt A P := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem coe_ne_zero_of_not_mem {A : Subalgebra Λ K} {P : Ideal A} {b : A} (hb : b ∉ P) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem exists_eq_div_of_mem_localization {A : Subalgebra Λ K} {P : Ideal A} (hp : P.IsPrime) {x : K} (hx : x ∈ localizationAt A P) :
    ∃ a b : A, b ∉ P ∧ x = a / b := by
  have h1 : (1 : A) ∉ P := (Ideal.ne_top_iff_one P).1 hp.ne_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
    · exact ⟨1, b, hb, by simp⟩
  | algebraMap r => exact ⟨algebraMap Λ A r, 1, h1, by simp⟩
  | add x y _ _ a b =>
    obtain ⟨a, s, hs, rfl⟩ := a
    obtain ⟨b, t, ht, rfl⟩ := b
    exact ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
      push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]⟩
  | mul x y _ _ a b =>
    obtain ⟨a, s, hs, rfl⟩ := a
    obtain ⟨b, t, ht, rfl⟩ := b
    exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by push_cast; rw [div_mul_div_comm]⟩

theorem isUnit_localization_of_not_mem {A : Subalgebra Λ K} {P : Ideal A} {b : A} (hb : b ∉ P) : IsUnitIn (localizationAt A P) (b : K) :=
  ⟨le_localization _ P b.2, coe_ne_zero_of_not_mem hb, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.FractionsOfLocalization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CenterOfChartLift

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltField UntiltRing untiltNorm untiltFieldNorm UntiltFieldIsValued UntiltNormIsValuation)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Vp : PerfectCompleteValuation p O} {Λ : Type u} [CommRing Λ] {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀]
  [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} {F₀ : InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}

theorem existsFractionAtCenter : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CenterOfChartLift.ExistsFractionWithUnitDenominatorAtCenter (Vp := Vp) (F₀ := F₀) (X' := X') (V := V) := by
  intro c P R hR hc a ha
  obtain ⟨q, hq, rfl⟩ := hR
  obtain ⟨x, d, hd, hxd⟩ := FractionsOfLocalization.exists_eq_div_of_mem_localization hq ha
  refine ⟨d, x, ?_, ?_⟩
  · rw [hxd, mul_div_cancel₀ _ (FractionsOfLocalization.coe_ne_zero_of_not_mem hd)]
  · have hU := FractionsOfLocalization.isUnit_localization_of_not_mem hd
    obtain ⟨hle, hlt⟩ := hc.2 _ hU.1
    exact le_antisymm hle (not_lt.1 fun h => (hlt.1 h) hU)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CenterOfChartLift

import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.UntiltFields.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.BaseElementsUnitDenominator
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GradedPieceMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators

namespace PointSeminormEvaluation

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase)

universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {m : ℕ} {t : Fin m → k}

theorem isUnitIn_or_isUnitIn_of_isUnitIn_add (Q : UntiltPoint Vp k K' t) : ∀ x ∈ Q.R, ∀ y ∈ Q.R, IsUnitIn Q.R (x + y) → IsUnitIn Q.R x ∨ IsUnitIn Q.R y := by
  intro x hx y hy h
  by_contra hc
  push Not at hc
  have h1 := (Q.ker ⟨x, hx⟩).2 hc.1
  have h2 := (Q.ker ⟨y, hy⟩).2 hc.2
  have h3 : Q.η ⟨x + y, Q.R.add_mem hx hy⟩ = 0 := by
    have : (⟨x + y, Q.R.add_mem hx hy⟩ : Q.R) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [this, map_add, h1, h2, add_zero]
  exact (Q.ker _).1 h3 h

theorem isUnitIn_var_of_one_mem_boundaryIdeal {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} (X' : FrameOverBase F₀ l K') (Q : UntiltPoint Vp k K' t) (hQX : Q.R ∈ X'.F.X)
    (h1 : (1 : K') ∈ X'.F.π Q.R) (i : Fin l) : IsUnitIn Q.R (X'.v i) := by
  by_contra hv
  exact Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.isUnitIn_var_of_mem_space X' hQX (isUnitIn_or_isUnitIn_of_isUnitIn_add Q) h1 i hv

theorem exists_eq_div_of_algebraMap_mem_support {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} (X' : FrameOverBase F₀ l K') (cB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p F₀.π F₀.X)
    (Q : UntiltPoint Vp k K' t) (hQX : Q.R ∈ X'.F.X) (h1 : (1 : K') ∈ X'.F.π Q.R)
    (hcB : ∀ a ∈ cB.A, algebraMap K K' a ∈ Q.R) (y : K) (hy : algebraMap K K' y ∈ Q.R) :
    ∃ a b : cB.A, IsUnitIn Q.R (algebraMap K K' (b : K)) ∧ y = (a : K) / (b : K) := by
  have hloc := isUnitIn_or_isUnitIn_of_isUnitIn_add Q
  have := Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseFractions.isLocalRing_of_isUnitIn_add hloc
  have hw : Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.trivialSeminorm Q.R hloc ∈ X'.F.tube X'.F.X :=
    ⟨hQX, h1, Q.R, hQX, Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.trivialSeminorm_isCentredAt Q.R hloc⟩
  obtain ⟨-, w₀, hres, hw₀, -⟩ := (X'.tube _).1 hw
  have hdX : comapBase (K := K) Q.R ∈ F₀.X := by
    have e : w₀.R = comapBase (K := K) Q.R := hres.1
    rw [← e]; exact hw₀.1
  have hq := Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseFractions.comapMaximalIdeal_isPrime cB.A Q.R hcB
  have heq := Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.eq_of_dominates F₀ hdX (cB.sub ⟨_, hq, rfl⟩) (Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseFractions.comapBase_isUnitIn_or_of_isUnitIn_add hloc)
    (Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseFractions.dominates_localizationAt_comapMaximalIdeal cB.A Q.R hcB)
  have hy' : y ∈ localizationAt cB.A (Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseFractions.comapMaximalIdeal cB.A Q.R hcB) := by
    rw [heq]; exact Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseFractions.mem_comapBase_iff.2 hy
  obtain ⟨a, b, hb, e⟩ := (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TrivialSeminorm.mem_localizationAt_iff hq).1 hy'
  exact ⟨a, b, Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.BaseFractions.not_mem_comapMaximalIdeal_iff.1 hb, e⟩

end

end PointSeminormEvaluation

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TorusOrbitGenerators

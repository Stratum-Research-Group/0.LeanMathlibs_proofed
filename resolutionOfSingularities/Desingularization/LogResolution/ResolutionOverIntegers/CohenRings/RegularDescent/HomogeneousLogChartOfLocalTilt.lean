import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.HomogeneousPBasisSpreading
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.HomogeneousPBasisAway
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.StrictLogChartWithCofactor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BlowupModelResidueCharacteristic
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.OpenLoci
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialGrading
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafProperties
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData
namespace HomogeneousPBasis

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation

theorem isHomogeneous_of_map_eq_span_homogeneous {A Rl σ : Type*} [CommRing A] [CommRing Rl] [Algebra A Rl] [SetLike σ A]
    [AddSubmonoidClass σ A] {j : ℕ} (𝒜 : (Fin j → ℤ) → σ) [GradedRing 𝒜] (q : Ideal A) [hq : q.IsPrime]
    [IsLocalization.AtPrime Rl q] {r : ℕ} (x : Fin r → A) (dx : Fin r → Fin j → ℤ) (hxd : ∀ i, x i ∈ 𝒜 (dx i))
    (hxq : ∀ i, x i ∈ q) (hmax : q.map (algebraMap A Rl) = Ideal.span (Set.range fun i => algebraMap A Rl (x i))) :
    q.IsHomogeneous 𝒜 := by
  classical
  have hs : (q.homogeneousCore 𝒜).toIdeal.IsPrime := isPrime_largestHomogeneousSubideal 𝒜 hq
  have hle : (q.homogeneousCore 𝒜).toIdeal ≤ q := Ideal.homogeneousCore'_le 𝒜 q
  have hxs : Ideal.span (Set.range x) ≤ (q.homogeneousCore 𝒜).toIdeal := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨dx i, hxd i⟩ (hxq i)
  have hge : q ≤ (q.homogeneousCore 𝒜).toIdeal := by
    intro a ha
    have h1 : algebraMap A Rl a ∈ (Ideal.span (Set.range x)).map (algebraMap A Rl) := by
      rw [Ideal.map_span, ← Set.range_comp]
      have e : Set.range (⇑(algebraMap A Rl) ∘ x) = Set.range fun i => algebraMap A Rl (x i) := rfl
      rw [e, ← hmax]
      exact Ideal.mem_map_of_mem _ ha
    obtain ⟨⟨⟨b, hb⟩, s⟩, hab⟩ := (IsLocalization.mem_map_algebraMap_iff q.primeCompl Rl).1 h1
    have h0 : algebraMap A Rl (a * s - b) = 0 := by rw [map_sub, map_mul, hab, sub_self]
    obtain ⟨s', hs'⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl Rl _).1 h0
    have hm : ((s' : A) * s) * a ∈ (q.homogeneousCore 𝒜).toIdeal := by
      have e2 : ((s' : A) * s) * a = (s' : A) * b := by linear_combination hs'
      rw [e2]
      exact Ideal.mul_mem_left _ _ (hxs hb)
    rcases hs.mem_or_mem hm with h | h
    · exfalso
      rcases hq.mem_or_mem (hle h) with h' | h'
      · exact s'.2 h'
      · exact s.2 h'
    · exact h
  have heq : q = (q.homogeneousCore 𝒜).toIdeal := le_antisymm hge hle
  rw [heq]
  exact (q.homogeneousCore 𝒜).isHomogeneous

theorem pBasisSpreadsHomogeneous : PBasisSpreadsHomogeneous.{u} := by
  intro p _ κ _ C _ _ _ _ hF j ℬ _ P _ D t w ht hP
  exact exists_homogeneous_isPBasisOfRing_away p hF ℬ P t w ht hP

theorem homogeneousLogChartExistsAtPrime_of_localTiltExists {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] (hHomLocalTilt : HomogeneousLocalTiltExists Λ)
    (hK2 : ∀ (p : ℕ) [Fact p.Prime], PBasisOfRegularLocalRing.{u} p) (hReg : ∀ (p : ℕ) [Fact p.Prime], KunzRegularity.{u} p) :
    HomogeneousLogChartExistsAtPrime Λ :=
  homogeneousLogChartExistsAtPrime_of_pBasisSpreads pBasisSpreadsHomogeneous hHomLocalTilt hK2 hReg

end HomogeneousPBasis
end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

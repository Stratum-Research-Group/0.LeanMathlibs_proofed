import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.PBasisRingHomUniqueness
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedCoordinateUniqueness

variable {K : Type u} [Field K]

def PlainMvPowerSeries (σ : Type) (K : Type u) [Field K] : Type u := MvPowerSeries σ K

noncomputable instance instCommRingPlainMvPowerSeries {σ : Type} : CommRing (PlainMvPowerSeries σ K) :=
  inferInstanceAs (CommRing (MvPowerSeries σ K))

section

theorem exists_ringHom_of_isPBasisOfRing_comp_equiv {p : ℕ} [Fact p.Prime] [CharP K p] {ι σ : Type} [Finite σ] {d : ℕ} (x : ι → K) (g : Fin d ≃ ι)
    (hx : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasisOfRing p (x ∘ g)) (w : ι → MvPowerSeries σ K) (hw : ∀ i, constantCoeff (w i) = x i) :
    ∃ q : K →+* MvPowerSeries σ K, (∀ f, constantCoeff (q f) = f) ∧ ∀ i, q (x i) = w i := by
  obtain ⟨q, hq0, hqx⟩ := exists_ringHom_of_isPBasisOfRing (x ∘ g) hx (w ∘ g) (fun i => hw (g i))
  refine ⟨q, hq0, fun i => ?_⟩
  have h := hqx (g.symm i)
  simpa using h

def coordIndexEquiv {r : ℕ} (C : MixedCoordinates K r) : Fin (r + (C.m + C.e)) ≃ Fin r ⊕ Fin C.m ⊕ Fin C.e :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)

theorem finCoords_eq_allCoords_comp {r : ℕ} (C : MixedCoordinates K r) : C.finCoords = C.allCoords ∘ coordIndexEquiv C := by
  funext i
  rfl

theorem exists_ringHom_of_mixedCoordsIsPBasis {κ : Type u} [Field κ] [Desingularization.LogResolution.FFiniteCharPos κ] [Algebra κ K] {r : ℕ} (C : MixedCoordinates K r) (hC : MixedCoordsIsPBasis κ C)
    {σ : Type} [Finite σ] (w : Fin r ⊕ Fin C.m ⊕ Fin C.e → MvPowerSeries σ K)
    (hw : ∀ j, constantCoeff (w j) = C.allCoords j) :
    ∃ q : K →+* MvPowerSeries σ K, (∀ f, constantCoeff (q f) = f) ∧ ∀ j, q (C.allCoords j) = w j := by
  obtain ⟨hp, hc⟩ := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt κ (Desingularization.LogResolution.FFiniteCharPos.pos (k := κ))
  have : Fact (ringExpChar κ).Prime := ⟨hp⟩
  have : CharP K (ringExpChar κ) := charP_of_injective_algebraMap (algebraMap κ K).injective _
  have hx : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasisOfRing (ringExpChar κ) (C.allCoords ∘ coordIndexEquiv C) := by
    rw [← finCoords_eq_allCoords_comp]
    exact hC
  exact exists_ringHom_of_isPBasisOfRing_comp_equiv C.allCoords (coordIndexEquiv C) hx w hw

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedCoordinateUniqueness

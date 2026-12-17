import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.QuasiExcellentResolution

def pthPowers (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] : Subfield κ :=
  (frobenius κ p).fieldRange

def IsPBasis (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] {e : ℕ} (s : Fin e → κ) :
    Prop :=
  LinearIndependent (pthPowers p κ) (fun α : Fin e → Fin p => ∏ i, s i ^ (α i : ℕ)) ∧
    Submodule.span (pthPowers p κ) (Set.range (fun α : Fin e → Fin p => ∏ i, s i ^ (α i : ℕ))) = ⊤

def HasFinitePBasis (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] : Prop :=
  ∃ (e : ℕ) (s : Fin e → κ), IsPBasis p κ s

def IsFiniteOverPthPowers (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] : Prop :=
  FiniteDimensional (pthPowers p κ) κ

noncomputable def primeAndVariablesIdeal (p : ℕ) (O : Type u) [CommRing O] (m : ℕ) : Ideal (MvPowerSeries (Fin m) O) :=
  Ideal.span (insert (p : MvPowerSeries (Fin m) O) (Set.range (MvPowerSeries.X : Fin m → _)))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.QuasiExcellentResolution

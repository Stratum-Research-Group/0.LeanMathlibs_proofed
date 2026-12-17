import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.StableConvergentModels
import Desingularization.LogResolution.UniformizationStates.DivisionData
import Desingularization.LogResolution.FFiniteResolution.FrobeniusFinite.PerfectPrimeField
import Desingularization.LogResolution.FFiniteResolution.FrobeniusFinite.PrimeSubfield
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

section
variable (p : ℕ) [Fact p.Prime] {K : Type u} [Field K] [CharP K p]

def toSubalgebraPrimeSubfield (A : Subring K) : Subalgebra (⊥ : Subfield K) K :=
  { A with
    algebraMap_mem' := fun c => by
      obtain ⟨n, hn⟩ := exists_natCast_eq_of_mem_primeSubfield K p c
      change (c : K) ∈ A
      rw [hn]; exact natCast_mem A n }

end

theorem existsIndexDivisorCharP (p : ℕ) [Fact p.Prime] : ExistsIndexDivisorCharP.{u} p := by
  intro K _ _ v θ ρ c A hS
  let θ' : K →ₐ[(⊥ : Subfield K)] PowerSeries K :=
    { θ with
      commutes' := fun c => by
        obtain ⟨n, hn⟩ := exists_natCast_eq_of_mem_primeSubfield K p c
        have hc : c = (n : (⊥ : Subfield K)) := Subtype.ext (by rw [hn]; simp)
        subst hc
        simp only [map_natCast, RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe] }
  have hco : ∀ m g, Desingularization.LogResolution.AlgClosedValuedFields.familyCoeff θ' m g = powerSeriesCoeff θ m g := fun _ _ => rfl
  have hS' : Desingularization.LogResolution.AlgClosedValuedFields.AlmostIterativeTaylorExpansion v θ' ρ (toSubalgebraPrimeSubfield p A) c :=
    ⟨hS.pos, hS.lt, fun g => by rw [hco]; exact hS.const g, hS.irr, hS.conv, hS.stab, hS.unit, hS.characterDegree,
      hS.nontriv⟩
  obtain ⟨W, hW⟩ := Desingularization.LogResolution.AlgClosedValuedFields.existsDivisionData (k := (⊥ : Subfield K)) (p := p) K v θ' ρ c (toSubalgebraPrimeSubfield p A) hS'
  exact ⟨W, hW⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

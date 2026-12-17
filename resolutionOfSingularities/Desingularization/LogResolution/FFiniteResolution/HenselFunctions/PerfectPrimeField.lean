import Desingularization.LogResolution.LocalMonomialization.ValuationCharts
import Desingularization.LogResolution.FFiniteResolution.FrobeniusFinite.PerfectPrimeField
namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties

theorem charP_bot (K : Type*) [Field K] (p : ℕ) [CharP K p] : CharP (⊥ : Subfield K) p :=
  ⟨fun x => by
    rw [← CharP.cast_eq_zero_iff K p x]
    constructor
    · intro h
      have := congrArg (fun y : (⊥ : Subfield K) => (y : K)) h
      simpa using this
    · intro h
      apply Subtype.ext
      simpa using h⟩

theorem isPerfectPrimeField_bot (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    Desingularization.LogResolution.IsPerfectPrimeField (⊥ : Subfield K) := by
  have hc : CharP (⊥ : Subfield K) p := charP_bot K p
  refine ⟨inferInstance, ?_, ?_⟩
  · intro c
    let _ : Algebra (ZMod p) K := ZMod.algebra K p
    have hb := Subfield.bot_eq_of_zMod_algebra (K := K) p
    have hmem : (c : K) ∈ (algebraMap (ZMod p) K).fieldRange := hb ▸ c.2
    obtain ⟨x, hx⟩ := hmem
    have hc' : c = ((x.val : ℕ) : (⊥ : Subfield K)) := by
      apply Subtype.ext
      have h1 : (((x.val : ℕ) : (⊥ : Subfield K)) : K) = ((x.val : ℕ) : K) :=
        map_natCast (Subfield.subtype (⊥ : Subfield K)) _
      rw [h1, ← hx, ← map_natCast (algebraMap (ZMod p) K), ZMod.natCast_zmod_val]
    rw [hc']
    exact natCast_mem _ _
  · rw [ringChar.eq (⊥ : Subfield K) p]
    exact Fact.out

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties

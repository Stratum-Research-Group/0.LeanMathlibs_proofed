import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AbhyankarInequality.LocalMonomializationReductions
import Desingularization.LogResolution.AbhyankarInequality.SemilinearMaps
import Desingularization.LogResolution.LocalMonomialization.LocalMonomialization
open IntermediateField

universe u
namespace Desingularization.LogResolution.Henselization.FrobeniusPowerComap
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem trdeg_adjoin_range_of_algebraicIndependent {m : ℕ} (t : Fin m → Ω) (ht : AlgebraicIndependent k t) :
    Algebra.trdeg k (adjoin k (Set.range t)) = m := by
  set N := adjoin k (Set.range t) with hN
  let t' : Fin m → N := fun i => ⟨t i, subset_adjoin k _ ⟨i, rfl⟩⟩
  have hind : AlgebraicIndependent k t' := AlgebraicIndependent.of_comp N.val ht
  have htop : IntermediateField.adjoin k (Set.range t') = ⊤ := by
    apply IntermediateField.lift_injective N
    rw [lift_adjoin, lift_top, ← Set.range_comp]; rfl
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range t')) N := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    constructor; intro x
    have hx : x ∈ IntermediateField.adjoin k (Set.range t') := by rw [htop]; trivial
    exact isAlgebraic_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin k (Set.range t'))
  have hb := hind.isTranscendenceBasis_iff_isAlgebraic.2 halg
  have := hb.lift_cardinalMk_eq_trdeg
  simpa using this.symm

end Desingularization.LogResolution.Henselization.FrobeniusPowerComap

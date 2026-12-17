import Foliation.AllRanks.Global.FieldCriterion.TsharpFreeAwayFromFibre

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open KummerCharts Module

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem derivation_moduleFinite_of_fg (C : Subalgebra k E) (hC : C.FG) : Module.Finite C (Derivation k C C) := by
  haveI : Algebra.FiniteType k C := (Subalgebra.fg_iff_finiteType C).1 hC
  haveI : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  haveI : Module.Finite C (Ω[C⁄k]) := inferInstance
  haveI : Module.Finite C (Ω[C⁄k] →ₗ[C] C) := inferInstance
  exact Module.Finite.equiv (KaehlerDifferential.linearMapEquivDerivation k C)

theorem tsharp_moduleFinite (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (C : Subalgebra k E)
    (hC : C.FG) (P : Set E) : Module.Finite C (InvariantIdeals.foliationLogDerivations K F C P) := by
  haveI : Algebra.FiniteType k C := (Subalgebra.fg_iff_finiteType C).1 hC
  haveI : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  haveI := derivation_moduleFinite_of_fg C hC
  exact Module.Finite.of_injective (InvariantIdeals.foliationLogDerivations K F C P).subtype Subtype.val_injective

theorem kummerChart_fg (K : IntermediateField k E) (A : Subalgebra k E) (piA : Ideal A) {r' t : ℕ}
    (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) (hD : IsKummerDatum K A piA G m h e) :
    (kummerChart K A G m h e).FG := by
  letI : Algebra A (kummerChart K A G m h e) := algebraOfLE (le_kummerChart K A G m h e hD.mem_functionField)
  haveI : Module.Finite A (kummerChart K A G m h e) := kummerChart_moduleFinite K A piA G m h e hD
  haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hD.fg
  haveI : IsScalarTower k A (kummerChart K A G m h e) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.FiniteType A (kummerChart K A G m h e) := inferInstance
  exact (Subalgebra.fg_iff_finiteType _).2 (Algebra.FiniteType.trans (S := A) inferInstance inferInstance)

theorem tsharp_free_away_of_mem_freeLocus_of_fg (K : IntermediateField k E) (F : Submodule K (Derivation k K K))
    (A : Subalgebra k E) (P : Set E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ)
    (hD : IsKummerDatum K A (InvariantIdeals.boundaryIdeal A P) G m h e) (hPA : P ⊆ A)
    (p : Ideal A) [p.IsPrime] (Q₀ : Ideal (kummerChart K A G m h e)) [hQ₀ : Q₀.IsPrime]
    (hQ₀p : Q₀.comap (Subalgebra.inclusion (le_kummerChart K A G m h e hD.mem_functionField)).toRingHom = p)
    (hfree : (⟨Q₀, hQ₀⟩ : PrimeSpectrum (kummerChart K A G m h e)) ∈
      Module.freeLocus (kummerChart K A G m h e) (InvariantIdeals.foliationLogDerivations K F (kummerChart K A G m h e) P)) :
    ∃ f : A, f ∉ p ∧
      Module.Free (Localization.Away (Subalgebra.inclusion (le_kummerChart K A G m h e hD.mem_functionField) f))
        (LocalizedModule.Away (Subalgebra.inclusion (le_kummerChart K A G m h e hD.mem_functionField) f)
          (InvariantIdeals.foliationLogDerivations K F (kummerChart K A G m h e) P)) ∧
      finrank (Localization.Away (Subalgebra.inclusion (le_kummerChart K A G m h e hD.mem_functionField) f))
        (LocalizedModule.Away (Subalgebra.inclusion (le_kummerChart K A G m h e hD.mem_functionField) f)
          (InvariantIdeals.foliationLogDerivations K F (kummerChart K A G m h e) P)) =
        finrank (kummerChart K A G m h e) (InvariantIdeals.foliationLogDerivations K F (kummerChart K A G m h e) P) :=
  tsharp_free_away_of_mem_freeLocus K F A P G m h e hD hPA
    (tsharp_moduleFinite K F _ (kummerChart_fg K A _ G m h e hD) P) p Q₀ hQ₀p hfree

end Foliation.AllRanks.Global.FieldCriterion

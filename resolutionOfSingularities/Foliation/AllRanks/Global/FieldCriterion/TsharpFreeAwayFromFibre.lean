import Foliation.AllRanks.Global.FieldCriterion.SemilocalFreenessSpread
import Foliation.AllRanks.Global.FieldCriterion.TsharpFreeLocusTranslates

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open KummerCharts Module

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isNoetherianRing_subalgebra_of_fg (A : Subalgebra k E) (hA : A.FG) : IsNoetherianRing A := by
  haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hA
  exact Algebra.FiniteType.isNoetherianRing k A

theorem kummerChart_moduleFinite (K : IntermediateField k E) (A : Subalgebra k E) (piA : Ideal A) {r' t : ℕ}
    (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ) (hD : IsKummerDatum K A piA G m h e) :
    @Module.Finite A (kummerChart K A G m h e) _ _
      (@Algebra.toModule _ _ _ _ (algebraOfLE (le_kummerChart K A G m h e hD.mem_functionField))) := by
  letI : Algebra A (kummerChart K A G m h e) := algebraOfLE (le_kummerChart K A G m h e hD.mem_functionField)
  haveI : IsNoetherianRing A := isNoetherianRing_subalgebra_of_fg A hD.fg
  obtain ⟨s, -, hspan⟩ := kummerChart_finite K A piA G m h e hD
  let N : Submodule A E := Submodule.span A (s : Set E)
  haveI : Module.Finite A N := Module.Finite.span_of_finite A s.finite_toSet
  let ι : kummerChart K A G m h e →ₗ[A] N :=
    { toFun := fun c => ⟨c, hspan c c.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective ι (fun c₁ c₂ hc => ?_)
  have h1 := congrArg (fun z : N => (z : E)) hc
  exact Subtype.ext h1

theorem tsharp_free_away_of_mem_freeLocus (K : IntermediateField k E) (F : Submodule K (Derivation k K K))
    (A : Subalgebra k E) (P : Set E) {r' t : ℕ} (G : Fin r' → E) (m : ℕ) (h : Fin t → E) (e : Fin t → ℕ)
    (hD : IsKummerDatum K A (InvariantIdeals.boundaryIdeal A P) G m h e) (hPA : P ⊆ A)
    (hT : Module.Finite (kummerChart K A G m h e) (InvariantIdeals.foliationLogDerivations K F (kummerChart K A G m h e) P))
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
        finrank (kummerChart K A G m h e) (InvariantIdeals.foliationLogDerivations K F (kummerChart K A G m h e) P) := by
  letI : Algebra A (kummerChart K A G m h e) := algebraOfLE (le_kummerChart K A G m h e hD.mem_functionField)
  haveI : Module.Finite A (kummerChart K A G m h e) := kummerChart_moduleFinite K A _ G m h e hD
  haveI : IsNoetherianRing A := isNoetherianRing_subalgebra_of_fg A hD.fg
  haveI : IsNoetherianRing (kummerChart K A G m h e) := IsNoetherianRing.of_finite A (kummerChart K A G m h e)
  haveI := hT
  haveI : Module.FinitePresentation (kummerChart K A G m h e) (InvariantIdeals.foliationLogDerivations K F (kummerChart K A G m h e) P) :=
    Module.finitePresentation_of_finite _ _
  have hinj : ∀ a : A, a ∉ p → algebraMap A (kummerChart K A G m h e) a ≠ 0 := by
    intro a ha h0
    apply ha
    have : (a : E) = 0 := congrArg Subtype.val h0
    rw [show a = 0 from Subtype.ext this]
    exact zero_mem p
  exact exists_free_away_of_primesOver (A := A) (B := kummerChart K A G m h e)
    (InvariantIdeals.foliationLogDerivations K F (kummerChart K A G m h e) P) p hinj (fun Q hQ =>
      tsharp_mem_freeLocus_of_comap_eq hD hPA Q₀ Q.asIdeal (hQ₀p.trans hQ.symm) hfree)

end Foliation.AllRanks.Global.FieldCriterion

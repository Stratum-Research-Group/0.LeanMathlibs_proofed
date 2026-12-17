import Desingularization.CubePatching.CollarCutoff
import Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FrobeniusSurjectiveModP
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.BlowupTowerGerm
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelSpace
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LogPrincipalizationDefs
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.SemistableReduction.Patching.SeeingModelInputs
namespace Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrimeSupplement
section
universe u

section
variable (p : ℕ) [Fact p.Prime]

end

end

section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.maximalIdeal_intLocalizationAtPrime_eq_span (p : ℕ) [Fact p.Prime] :
    IsLocalRing.maximalIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) = Ideal.span {(p : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)} := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IntegerLocalization.primeIdeal p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p), Ideal.map_span,
    Set.image_singleton, map_natCast]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.mixedBase_intLocalizationAtPrime (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IrreducibleAndFrobeniusSurjectiveModP (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) p := by
  refine ⟨(IsDiscreteValuationRing.irreducible_iff_uniformizer _).2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.maximalIdeal_intLocalizationAtPrime_eq_span p),
    fun x => ⟨x, ?_⟩⟩
  let L : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* ZMod p :=
    IsLocalization.lift (M := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IntegerLocalization.primeIdeal p).primeCompl) (g := Int.castRingHom (ZMod p)) (fun n => by
      have hn := n.2
      rw [Ideal.mem_primeCompl_iff, Ideal.mem_span_singleton] at hn
      rw [isUnit_iff_ne_zero]
      intro h0
      exact hn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0))
  have hker : RingHom.ker L ≤ IsLocalRing.maximalIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) :=
    IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top L)
  have hmem : x ^ p - x ∈ RingHom.ker L := by
    rw [RingHom.mem_ker, map_sub, map_pow, ZMod.pow_card, sub_self]
  have := hker hmem
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.maximalIdeal_intLocalizationAtPrime_eq_span, Ideal.mem_span_singleton] at this
  exact this

end

end Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrimeSupplement

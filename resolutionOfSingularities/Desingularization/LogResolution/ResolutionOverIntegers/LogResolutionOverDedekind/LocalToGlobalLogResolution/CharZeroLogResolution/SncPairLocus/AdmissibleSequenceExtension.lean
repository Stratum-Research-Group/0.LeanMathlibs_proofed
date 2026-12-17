import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.AdmissibleSequencePropositions
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

namespace ReachableExtension

theorem exists_extension_isReachableByAdmissibleBlowups (hS : AdmissibleSequenceSmooth.{u}) (hP : ExistsPrincipalTransform.{u})
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (Z : Set X) (ι ι' : Type) (M : ι → X.IdealSheafData) (Ex : List X.IdealSheafData)
    (N₀ : ι' → X.IdealSheafData) (hN : ∀ j, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (N₀ j))
    (t : BlowupSequenceState X ι) (ht : IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial M Ex) t) :
    ∃ N' : ι' → t.W.IdealSheafData, (∀ j, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (N' j)) ∧
      IsReachableByAdmissibleBlowups p Z (BlowupSequenceState.initial (Sum.elim M N₀) Ex) (⟨t.W, t.π, Sum.elim t.M N', t.Ex⟩ : BlowupSequenceState X (ι ⊕ ι')) := by
  induction ht with
  | refl => exact ⟨N₀, hN, Relation.ReflTransGen.refl⟩
  | @tail s t hs hst ih =>
    obtain ⟨N, hNc, hN⟩ := ih
    obtain ⟨h1, h2, h3, -⟩ := hS k X p Z ι M Ex s hs
    obtain ⟨C, f, hf, hC, hZ, hπ, hM, Ex', hEx, hEx'⟩ := hst
    have key : ∀ j, ∃ H' : t.W.IdealSheafData, IsPrincipalTransform f C (N j) H' ∧ Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor H' :=
      fun j => hP k s.W (s.π ≫ p) t.W f C hf hC (N j) (hNc j)
    choose N' hN'1 hN'2 using key
    refine ⟨N', hN'2, Relation.ReflTransGen.tail hN ?_⟩
    refine ⟨C, f, hf, hC, hZ, hπ, ?_, Ex', hEx, hEx'⟩
    rintro (i | j)
    · exact hM i
    · exact hN'1 j

end ReachableExtension

theorem admissibleSequenceCarriesDivisors_of_smooth (hS : AdmissibleSequenceSmooth.{u}) (hP : ExistsPrincipalTransform.{u}) : AdmissibleSequenceCarriesDivisors.{u} := by
  intro k _ _ X p _ _ _ Z ι ι' M Ex t ht N₀ hN
  obtain ⟨N', -, h⟩ := ReachableExtension.exists_extension_isReachableByAdmissibleBlowups hS hP k X p Z ι ι' M Ex N₀ hN t ht
  exact ⟨N', h⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

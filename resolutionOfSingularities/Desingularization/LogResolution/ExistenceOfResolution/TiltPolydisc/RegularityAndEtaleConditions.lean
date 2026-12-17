import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularityAndEtaleConditions
open Polynomial
section
universe u

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsStandardEtaleGenerator : Prop :=
  ∀ (O B K L C : Type u) [CommRing O] [IsDomain O] [IsLocalRing O] [IsIntegrallyClosed O]
    [CommRing B] [IsDomain B] [Algebra O B] [Module.Finite O B] [FaithfulSMul O B]
    [Field K] [Algebra O K] [IsFractionRing O K] [Field L] [Algebra B L] [IsFractionRing B L]
    [Algebra K L] [Algebra O L] [IsScalarTower O K L] [IsScalarTower O B L] [Algebra.IsSeparable K L]
    [Field C] [IsAlgClosed C] [Algebra K C] (VC : ValuationSubring C) (qq : Ideal B),
    qq.IsMaximal →
    (∀ x : O, algebraMap K C (algebraMap O K x) ∈ VC) →
    (∀ x ∈ IsLocalRing.maximalIdeal O, VC.valuation (algebraMap K C (algebraMap O K x)) < 1) →
    (∀ sg₁ sg₂ : L →ₐ[K] C, (∀ b ∈ qq, VC.valuation (sg₁ (algebraMap B L b)) < 1) →
      (∀ b ∈ qq, VC.valuation (sg₂ (algebraMap B L b)) < 1) → sg₁ = sg₂) →
    ∃ (a : B) (f : O[X]), a ∈ qq ∧ f.Monic ∧ aeval a f = 0 ∧
      (∀ g : O[X], aeval a g = 0 → f ∣ g) ∧
      f.map (IsLocalRing.residue O) = X * (X - 1) ^ (f.natDegree - 1) ∧
      aeval a (derivative f) ∉ qq ∧
      ∀ b : B, ∃ n : ℕ, (aeval a (derivative f)) ^ n * b ∈ Algebra.adjoin O {a}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularityDescendsAlongFlat : Prop :=
  ∀ (O O' : Type u) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [CommRing O'] [IsLocalRing O'] [IsNoetherianRing O'] [Algebra O O'] [Module.Flat O O']
    [IsLocalHom (algebraMap O O')],
    Ideal.map (algebraMap O O') (IsLocalRing.maximalIdeal O) = IsLocalRing.maximalIdeal O' →
    Function.Bijective (IsLocalRing.ResidueField.map (algebraMap O O')) →
    IsRegularLocalRing O' → IsRegularLocalRing O

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin (O : Type u) [CommRing O] [IsLocalRing O] (f : O[X]) : Ideal (O[X] ⧸ Ideal.span {f}) :=
  Ideal.map (Ideal.Quotient.mk _) (Ideal.map Polynomial.C (IsLocalRing.maximalIdeal O) ⊔ Ideal.span {X})

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalizationIsFlatUnramified : Prop :=
  ∀ (O : Type u) [CommRing O] [IsLocalRing O] (f : O[X]), f.Monic → 1 ≤ f.natDegree →
    f.map (IsLocalRing.residue O) = X * (X - 1) ^ (f.natDegree - 1) →
    ∃ h : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f).IsPrime,
      letI := h
      ∃ hl : IsLocalHom (algebraMap O (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f))),
      letI := hl
      Module.Flat O (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f)) ∧
      Ideal.map (algebraMap O (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f))) (IsLocalRing.maximalIdeal O) =
        IsLocalRing.maximalIdeal (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f)) ∧
      Function.Bijective (IsLocalRing.ResidueField.map (algebraMap O (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f)))) ∧
      (IsNoetherianRing O → IsNoetherianRing (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f)))

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularityAndEtaleConditions

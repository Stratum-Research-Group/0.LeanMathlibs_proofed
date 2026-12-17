import Desingularization.LogResolution.ThickLocalUniformization.LocalHenselizationDefs
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

def HenselValuesExtendToSubrings : Prop :=
  ∀ (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω] (κ : Subfield Ω) (R : Subring Ω),
    (∀ x ∈ R, ‖x‖ ≤ 1) → ∀ z ∈ henselValues κ R, ∃ (U : Finset Ω) (z₀ : Ω), z₀ ∈ U ∧ (↑U : Set Ω) ⊆ R ∧ ‖z - z₀‖ < 1 ∧
      ∀ (A : Subring Ω) (h : κ.toSubring ≤ A) (_ : (↑U : Set Ω) ⊆ A) (hz : z₀ ∈ A), letI := algebraOfLE h
        ∃ F : (A →+* Ω) → Ω, IsPresentedFunctionWithResidue κ (normLtOneIdeal A) F ⟨z₀, hz⟩ ∧ F A.subtype = z

def IdentityPrinciple {Ω : Type u} [NormedField Ω] (κ : Subfield Ω) (A : Subring Ω) (h : κ.toSubring ≤ A) : Prop :=
  letI := algebraOfLE h
  ∀ F : (A →+* Ω) → Ω, IsHenselFunction κ (normLtOneIdeal A) F → F A.subtype = 0 → ∀ π, IsAdmissible (normLtOneIdeal A) π → F π = 0

def ExistsTwistedRingHomOfHenselValues : Prop :=
  ∀ (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω] (κ : Subfield Ω) (p e : ℕ)
    [Fact p.Prime] [CharP κ p] (t : TaylorDatum κ p e) (A : Subring Ω) (h : κ.toSubring ≤ A), (∀ x ∈ A, ‖x‖ ≤ 1) → IdentityPrinciple κ A h →
    ∀ (D : Type u) [CommRing D] [Algebra κ D] (Hs : Set D), Algebra.adjoin κ Hs = ⊤ → ∀ g : D →+* Ω,
      (∀ d ∈ Hs, g d ∈ henselValues κ A) → IsSmallTwistWithin t (henselValues κ A) (g.comp (algebraMap κ D)) →
      ∀ χ : A →+* Ω, IsAdmissible (normLtOneIdeal A) χ → letI := algebraOfLE h
      ∃ Γ : D →+* Ω, (∀ d, (∃ F, IsHenselFunction κ (normLtOneIdeal A) F ∧ F A.subtype = g d) ∧
          ∀ F, IsHenselFunction κ (normLtOneIdeal A) F → F A.subtype = g d → F χ = Γ d) ∧
        ∃ σ : Fin e → Ω, (∀ b, ‖σ b‖ < 1) ∧ IsTwist t (χ.comp (algebraMap κ A)) σ (Γ.comp (algebraMap κ D))

def HenselValuesDescendFromGaussExtension : Prop :=
  ∀ (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] (κ L : Subfield Ω) (R R' : Subring Ω),
    κ.toSubring ≤ R → IsValuationLocal R → R ≤ L.toSubring → ∀ c : Ω,
    (∀ P : Polynomial Ω, (∀ i, P.coeff i ∈ L) → ∀ i, ‖P.coeff i‖ ≤ ‖P.eval c‖) → ‖c‖ ≤ 1 →
    (∀ x ∈ R', ∃ G H : Polynomial Ω, (∀ i, G.coeff i ∈ R) ∧ (∀ i, H.coeff i ∈ R) ∧ ‖H.eval c‖ = 1 ∧ x = G.eval c / H.eval c) →
    ∀ S : Set Ω, S.Infinite → S ⊆ R → (∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → ‖s - s'‖ = 1) →
    ∀ f ∈ henselValues κ R', f ∈ closure (L : Set Ω) → f ∈ henselValues κ R

end Desingularization.LogResolution.ThickLocalUniformization

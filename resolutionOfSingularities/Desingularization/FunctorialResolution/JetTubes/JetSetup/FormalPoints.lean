import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.FormalTubes.Dilatation
import Desingularization.FunctorialResolution.EquivariantResolution.Defs
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

abbrev ParameterPolynomialRing : Type u := MvPolynomial (Fin S.L ⊕ Unit) k

abbrev parameterVariable : S.ParameterPolynomialRing := MvPolynomial.X (Sum.inr ())

def parameterSubstitution : S.ParameterPolynomialRing →ₐ[k] S.ParameterRing :=
  MvPolynomial.aeval (Sum.elim (fun l => S.ofFraction (S.coefficientMap (MvPolynomial.X l)) +
      MvPolynomial.X none ^ S.M * MvPolynomial.X (some (Sum.inl l))) (fun _ => MvPolynomial.X none))

abbrev LocalizedParameterRing (h : MvPolynomial (Fin S.L) k) : Type u :=
  Localization.Away (MvPolynomial.rename Sum.inl h : S.ParameterPolynomialRing)

def dilatationCenter (h : MvPolynomial (Fin S.L) k) : Ideal (S.LocalizedParameterRing h) :=
  Ideal.map (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h)) (Ideal.map (MvPolynomial.rename Sum.inl) S.quotientIdealI ⊔ Ideal.span {S.parameterVariable ^ S.M})

abbrev chartDilatation (h : MvPolynomial (Fin S.L) k) := dilatation (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable) (S.dilatationCenter h) S.M

def SmoothChartsExist : Prop :=
  (∀ h ∈ S.quotientIdealA, ∃ φ : MvPolynomial (Fin S.jetData.rank) (S.chartDilatation h) →+*
      Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)),
    (∀ p : S.ParameterPolynomialRing, φ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
      algebraMap S.ParameterRing _ (S.parameterSubstitution p)) ∧
    (∀ j, φ (MvPolynomial.X j) = algebraMap S.ParameterRing _ (MvPolynomial.X (some (Sum.inr j)))) ∧
    φ.Smooth ∧ Function.Surjective (PrimeSpectrum.comap φ)) ∧
  ∃ φ : MvPolynomial (Fin S.jetData.rank) (Localization.Away S.parameterVariable) →+* Localization.Away (MvPolynomial.X none : S.ParameterRing),
    (∀ p : S.ParameterPolynomialRing, φ (MvPolynomial.C (algebraMap S.ParameterPolynomialRing _ p)) = algebraMap S.ParameterRing _ (S.parameterSubstitution p)) ∧
    (∀ j, φ (MvPolynomial.X j) = algebraMap S.ParameterRing _ (MvPolynomial.X (some (Sum.inr j)))) ∧
    φ.Smooth ∧ Function.Surjective (PrimeSpectrum.comap φ)

def FormalFiberInvariance : Prop :=
  ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [Algebra k Λ] (ξ₁ ξ₂ : S.ParameterRing →ₐ[k] Λ) (g₀ : GL (Fin S.jetData.rank) Λ)
    (u v : Λˣ),
    S.tValue ξ₁ ^ S.innerBound = 0 → S.tValue ξ₂ = u * S.tValue ξ₁ →
    S.coefficientMapValues ξ₂ = (representationEval S.ρ g₀ u v).mulVec (S.coefficientMapValues ξ₁) →
    S.xValues ξ₂ = Matrix.vecMul (S.xValues ξ₁) ((g₀⁻¹ : GL (Fin S.jetData.rank) Λ) : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) Λ) →
    (S.InFormalFiber (S.uValues ξ₁) (S.baseMap ξ₁).toRingHom (S.tValue ξ₁) ↔ S.InFormalFiber (S.uValues ξ₂) (S.baseMap ξ₂).toRingHom (S.tValue ξ₂))

def formalPointCoordinates {κ : Type u} [Field κ] (P : Q.FibrePoint (HahnRing κ)) : (Fin S.jetData.rank ⊕ Fin S.dim) → HahnRing κ :=
  Sum.elim (fun j => P.eval (Q.generator (S.isJetOf.1 j))) (fun i => P.eval (algebraMap A Q.bigradedAlgebra (S.jetLift (S.etaleCoordinates i))))

def arcCoordinates {κ : Type u} [Field κ] [Algebra k κ] (ξ : S.ParameterRing →ₐ[k] HahnRing κ) : (Fin S.jetData.rank ⊕ Fin S.dim) → HahnRing κ :=
  Sum.elim (S.uValues ξ) (fun i => S.baseMap ξ (S.etaleCoordinates i))

open Classical in
def jetDistance {κ : Type u} [Field κ] (y y' : (Fin S.jetData.rank ⊕ Fin S.dim) → HahnRing κ) (σ σ' : powerSubalgebra k Q.baseIdeal q → HahnRing κ) : ℝ :=
  if (∀ i, residue (y i) = residue (y' i)) ∧ (∀ c, residue (σ c) = residue (σ' c)) then ⨆ i, hahnNorm (y i - y' i) else 1

def arcSectionValues {κ : Type u} [Field κ] [Algebra k κ] (ξ : S.ParameterRing →ₐ[k] HahnRing κ) : powerSubalgebra k Q.baseIdeal q → HahnRing κ := fun c => S.baseMap ξ c

def formalPointSectionValues {κ : Type u} [Field κ] (P : Q.FibrePoint (HahnRing κ)) : powerSubalgebra k Q.baseIdeal q → HahnRing κ :=
  fun c => P.eval (algebraMap A Q.bigradedAlgebra (S.jetLift c))

def NearbyFormalPointsTransport : Prop :=
  ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
    ∀ (ξ₁ ξ₂ : S.ParameterRing →ₐ[k] HahnRing κ) (g₀ : GL (Fin S.jetData.rank) (HahnRing κ)) (u v : (HahnRing κ)ˣ) (t₁ : Fin S.L → HahnRing κ)
      (tx : Fin S.jetData.rank → HahnRing κ),
    0 < hahnNorm (S.tValue ξ₁) → hahnNorm (S.tValue ξ₁) < 1 → S.tValue ξ₂ = u * S.tValue ξ₁ →
    S.constantValues ξ₂ = (representationEval S.ρ g₀ u v).mulVec (S.constantValues ξ₁) + ((u : HahnRing κ) * S.tValue ξ₁) ^ S.M • t₁ →
    S.xValues ξ₂ = Matrix.vecMul (S.xValues ξ₁) ((g₀⁻¹ : GL (Fin S.jetData.rank) (HahnRing κ)) : Matrix _ _ (HahnRing κ)) +
      ((u : HahnRing κ) * S.tValue ξ₁) ^ S.M • tx →
    ∀ (P : Q.FibrePoint (HahnRing κ)) (lam : HahnRing κ), P.HasParameter (S.tValue ξ₁) →
      (∀ c : k, P.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c) →
      hahnNorm (S.tValue ξ₁) ^ S.M ≤ hahnNorm lam → hahnNorm lam ≤ hahnNorm (S.tValue ξ₁) ^ (S.innerBound - S.fittingExponent) →
      S.jetDistance (S.arcCoordinates ξ₁) (S.formalPointCoordinates P) (S.arcSectionValues ξ₁) (S.formalPointSectionValues P) ≤ hahnNorm lam →
      ∃ P' : Q.FibrePoint (HahnRing κ), P'.HasParameter (S.tValue ξ₂) ∧
        (∀ c : k, P'.eval (algebraMap A Q.bigradedAlgebra (algebraMap k A c)) = algebraMap k (HahnRing κ) c) ∧
        S.jetDistance (S.arcCoordinates ξ₂) (S.formalPointCoordinates P') (S.arcSectionValues ξ₂) (S.formalPointSectionValues P') ≤ hahnNorm lam ∧
        ∀ (D : ℕ) {n₁ n₁' n₂ n₂' : ℕ} {a₁ a₂ b₁ b₂ : K} (h₁ : a₁ ∈ Q.piece (n₁ + 1, 0)) (h₂ : a₂ ∈ Q.piece (0, n₁' + 1))
          (h₁' : b₁ ∈ Q.piece (n₂ + 1, 0)) (h₂' : b₂ ∈ Q.piece (0, n₂' + 1))
          (hu : IsUnit (P.eval (Q.generator h₁ * Q.generator h₂))) (hu' : IsUnit (P'.eval (Q.generator h₁' * Q.generator h₂'))),
          max (fittingValueAtArc k P' h₁' h₂' hu' D) (hahnNorm (S.tValue ξ₁) ^ S.M) =
            max (fittingValueAtArc k P h₁ h₂ hu D) (hahnNorm (S.tValue ξ₁) ^ S.M)

abbrev chartParameter (h : MvPolynomial (Fin S.L) k) : MvPolynomial (Fin S.jetData.rank) (S.chartDilatation h) :=
  MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable))

def FormalFiberIdealDescription : Prop :=
  ∀ h ∈ S.quotientIdealA, ∃ 𝔞 𝔟 : Ideal (MvPolynomial (Fin S.jetData.rank) (S.chartDilatation h)), S.chartParameter h ^ S.innerBound ∈ 𝔞 ∧
    ∀ φ : MvPolynomial (Fin S.jetData.rank) (S.chartDilatation h) →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)),
      (∀ p : S.ParameterPolynomialRing, φ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
        algebraMap S.ParameterRing _ (S.parameterSubstitution p)) →
      (∀ j, φ (MvPolynomial.X j) = algebraMap S.ParameterRing _ (MvPolynomial.X (some (Sum.inr j)))) →
      ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [Algebra k Λ] (ξ : S.ParameterRing →ₐ[k] Λ)
        (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))), S.tValue ξ ^ S.innerBound = 0 →
        (S.InFormalFiber (S.uValues ξ) (S.baseMap ξ).toRingHom (S.tValue ξ) ↔
          (𝔞 ≤ RingHom.ker ((IsLocalization.Away.lift _ hu).comp φ) ∧
            Ideal.map ((IsLocalization.Away.lift _ hu).comp φ) 𝔟 = ⊤))

abbrev AmbientFunctionField : Type u := FractionRing (MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k)

abbrev ambientCoordinate (v : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) : S.AmbientFunctionField :=
  algebraMap (MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) S.AmbientFunctionField (MvPolynomial.X v)

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes

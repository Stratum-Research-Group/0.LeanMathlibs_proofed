import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.WeightedHomogeneousPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open IsLocalRing
universe u

def KerOfRegularQuotientGeneratedByParameters : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsRegularLocalRing R] (I : Ideal R) [IsLocalRing (R ⧸ I)]
    [IsRegularLocalRing (R ⧸ I)],
    ∃ (s : ℕ) (x : Fin s → R), IsPartOfRegularSystemOfParameters x ∧ I = Ideal.span (Set.range x) ∧
      ringKrullDim R = (s : WithBot ℕ∞) + ringKrullDim (R ⧸ I)

def PartRegularSystemOfParametersMvPolynomial : Prop :=
  ∀ (A : Type u) [CommRing A] [IsNoetherianRing A] (e : ℕ) (q : Ideal A) [q.IsPrime] (Q : Ideal (MvPolynomial (Fin e) A))
    [Q.IsPrime] (s : ℕ) (x : Fin s → A),
    Q.comap MvPolynomial.C = q → IsRegularLocalRing (Localization.AtPrime q) →
    IsPartOfRegularSystemOfParameters (fun l => algebraMap A (Localization.AtPrime q) (x l)) →
    IsRegularLocalRing (Localization.AtPrime Q) ∧
      IsPartOfRegularSystemOfParameters (fun l => algebraMap (MvPolynomial (Fin e) A) (Localization.AtPrime Q) (MvPolynomial.C (x l)))

section
variable {Λ : Type u} [CommRing Λ] {r N₀ m' : ℕ}

noncomputable def symInclusion : PresentationRing Λ r N₀ →ₐ[Λ] PresentationRing Λ r (N₀ + m') :=
  MvPolynomial.rename (Sum.map id (Fin.castAdd m'))

noncomputable def symVar (j : Fin m') : PresentationRing Λ r (N₀ + m') := MvPolynomial.X (Sum.inr (Fin.natAdd N₀ j))

noncomputable def symmetricAlgebraIdeal (II : Ideal (PresentationRing Λ r N₀)) (E : Matrix (Fin m') (Fin m') (PresentationRing Λ r N₀)) :
    Ideal (PresentationRing Λ r (N₀ + m')) :=
  Ideal.map (symInclusion (m' := m')) II ⊔
    Ideal.span (Set.range fun i : Fin m' => symVar i - ∑ j, symInclusion (m' := m') (E j i) * symVar j)

noncomputable def symGenerator (n : Fin m' → PresentationRing Λ r N₀) (E : Matrix (Fin m') (Fin m') (PresentationRing Λ r N₀)) (j : Fin m') :
    PresentationRing Λ r (N₀ + m') :=
  ∑ i, symInclusion (m' := m') (E i j) * (symInclusion (m' := m') (n i) - symVar i) + symVar j

noncomputable def symSubsetEval (J : Finset (Fin m')) :
    MvPolynomial (Fin r ⊕ (Fin N₀ ⊕ {j // j ∈ J})) Λ →ₐ[Λ] PresentationRing Λ r (N₀ + m') :=
  MvPolynomial.aeval (Sum.elim (fun i => MvPolynomial.X (Sum.inl i))
    (Sum.elim (fun y => MvPolynomial.X (Sum.inr (Fin.castAdd m' y))) (fun j => symVar j.1)))

noncomputable def symBaseInclusion (J : Finset (Fin m')) :
    PresentationRing Λ r N₀ →ₐ[Λ] MvPolynomial (Fin r ⊕ (Fin N₀ ⊕ {j // j ∈ J})) Λ :=
  MvPolynomial.rename (Sum.map id Sum.inl)
end

def SymmetricAlgebraIsVectorBundle : Prop :=
  ∀ (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] (r N₀ m' : ℕ) (M : Type) [AddCommGroup M]
    (w : Fin r ⊕ Fin N₀ → M) (d : Fin m' → M) (II : Ideal (PresentationRing Λ r N₀)) (E : Matrix (Fin m') (Fin m') (PresentationRing Λ r N₀)),
    II.IsPrime → (∀ i j, (E * E - E) i j ∈ II) →
    (∀ i j, MvPolynomial.IsWeightedHomogeneous w (E i j) (d j - d i)) →
    (∃ G : Set (PresentationRing Λ r N₀), II = Ideal.span G ∧ ∀ g ∈ G, ∃ e, MvPolynomial.IsWeightedHomogeneous w g e) →
    (symmetricAlgebraIdeal II E).IsPrime ∧
    (symmetricAlgebraIdeal II E).comap (symInclusion (m' := m')).toRingHom = II ∧
    (∀ (Q : Ideal (PresentationRing Λ r N₀)), Q.IsPrime → II ≤ Q → ∃ Q' : Ideal (PresentationRing Λ r (N₀ + m')), Q'.IsPrime ∧
      symmetricAlgebraIdeal II E ≤ Q' ∧ Q'.comap (symInclusion (m' := m')).toRingHom = Q) ∧
    (∀ (Q : Ideal (PresentationRing Λ r N₀)), Q.IsPrime → II ≤ Q →
      ∃ (h : PresentationRing Λ r N₀) (J : Finset (Fin m')), h ∉ Q ∧ MvPolynomial.IsWeightedHomogeneous w h 0 ∧
        (∀ i, i ∉ J → ∃ (k : ℕ) (c : Fin m' → PresentationRing Λ r N₀),
          symInclusion (m' := m') h ^ k * symVar i - ∑ j ∈ J, symInclusion (m' := m') (c j) * symVar j ∈ symmetricAlgebraIdeal II E) ∧
        (∀ g : MvPolynomial (Fin r ⊕ (Fin N₀ ⊕ {j // j ∈ J})) Λ, symSubsetEval J g ∈ symmetricAlgebraIdeal II E →
          ∃ k : ℕ, symBaseInclusion J h ^ k * g ∈ Ideal.map (symBaseInclusion J) II)) ∧
    (IsRegularRing (PresentationRing Λ r N₀ ⧸ II) → IsRegularRing (PresentationRing Λ r (N₀ + m') ⧸ symmetricAlgebraIdeal II E))

def HasEtaleChartsNearBoundary {Λ : Type u} [CommRing Λ] (p r N₀ : ℕ) (α : Fin r → ℕ) (II : Ideal (PresentationRing Λ r N₀)) : Prop :=
  ∀ (𝔮 : Ideal (PresentationRing Λ r N₀)), 𝔮.IsPrime → II ⊔ Ideal.span {(p : PresentationRing Λ r N₀), monomialX α} ≤ 𝔮 →
    ∃ (e : ℕ) (y : Fin e → PresentationRing Λ r N₀) (h : PresentationRing Λ r N₀) (S : Type u) (_ : CommRing S)
      (τ : MvPolynomial (Fin r ⊕ Fin e) Λ →+* S) (σ : S →+* Localization.Away (Ideal.Quotient.mk II h)) (gS : S),
      h ∉ 𝔮 ∧ τ.FormallyEtale ∧ τ.FinitePresentation ∧ Function.Surjective σ ∧
      RingHom.ker σ = Ideal.span {(τ (p : MvPolynomial (Fin r ⊕ Fin e) Λ) -
        τ (∏ i, MvPolynomial.X (Sum.inl i) ^ α i) * gS)} ∧
      (∀ i, σ (τ (MvPolynomial.X (Sum.inl i))) = algebraMap _ _ (Ideal.Quotient.mk II (MvPolynomial.X (Sum.inl i)))) ∧
      (∀ v, σ (τ (MvPolynomial.X (Sum.inr v))) = algebraMap _ _ (Ideal.Quotient.mk II (y v)))

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc

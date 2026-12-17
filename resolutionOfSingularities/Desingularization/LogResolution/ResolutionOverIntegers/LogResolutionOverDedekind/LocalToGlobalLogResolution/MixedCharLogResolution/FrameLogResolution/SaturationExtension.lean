import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open scoped BigOperators

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

section

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def adjoinFractions (R : Subalgebra k K) (S : Set K) (g : K) : Subalgebra k K :=
  Algebra.adjoin k ((R : Set K) ∪ (fun s => s / g) '' S)

def saturationKernel (R R₁ : Subalgebra k K) (f g : K) : Set K :=
  {r | r ∈ R₁ ∧ ∃ n : ℕ, ∃ s ∈ R, g ^ n * r = f * s}

def saturationKernelIdeal (R R₁ : Subalgebra k K) (f g : K) : Ideal R₁ :=
  Ideal.span {r : R₁ | (r : K) ∈ saturationKernel R R₁ f g}

noncomputable def quotientStalkImage {R₁ : Subalgebra k K} (I : Ideal R₁) (Q : Ideal (R₁ ⧸ I)) [Q.IsPrime] (a : R₁) :
    Localization.AtPrime Q :=
  algebraMap (R₁ ⧸ I) (Localization.AtPrime Q) (Ideal.Quotient.mk I a)

noncomputable def blowupStalkImage {R₁ R' : Subalgebra k K} (h : R₁ ≤ R') (P : Ideal R') [P.IsPrime] (a : R₁) :
    Localization.AtPrime P :=
  algebraMap R' (Localization.AtPrime P) (Subalgebra.inclusion h a)

end

def IsPartOfRegularSystemOfParameters (A : Type u) [CommRing A] [IsLocalRing A] {m : ℕ} (s : Fin m → A) : Prop :=
  ∃ (n : ℕ) (t : Fin n → A), Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem A (m + n) (Fin.append s t)

def SaturationBounded : Prop :=
  ∀ {k K : Type u} [CommRing k] [Field K] [Algebra k K] (R : Subalgebra k K) (S : Set K) (f g : K),
    IsNoetherianRing R → S.Finite → S ⊆ R → f ∈ R → g ∈ R → g ≠ 0 →
    ∃ d : ℕ, ∀ r ∈ saturationKernel R (adjoinFractions R S g) f g, ∃ s ∈ adjoinFractions R S g, g ^ d * r = f * s

def ExtensionChartDecomposition : Prop :=
  ∀ {k K : Type u} [CommRing k] [Field K] [Algebra k K] (R : Subalgebra k K) (S : Set K) (f g : K) (d e : ℕ),
    S ⊆ R → f ∈ R → g ∈ R → g ≠ 0 → d ≤ e →
    (∀ r ∈ saturationKernel R (adjoinFractions R S g) f g, ∃ s ∈ adjoinFractions R S g, g ^ d * r = f * s) →
    (∀ r ∈ saturationKernel R (adjoinFractions R S g) f g, ∃ s ∈ adjoinFractions R S g, r = g ^ (e - d) * (f / g ^ e) * s) ∧
    (∀ x ∈ adjoinFractions (adjoinFractions R S g) {f} (g ^ e), ∃ r ∈ adjoinFractions R S g,
      ∃ y ∈ adjoinFractions (adjoinFractions R S g) {f} (g ^ e), x = r + f / g ^ e * y) ∧
    (∀ r ∈ adjoinFractions R S g, (∃ y ∈ adjoinFractions (adjoinFractions R S g) {f} (g ^ e), r = f / g ^ e * y) ↔
      r ∈ saturationKernel R (adjoinFractions R S g) f g)

def RegularOfRegularQuotient : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] (u : A),
    u ∈ IsLocalRing.maximalIdeal A → u ∈ nonZeroDivisors A → ∀ [IsRegularLocalRing (A ⧸ Ideal.span {u})],
    IsRegularLocalRing A ∧ ∀ (n : ℕ) (t : Fin n → A),
      Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem (A ⧸ Ideal.span {u}) n (fun i => Ideal.Quotient.mk _ (t i)) →
      Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem A (n + 1) (Fin.cons u t)

def MonomialFormsLift : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] (u g π₀ : A) {r m : ℕ} (x : Fin r → A) (y fs : Fin m → A)
    (γ α : Fin r → ℕ) (b : Fin m → Fin r → ℕ) (c : ℕ) (ε ε' a a' : A) (εf af : Fin m → A),
    u ∈ IsLocalRing.maximalIdeal A → 1 ≤ c → IsUnit ε → IsUnit ε' → (∀ i, IsUnit (εf i)) →
    (∀ l, α l ≤ c * γ l) → (∀ i l, b i l ≤ c * γ l) →
    g = ε * ∏ l, x l ^ γ l + g ^ c * u * a →
    π₀ = ε' * ∏ l, x l ^ α l + g ^ c * u * a' →
    (∀ i, fs i = εf i * (∏ l, x l ^ b i l) * y i + g ^ c * u * af i) →
    (∃ η : A, IsUnit η ∧ g = η * ∏ l, x l ^ γ l) ∧ (∃ η : A, IsUnit η ∧ π₀ = η * ∏ l, x l ^ α l) ∧
    ∀ i, ∃ Y η : A, IsUnit η ∧ fs i = (∏ l, x l ^ b i l) * Y ∧ Y - η * y i ∈ Ideal.span {u}

set_option synthInstance.maxHeartbeats 400000 in
def ExtensionLocalQuotientEquiv : Prop :=
  ∀ {k K : Type u} [CommRing k] [Field K] [Algebra k K] (R : Subalgebra k K) (S : Set K) (f g : K) (d e : ℕ),
    S ⊆ R → f ∈ R → g ∈ R → g ≠ 0 → d ≤ e →
    (∀ r ∈ saturationKernel R (adjoinFractions R S g) f g, ∃ s ∈ adjoinFractions R S g, g ^ d * r = f * s) →
    ∀ (h : adjoinFractions R S g ≤ adjoinFractions (adjoinFractions R S g) {f} (g ^ e))
      (P : Ideal (adjoinFractions (adjoinFractions R S g) {f} (g ^ e))) [P.IsPrime]
      (hu : f / g ^ e ∈ adjoinFractions (adjoinFractions R S g) {f} (g ^ e)),
      (⟨f / g ^ e, hu⟩ : adjoinFractions (adjoinFractions R S g) {f} (g ^ e)) ∈ P →
    ∀ (Q : Ideal (adjoinFractions R S g ⧸ saturationKernelIdeal R (adjoinFractions R S g) f g)) [Q.IsPrime],
      Q.comap (Ideal.Quotient.mk (saturationKernelIdeal R (adjoinFractions R S g) f g)) = P.comap (Subalgebra.inclusion h) →
      ∃ φ : (Localization.AtPrime P ⧸ Ideal.span {algebraMap _ (Localization.AtPrime P) (⟨f / g ^ e, hu⟩ : adjoinFractions (adjoinFractions R S g) {f} (g ^ e))}) ≃+*
          Localization.AtPrime Q,
        ∀ a : adjoinFractions R S g, φ (Ideal.Quotient.mk _ (blowupStalkImage h P a)) = quotientStalkImage _ Q a

def ExtensionRegularAtPoint : Prop :=
  ∀ {k K : Type u} [CommRing k] [Field K] [Algebra k K] (R : Subalgebra k K) (S : Set K) (f g π₀ : K)
    {m r s : ℕ} (fs : Fin m → K) (d e : ℕ),
    IsNoetherianRing R → S.Finite → S ⊆ R → f ∈ R → f ≠ 0 → g ∈ R → g ≠ 0 → d + 1 ≤ e →
    (∀ r ∈ saturationKernel R (adjoinFractions R S g) f g, ∃ s ∈ adjoinFractions R S g, g ^ d * r = f * s) →
    ∀ (h : adjoinFractions R S g ≤ adjoinFractions (adjoinFractions R S g) {f} (g ^ e))
      (P : Ideal (adjoinFractions (adjoinFractions R S g) {f} (g ^ e))) [P.IsPrime]
      (hu : f / g ^ e ∈ adjoinFractions (adjoinFractions R S g) {f} (g ^ e)),
      (⟨f / g ^ e, hu⟩ : adjoinFractions (adjoinFractions R S g) {f} (g ^ e)) ∈ P →
    ∀ (Q : Ideal (adjoinFractions R S g ⧸ saturationKernelIdeal R (adjoinFractions R S g) f g)) [Q.IsPrime],
      Q.comap (Ideal.Quotient.mk (saturationKernelIdeal R (adjoinFractions R S g) f g)) = P.comap (Subalgebra.inclusion h) →
    ∀ (g₁ π₁ : adjoinFractions R S g) (f₁ : Fin m → adjoinFractions R S g), (g₁ : K) = g → (π₁ : K) = π₀ →
      (∀ i, (f₁ i : K) = fs i) →
    ∀ (x : Fin r → adjoinFractions R S g) (y : Fin m → adjoinFractions R S g) (σ : Fin s ↪ Fin m)
      (γ α : Fin r → ℕ) (b : Fin m → Fin r → ℕ),
      (∀ i, i ∉ Set.range σ → y i = 1) →
      (∀ l, α l ≤ (e - d) * γ l) → (∀ i l, b i l ≤ (e - d) * γ l) →
      IsRegularLocalRing (Localization.AtPrime Q) →
      IsPartOfRegularSystemOfParameters (Localization.AtPrime Q) (Fin.append (fun l => quotientStalkImage _ Q (x l)) (fun j => quotientStalkImage _ Q (y (σ j)))) →
      Ideal.span {quotientStalkImage _ Q g₁} = Ideal.span {∏ l, quotientStalkImage _ Q (x l) ^ γ l} →
      Ideal.span {quotientStalkImage _ Q π₁} = Ideal.span {∏ l, quotientStalkImage _ Q (x l) ^ α l} →
      (∀ i, Ideal.span {quotientStalkImage _ Q (f₁ i)} = Ideal.span {(∏ l, quotientStalkImage _ Q (x l) ^ b i l) * quotientStalkImage _ Q (y i)}) →
      IsRegularLocalRing (Localization.AtPrime P) ∧
      IsPartOfRegularSystemOfParameters (Localization.AtPrime P)
        (Fin.append (Fin.append (fun l => blowupStalkImage h P (x l)) (fun j => blowupStalkImage h P (y (σ j))))
          (fun _ : Fin 1 => algebraMap _ (Localization.AtPrime P)
            (⟨f / g ^ e, hu⟩ : adjoinFractions (adjoinFractions R S g) {f} (g ^ e)))) ∧
      Ideal.span {blowupStalkImage h P g₁} = Ideal.span {∏ l, blowupStalkImage h P (x l) ^ γ l} ∧
      Ideal.span {blowupStalkImage h P π₁} = Ideal.span {∏ l, blowupStalkImage h P (x l) ^ α l} ∧
      ∀ i, ∃ Y η : Localization.AtPrime P, IsUnit η ∧ blowupStalkImage h P (f₁ i) = (∏ l, blowupStalkImage h P (x l) ^ b i l) * Y ∧
        Y - η * blowupStalkImage h P (y i) ∈
          Ideal.span {algebraMap _ (Localization.AtPrime P) (⟨f / g ^ e, hu⟩ : adjoinFractions (adjoinFractions R S g) {f} (g ^ e))}

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

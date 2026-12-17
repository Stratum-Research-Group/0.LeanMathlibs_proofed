import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.TorusCoaction.CoactionAndAugmentation
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.NormalizedBlowupChartSubalgebra
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.Ingredients.NormalizedTowerCenters
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution

open Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.TorusCoaction AddMonoidAlgebra

noncomputable section

def RegularOverDescendsFromLaurent : Prop :=
  ∀ (R₀ : Type u) [CommRing R₀] [IsNoetherianRing R₀] (n : ℕ) (J : Ideal R₀) (t : R₀),
    NormalizedBlowupRegularOver (J.map (algebraMap R₀ (AddMonoidAlgebra R₀ (Fin n →₀ ℤ))))
        (algebraMap R₀ (AddMonoidAlgebra R₀ (Fin n →₀ ℤ)) t) →
      NormalizedBlowupRegularOver J t

section

open AlgebraicGeometry Desingularization.Functorial Desingularization.FunctorialResolution

variable {A : Type u} [CommRing A]

def integralClosureSubalgebra (S : Set (FractionRing A)) : Subalgebra A (FractionRing A) :=
  (integralClosure (Algebra.adjoin A S) (FractionRing A)).restrictScalars A

def normalizedBlowupSubalgebra (X G : Set (FractionRing A)) (g : FractionRing A) : Subalgebra A (FractionRing A) :=
  integralClosureSubalgebra (X ∪ (fun n => n * Ring.inverse g) '' G)

def SubmodulesAgreeAtPrime (P : Ideal A) {M : Type u} [AddCommGroup M] [Module A M] (S₁ S₂ : Submodule A M) : Prop :=
  ∃ s : A, s ∉ P ∧ (∀ x ∈ S₁, s • x ∈ S₂) ∧ ∀ x ∈ S₂, s • x ∈ S₁

def IsCanonicalChainAt {k : Type u} [Field k] {j : ℕ} (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) (hW : IsAffine W.scheme) (w : W.scheme)
    (𝔞 : Ideal Γ(W.scheme, ⊤)) : Prop :=
  ∃ (m : ℕ)
      (cc : Fin m → Γ(W.scheme, ⊤)) (mn : Fin m → ℕ) (nnG : ∀ i, Fin (mn i) → FractionRing Γ(W.scheme, ⊤))
      (mJ : ∀ i, Fin (mn i) → ℕ) (JG : ∀ i l, Fin (mJ i l) → FractionRing Γ(W.scheme, ⊤)),
      let K := FractionRing Γ(W.scheme, ⊤)
      let ι : Γ(W.scheme, ⊤) →ₐ[Γ(W.scheme, ⊤)] K := Algebra.ofId _ _
      let 𝔟 : Ideal Γ(W.scheme, ⊤) := Ideal.span (Set.range cc)
      let X : Fin m → Subalgebra Γ(W.scheme, ⊤) K := fun i => normalizedBlowupSubalgebra (Set.range ι) (Set.range (ι ∘ cc)) (ι (cc i))
      let X' : ∀ i, Fin (mn i) → Subalgebra Γ(W.scheme, ⊤) K := fun i l => normalizedBlowupSubalgebra (X i) (Set.range (nnG i)) (nnG i l)
      let Xp : ∀ i l, Fin (mJ i l) → Subalgebra Γ(W.scheme, ⊤) K := fun i l l' => normalizedBlowupSubalgebra (X' i l) (Set.range (JG i l)) (JG i l l')
      let Sj : Ideal Γ(W.scheme, ⊤) := singularLocusIdeal R W
      R.IsGenericSingularPoint W w ∧ IsNormalizedTowerCenter R W 𝔞 ∧
      (∀ Y : Desingularization.Functorial.Variety k, IsAffine Y.scheme → ∀ b₁ b₂ : SmoothMorphism Y W, 𝔞.map b₁.f.appTop.hom = 𝔞.map b₂.f.appTop.hom) ∧
      (∀ i, cc i ∈ nonZeroDivisors Γ(W.scheme, ⊤)) ∧
      (∀ i, ∃ t ∈ X i, t ∈ nonZeroDivisors K ∧
        Submodule.span (X i) (ι '' (𝔞 : Set Γ(W.scheme, ⊤))) = Submodule.span (X i) {t}) ∧
      (∀ i l, nnG i l ∈ X i ∧ nnG i l ∈ nonZeroDivisors K) ∧
      (∀ i l l', JG i l l' ∈ X' i l ∧ JG i l l' ∈ nonZeroDivisors K) ∧
      (∀ Y : Desingularization.Functorial.Variety k, IsAffine Y.scheme → ∀ b₁ b₂ : SmoothMorphism Y W, 𝔟.map b₁.f.appTop.hom = 𝔟.map b₂.f.appTop.hom) ∧
      𝔟 ≤ Sj ∧ (∀ i l, nnG i l ∈ Submodule.span (X i) (ι '' (Sj : Set Γ(W.scheme, ⊤)))) ∧
      (∃ N : ℕ, 𝔟 ≤ 𝔞 ^ N ∧ ∀ (P : Ideal Γ(W.scheme, ⊤)) [P.IsPrime], ¬ Sj ≤ P →
        Desingularization.FunctorialResolution.Ingredients.integralClosureSet (𝔟.map (algebraMap _ (Localization.AtPrime P))) =
          Desingularization.FunctorialResolution.Ingredients.integralClosureSet ((𝔞 ^ N).map (algebraMap _ (Localization.AtPrime P)))) ∧
      (∃ e : ℕ, ∀ i, ∀ s ∈ Sj ^ e, ι s ∈ Submodule.span (X i) (Set.range (nnG i))) ∧
      (∃ e : ℕ, ∀ i l, ∀ s ∈ Sj ^ e, ι s ∈ Submodule.span (X' i l) (Set.range (JG i l))) ∧
      (∀ i i', Submodule.span (Algebra.adjoin Γ(W.scheme, ⊤) ((X i : Set K) ∪ X i')) (Set.range (nnG i)) =
        Submodule.span (Algebra.adjoin Γ(W.scheme, ⊤) ((X i : Set K) ∪ X i')) (Set.range (nnG i'))) ∧
      (∀ i l i' l', Submodule.span (Algebra.adjoin Γ(W.scheme, ⊤) ((X' i l : Set K) ∪ X' i' l')) (Set.range (JG i l)) =
        Submodule.span (Algebra.adjoin Γ(W.scheme, ⊤) ((X' i l : Set K) ∪ X' i' l')) (Set.range (JG i' l'))) ∧
      (∀ i l l' (Q : Ideal (Xp i l l')) [Q.IsPrime],
        Q.comap (algebraMap Γ(W.scheme, ⊤) (Xp i l l')) ≤ (primeOfPoint W hW w).asIdeal →
        IsRegularLocalRing (Localization.AtPrime Q) ∧
        (∃ t ∈ nonZeroDivisors (Localization.AtPrime Q),
          𝔞.map (algebraMap Γ(W.scheme, ⊤) (Localization.AtPrime Q)) = Ideal.span {t}) ∧
        (∃ t ∈ nonZeroDivisors (Localization.AtPrime Q),
          Sj.map (algebraMap Γ(W.scheme, ⊤) (Localization.AtPrime Q)) = Ideal.span {t})) ∧
      (∀ (Y : Desingularization.Functorial.Variety k) (hY : IsAffine Y.scheme) (y : Y.scheme), R.IsGenericSingularPoint Y y → ∀ b₁ b₂ : SmoothMorphism Y W, b₁.f y = w → b₂.f y = w →
        ∀ (φ₁ φ₂ : K →+* FractionRing Γ(Y.scheme, ⊤)),
          (∀ x, φ₁ (ι x) = algebraMap _ _ (b₁.f.appTop.hom x)) →
          (∀ x, φ₂ (ι x) = algebraMap _ _ (b₂.f.appTop.hom x)) →
          (∀ i i', SubmodulesAgreeAtPrime (primeOfPoint Y hY y).asIdeal
            ((Submodule.span (Algebra.adjoin Γ(Y.scheme, ⊤) ((φ₁ '' (X i : Set K)) ∪ φ₂ '' (X i' : Set K)))
              (φ₁ '' Set.range (nnG i))).restrictScalars Γ(Y.scheme, ⊤))
            ((Submodule.span (Algebra.adjoin Γ(Y.scheme, ⊤) ((φ₁ '' (X i : Set K)) ∪ φ₂ '' (X i' : Set K)))
              (φ₂ '' Set.range (nnG i'))).restrictScalars Γ(Y.scheme, ⊤))) ∧
          (∀ i l i' l', SubmodulesAgreeAtPrime (primeOfPoint Y hY y).asIdeal
            ((Submodule.span (Algebra.adjoin Γ(Y.scheme, ⊤) ((φ₁ '' (X' i l : Set K)) ∪ φ₂ '' (X' i' l' : Set K)))
              (φ₁ '' Set.range (JG i l))).restrictScalars Γ(Y.scheme, ⊤))
            ((Submodule.span (Algebra.adjoin Γ(Y.scheme, ⊤) ((φ₁ '' (X' i l : Set K)) ∪ φ₂ '' (X' i' l' : Set K)))
              (φ₂ '' Set.range (JG i' l'))).restrictScalars Γ(Y.scheme, ⊤))))

def LocalCanonicalChainsExist : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ) (R : FunctorialBlowupTower k j)
    (V : Desingularization.Functorial.Variety k) (ξ : V.scheme), R.IsGenericSingularPoint V ξ →
    ∃ (W : Desingularization.Functorial.Variety k) (hW : IsAffine W.scheme) (a : SmoothMorphism W V) (w : W.scheme) (_ : a.f w = ξ) (𝔞 : Ideal Γ(W.scheme, ⊤)),
      IsCanonicalChainAt R W hW w 𝔞

end

end

end Desingularization.FunctorialResolution

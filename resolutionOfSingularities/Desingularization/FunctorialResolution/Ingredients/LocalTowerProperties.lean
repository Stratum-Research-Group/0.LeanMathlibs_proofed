import Desingularization.FunctorialResolution.Ingredients.LocalCanonicityFromChains
import Desingularization.FunctorialResolution.BlowupTowerSchemes.ChartGluing
import Desingularization.FunctorialResolution.NormalizedBlowupComposition.ProperSupport
import Desingularization.FunctorialResolution.Ingredients.CartierNormalizationProperties
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.Functorial

universe u

namespace Desingularization.FunctorialResolution.LocalBlowupTower

open Desingularization.FunctorialResolution Desingularization.FunctorialResolution

variable {k : Type u} [Field k] {j : ℕ}

def BlowupTowerData (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) (hW : IsAffine W.scheme) (w : W.scheme) (𝔞 : Ideal Γ(W.scheme, ⊤)) (m : ℕ)
    (cc : Fin m → Γ(W.scheme, ⊤)) (mn : Fin m → ℕ) (nnG : ∀ i, Fin (mn i) → FractionRing Γ(W.scheme, ⊤))
    (mJ : ∀ i, Fin (mn i) → ℕ) (JG : ∀ i l, Fin (mJ i l) → FractionRing Γ(W.scheme, ⊤)) : Prop :=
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

theorem chainAt_iff_exists_data (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) (hW : IsAffine W.scheme) (w : W.scheme) (𝔞 : Ideal Γ(W.scheme, ⊤)) :
    IsCanonicalChainAt R W hW w 𝔞 ↔ ∃ (m : ℕ) (cc : Fin m → Γ(W.scheme, ⊤)) (mn : Fin m → ℕ)
      (nnG : ∀ i, Fin (mn i) → FractionRing Γ(W.scheme, ⊤)) (mJ : ∀ i, Fin (mn i) → ℕ)
      (JG : ∀ i l, Fin (mJ i l) → FractionRing Γ(W.scheme, ⊤)), BlowupTowerData R W hW w 𝔞 m cc mn nnG mJ JG :=
  Iff.rfl

end Desingularization.FunctorialResolution.LocalBlowupTower

namespace Desingularization.FunctorialResolution.LocalBlowupTower

open Desingularization.FunctorialResolution Desingularization.FunctorialResolution Desingularization.FunctorialResolution.Ingredients

variable {k : Type u} [Field k] {j : ℕ}

noncomputable abbrev locToVariety (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) (w : W.scheme) : R.localScheme W w ⟶ W.scheme :=
  R.localSchemeToSpecStalk W w ≫ W.scheme.fromSpecStalk w

noncomputable abbrev extendToLocalization (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) (w : W.scheme) (𝔟 : Ideal Γ(W.scheme, ⊤)) :
    (R.localScheme W w).IdealSheafData :=
  (Scheme.IdealSheafData.ofIdealTop 𝔟).comap (locToVariety R W w)

noncomputable abbrev locToTower (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) (w : W.scheme) : R.localScheme W w ⟶ (R.T W).stage j :=
  pullback.fst _ _

noncomputable abbrev pullbackToLocalization (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) (w : W.scheme) {Nj : Scheme.{u}} (ν : Nj ⟶ (R.T W).stage j) :
    pullback ν (locToTower R W w) ⟶ R.localScheme W w :=
  pullback.snd _ _

noncomputable abbrev pullbackToNormalization (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) (w : W.scheme) {Nj : Scheme.{u}} (ν : Nj ⟶ (R.T W).stage j) :
    pullback ν (locToTower R W w) ⟶ Nj :=
  pullback.fst _ _

noncomputable def localizedPushforwardIdeal (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) (w : W.scheme) {Nj : Scheme.{u}} (ν : Nj ⟶ (R.T W).stage j)
    (K2 : Nj.IdealSheafData) (s : ℕ) : (R.localScheme W w).IdealSheafData :=
  (((extendToLocalization R W w (singularLocusIdeal R W)).comap (pullbackToLocalization R W w ν)) ^ s * K2.comap (pullbackToNormalization R W w ν)).map (pullbackToLocalization R W w ν)

end Desingularization.FunctorialResolution.LocalBlowupTower

namespace Desingularization.FunctorialResolution.Ingredients

open Desingularization.FunctorialResolution Desingularization.FunctorialResolution Desingularization.FunctorialResolution.LocalBlowupTower

def NormalizedBlowupFactorization : Prop :=
  ∀ (X N Y : Scheme.{u}) [IsNoetherian X] [IsReduced X] (μ : N ⟶ X) (π : Y ⟶ X) (I₁ I₂ : X.IdealSheafData),
    IsNormalizedBlowup μ I₁ → IsNormalizedBlowup π I₂ → IsNowhereDense (I₂.support : Set X) →
    Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (I₁.comap π) →
    ∃ ρ : Y ⟶ N, ρ ≫ μ = π ∧ IsNormalizedBlowup ρ (I₂.comap μ)

def NormalizedBlowupLocalBaseChange : Prop :=
  ∀ (X T T' : Scheme.{u}) [IsLocallyNoetherian T] (x : X) (q : T ⟶ X) (g : T' ⟶ T)
    (h : T' ⟶ Spec (X.presheaf.stalk x)), IsPullback g h q (X.fromSpecStalk x) →
    (∀ (Y : Scheme.{u}) (f : Y ⟶ T) (I : T.IdealSheafData), IsNormalizedBlowup f I → IsNormalizedBlowup (pullback.snd f g) (I.comap g)) ∧
    (∀ (N : Scheme.{u}) (ν : N ⟶ T), IsNormalization ν → IsNormalization (pullback.snd ν g)) ∧
    (∀ Z : Set T, IsClosed Z → IsNowhereDense Z → IsNowhereDense (g ⁻¹' Z))

def NormalizationPushPullPowMul : Prop :=
  ∀ (S N : Scheme.{u}) [IsNoetherian S] [IsReduced S] (ν : N ⟶ S) (I₀ : S.IdealSheafData), IsNormalization ν →
    (∀ x : S, ¬ (IsDomain (S.presheaf.stalk x) ∧ IsIntegrallyClosed (S.presheaf.stalk x)) → x ∈ I₀.support) →
    ∃ s₀ : ℕ, ∀ s ≥ s₀, ∀ M : N.IdealSheafData,
      (((I₀.comap ν) ^ s * M).map ν).comap ν = (I₀.comap ν) ^ s * M

def NormalizedBlowupMulEffectiveCartier : Prop :=
  ∀ (X Y : Scheme.{u}) [IsLocallyNoetherian X] (f : Y ⟶ X) (I J : X.IdealSheafData),
    IsNormalizedBlowup f J → Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (I.comap f) → IsNormalizedBlowup f (I * J)

def ExtendedIdealInvariant : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (j : ℕ) (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k), IsAffine W.scheme →
    ∀ (w : W.scheme) (𝔟 : Ideal Γ(W.scheme, ⊤)),
    (∀ Y : Desingularization.Functorial.Variety k, IsAffine Y.scheme → ∀ b₁ b₂ : SmoothMorphism Y W, 𝔟.map b₁.f.appTop.hom = 𝔟.map b₂.f.appTop.hom) →
    R.IsInvariantLocalCenter W w (extendToLocalization R W w 𝔟)

def BlowupTowerLengthsPositive : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ) (R : FunctorialBlowupTower k j)
    (W : Desingularization.Functorial.Variety k) (hW : IsAffine W.scheme) (w : W.scheme) (𝔞 : Ideal Γ(W.scheme, ⊤)) (m : ℕ) (cc : Fin m → Γ(W.scheme, ⊤))
    (mn : Fin m → ℕ) (nnG : ∀ i, Fin (mn i) → FractionRing Γ(W.scheme, ⊤)) (mJ : ∀ i, Fin (mn i) → ℕ)
    (JG : ∀ i l, Fin (mJ i l) → FractionRing Γ(W.scheme, ⊤)),
    BlowupTowerData R W hW w 𝔞 m cc mn nnG mJ JG → 0 < m ∧ (∀ i, 0 < mn i) ∧ ∀ i l, 0 < mJ i l

end Desingularization.FunctorialResolution.Ingredients

namespace Desingularization.FunctorialResolution.Ingredients

open Desingularization.FunctorialResolution Desingularization.FunctorialResolution Desingularization.FunctorialResolution.LocalBlowupTower Desingularization.FunctorialResolution.BlowupTowerSchemes

def BlowupTowerIdealsInvariant : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ) (R : FunctorialBlowupTower k j)
    (W : Desingularization.Functorial.Variety k) (hW : IsAffine W.scheme) (w : W.scheme) (𝔞 : Ideal Γ(W.scheme, ⊤)) (m : ℕ) (cc : Fin m → Γ(W.scheme, ⊤))
    (mn : Fin m → ℕ) (nnG : ∀ i, Fin (mn i) → FractionRing Γ(W.scheme, ⊤)) (mJ : ∀ i, Fin (mn i) → ℕ)
    (JG : ∀ i l, Fin (mJ i l) → FractionRing Γ(W.scheme, ⊤)),
    BlowupTowerData R W hW w 𝔞 m cc mn nnG mJ JG →
    let A := Γ(W.scheme, ⊤)
    let K := FractionRing A
    let ι : A →ₐ[A] K := Algebra.ofId _ _
    let X : Fin m → Subalgebra A K := fun i => normalizedBlowupSubalgebra (Set.range ι) (Set.range (ι ∘ cc)) (ι (cc i))
    let X' : ∀ i, Fin (mn i) → Subalgebra A K := fun i l => normalizedBlowupSubalgebra (X i) (Set.range (nnG i)) (nnG i l)
    ∀ (XX X₂ : Scheme.{u}) (π₁ : XX ⟶ Spec (CommRingCat.of A)) (e₁ : ∀ i, Spec (CommRingCat.of (X i)) ⟶ XX)
      (nn : XX.IdealSheafData) (π₂ : X₂ ⟶ XX) (e₂ : ∀ i l, Spec (CommRingCat.of (X' i l)) ⟶ X₂)
      (J' : X₂.IdealSheafData),
      IsNormalizedBlowup π₁ (specIdealSheafOfIdeal (Ideal.span (Set.range cc))) → (∀ i, IsOpenImmersion (e₁ i)) →
      (⋃ i, Set.range (e₁ i).base) = Set.univ →
      (∀ i, e₁ i ≫ π₁ = Spec.map (CommRingCat.ofHom (algebraMap A (X i)))) →
      (∀ i, nn.comap (e₁ i) = specIdealSheafOfIdeal (Ideal.span (((↑) : X i → K) ⁻¹' Set.range (nnG i)))) →
      IsNormalizedBlowup π₂ nn → (∀ i l, IsOpenImmersion (e₂ i l)) → (⋃ i, ⋃ l, Set.range (e₂ i l).base) = Set.univ →
      (∀ i l, e₂ i l ≫ π₂ =
        Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (le_normalizedBlowupChart (X i) (Set.range (nnG i)) (nnG i l)))) ≫ e₁ i) →
      (∀ i l, J'.comap (e₂ i l) = specIdealSheafOfIdeal (Ideal.span (((↑) : X' i l → K) ⁻¹' Set.range (JG i l)))) →
    ∀ (Nj : Scheme.{u}) (ν : Nj ⟶ (R.T W).stage j), IsFinite ν → IsNormalScheme Nj →
      IsNormalizedBlowup (ν ≫ (R.T W).toBase j) (Scheme.IdealSheafData.ofIdealTop 𝔞) →
    ∀ ρ₁ : XX ⟶ Nj, ρ₁ ≫ ν ≫ (R.T W).toBase j ≫ (@Scheme.isoSpec W.scheme hW).hom = π₁ →
    ∀ d d' s : ℕ, R.IsInvariantLocalCenter W w (localizedPushforwardIdeal R W w ν
      (Composition.composedIdeal (π₂ ≫ ρ₁) (Composition.composedIdeal ρ₁ ((Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range cc))).comap
        (ν ≫ (R.T W).toBase j)) nn d) J' d') s)

end Desingularization.FunctorialResolution.Ingredients

namespace Desingularization.FunctorialResolution.Ingredients

def ChartStalkLocalization : Prop :=
  ∀ (X Y : Scheme.{u}) [IsAffine Y] (T : CommRingCat.{u}) (e : Spec T ⟶ X) [IsOpenImmersion e] (F : X ⟶ Y)
    (φ : Γ(Y, ⊤) ⟶ T), e ≫ F = Spec.map φ ≫ Y.isoSpec.inv → ∀ Q : PrimeSpectrum T,
    ∃ ψ : Localization.AtPrime Q.asIdeal ≃+* X.presheaf.stalk (e Q),
      ∀ a : Γ(Y, ⊤), ψ (algebraMap T _ (φ.hom a)) = (F.appTop ≫ X.presheaf.germ ⊤ (e Q) trivial).hom a

end Desingularization.FunctorialResolution.Ingredients

namespace Desingularization.FunctorialResolution.Ingredients

def IdealSheafLeOfCover : Prop :=
  ∀ (X : Scheme.{u}) (ι : Type) (T : ι → CommRingCat.{u}) (e : ∀ i, Spec (T i) ⟶ X),
    (∀ i, IsOpenImmersion (e i)) → (⋃ i, Set.range (e i).base) = Set.univ →
    ∀ I J : X.IdealSheafData, (∀ i, I.comap (e i) ≤ J.comap (e i)) → I ≤ J

end Desingularization.FunctorialResolution.Ingredients

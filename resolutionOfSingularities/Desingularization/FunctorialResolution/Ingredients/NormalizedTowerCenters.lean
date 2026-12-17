import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.SingleBlowup.BlowupResolutions Desingularization.Functorial

universe u

namespace Desingularization.FunctorialResolution

variable {k : Type u} [Field k] {j : ℕ}

def singularLocusIdeal (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) : Ideal Γ(W.scheme, ⊤) :=
  Ideal.span {f | R.singularImage W ⊆ W.scheme.zeroLocus (U := ⊤) {f}}

noncomputable def primeOfPoint (W : Desingularization.Functorial.Variety k) (hW : IsAffine W.scheme) (w : W.scheme) : PrimeSpectrum Γ(W.scheme, ⊤) :=
  (isAffineOpen_top W.scheme).primeIdealOf ⟨w, trivial⟩

def IsNormalizedTowerCenter (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) (𝔞 : Ideal Γ(W.scheme, ⊤)) : Prop :=
  ∃ (N : Scheme.{u}) (ν : N ⟶ (R.T W).stage j), IsFinite ν ∧ Ingredients.IsNormalScheme N ∧
    (∃ U : ((R.T W).stage j).Opens, Dense (U : Set ((R.T W).stage j)) ∧ IsIso (ν ∣_ U) ∧
      Dense ((ν ⁻¹ᵁ U : N.Opens) : Set N)) ∧
    Ingredients.IsNormalizedBlowup (ν ≫ (R.T W).toBase j) (Scheme.IdealSheafData.ofIdealTop 𝔞)

namespace Ingredients

def ExistsCanonicalNormalizedTowerCenter : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ) (R : FunctorialBlowupTower k j)
    (W : Desingularization.Functorial.Variety k), IsAffine W.scheme →
    ∃ 𝔞 : Ideal Γ(W.scheme, ⊤), IsNormalizedTowerCenter R W 𝔞 ∧
      ∀ (Y : Desingularization.Functorial.Variety k), IsAffine Y.scheme → ∀ b₁ b₂ : SmoothMorphism Y W,
        𝔞.map b₁.f.appTop.hom = 𝔞.map b₂.f.appTop.hom

def NormalizedTowerCenterSmoothStable : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ) (R : FunctorialBlowupTower k j)
    (W W' : Desingularization.Functorial.Variety k), IsAffine W.scheme → IsAffine W'.scheme → ∀ (𝔞 : Ideal Γ(W.scheme, ⊤)) (b : SmoothMorphism W' W),
      IsNormalizedTowerCenter R W 𝔞 → IsNormalizedTowerCenter R W' (𝔞.map b.f.appTop.hom)

def SingularLocusIdealSmoothStable : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ) (R : FunctorialBlowupTower k j)
    (W Y : Desingularization.Functorial.Variety k), IsAffine W.scheme → IsAffine Y.scheme → ∀ b : SmoothMorphism Y W,
      (singularLocusIdeal R W).map b.f.appTop.hom = singularLocusIdeal R Y

def ExistsInvariantLocalCenterOfNormalizedBlowup : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ) (R : FunctorialBlowupTower k j)
    (W : Desingularization.Functorial.Variety k) (w : W.scheme), R.IsGenericSingularPoint W w → ∀ (K Lb I₀ : (R.localScheme W w).IdealSheafData) (Xp : Scheme.{u})
    (π : Xp ⟶ R.localScheme W w) [QuasiCompact π] [QuasiSeparated π] (KK : π.normalization.IdealSheafData),
    IsNormalizedBlowup π K → IsNowhereDense (K.support : Set (R.localScheme W w)) →
    (∀ x : Xp, IsRegularLocalRing (Xp.presheaf.stalk x)) →
    Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (I₀.comap π) →
    Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (Lb.comap π.fromNormalization) →
    K.comap π.fromNormalization = Lb.comap π.fromNormalization * KK →
    (KK.support : Set π.normalization) ⊆ (π.fromNormalization ≫ R.localSchemeToSpecStalk W w) ⁻¹'
      {IsLocalRing.closedPoint (W.scheme.presheaf.stalk w)} →
    (∀ x : R.localScheme W w, ¬ (IsDomain ((R.localScheme W w).presheaf.stalk x) ∧
      IsIntegrallyClosed ((R.localScheme W w).presheaf.stalk x)) → x ∈ I₀.support) →
    (I₀.support : Set (R.localScheme W w)) ⊆ R.localSchemeToSpecStalk W w ⁻¹' {IsLocalRing.closedPoint (W.scheme.presheaf.stalk w)} →
    R.IsInvariantLocalCenter W w K → R.IsInvariantLocalCenter W w Lb → R.IsInvariantLocalCenter W w I₀ →
    ∃ J : (R.localScheme W w).IdealSheafData, R.IsResolvingLocalCenter W w J ∧ R.IsInvariantLocalCenter W w J

end Ingredients

end Desingularization.FunctorialResolution

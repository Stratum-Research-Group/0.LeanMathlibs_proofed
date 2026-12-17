import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TriangularPBasisFrames

open MvPolynomial Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials

def entries {m : ℕ} {R : Type u} (g : Matrix (Fin m) (Fin m) R) : Fin m × Fin m → R := fun z => g z.1 z.2

structure UnipotentTower (κ : Type u) [Field κ] (m n : ℕ) where
  S : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) κ)
  ξ : Fin n → MvPolynomial (Fin m × Fin m) κ
  ut : IsUnitriangular S
  zero : S.map (aeval (0 : Fin n → κ)) = 1
  retr : ∀ i, aeval (entries S) (ξ i) = X i
  mul : ∀ (R : Type u) [CommRing R] [Algebra κ R] (x x' : Fin n → R), ∃ x'' : Fin n → R,
    S.map (aeval x) * S.map (aeval x') = S.map (aeval x'') ∧
    ∀ i, (∀ l, l < i → x l = 0 ∧ x' l = 0) → (∀ l, l < i → x'' l = 0) ∧ x'' i = x i + x' i
  inv : ∀ (R : Type u) [CommRing R] [Algebra κ R] (x : Fin n → R), ∃ x' : Fin n → R,
    S.map (aeval x) * S.map (aeval x') = 1 ∧ ∀ i, (∀ l, l < i → x l = 0) → ∀ l, l < i → x' l = 0

def UnipotentTower.points {κ : Type u} [Field κ] {m n : ℕ} (T : UnipotentTower κ m n) (R : Type u) [CommRing R] [Algebra κ R] :
    Set (Matrix (Fin m) (Fin m) R) := Set.range fun x : Fin n → R => T.S.map (aeval x)

def UnipotentTower.IsCharacter {κ : Type u} [Field κ] {m n : ℕ} (T : UnipotentTower κ m n) (c : MvPolynomial (Fin m × Fin m) κ) :
    Prop := ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ T.points R, ∀ g' ∈ T.points R,
  aeval (entries (g * g')) c = aeval (entries g) c + aeval (entries g') c

variable (p : ℕ)

noncomputable def additivePolyEval {κ R : Type u} [Field κ] [CommRing R] [Algebra κ R] {r : ℕ} (d : Fin r → ℕ)
    (α : Fin r → ℕ → κ) (y : Fin r → R) : R :=
  ∑ l, ∑ i ∈ Finset.range (d l + 1), algebraMap κ R (α l i) * y l ^ p ^ i

def IsAnisotropic {κ : Type u} [Field κ] {r : ℕ} (d : Fin r → ℕ) (α : Fin r → ℕ → κ) : Prop :=
  ∀ x : Fin r → κ, ∑ l, α l (d l) * x l ^ p ^ d l = 0 → x = 0

def PolyMapToAnisotropicKernelConstant : Prop :=
  ∀ (κ : Type u) [Field κ] [CharP κ p] (r : ℕ) (d : Fin r → ℕ) (α : Fin r → ℕ → κ), IsAnisotropic p d α →
    ∀ (σ : Type) (f : Fin r → MvPolynomial σ κ), additivePolyEval p d α f = 0 →
      (∀ l, constantCoeff (f l) = 0) → f = 0

def AdditivePolyNormalForm : Prop :=
  ∀ (κ : Type u) [Field κ] [CharP κ p] (s : ℕ) (d : Fin s → ℕ) (α : Fin s → ℕ → κ),
    (∃ l i, i ≤ d l ∧ α l i ≠ 0) →
    ∃ (r e : ℕ) (ψ : Fin (r + e) → MvPolynomial (Fin s) κ) (ψ' : Fin s → MvPolynomial (Fin (r + e)) κ)
      (d' : Fin r → ℕ) (α' : Fin r → ℕ → κ), 0 < r ∧ r + e = s ∧ IsAnisotropic p d' α' ∧
      (∀ i, aeval ψ' (ψ i) = X i) ∧ (∀ i, aeval ψ (ψ' i) = X i) ∧
      ∀ (R : Type u) [CommRing R] [Algebra κ R] (y y' : Fin s → R),
        (∀ i, aeval (y + y') (ψ i) = aeval y (ψ i) + aeval y' (ψ i)) ∧
        additivePolyEval p d α y = additivePolyEval p d' α' fun l => aeval y (ψ (Fin.castAdd e l))

def CocycleIsCoboundaryOfAnisotropic : Prop :=
  ∀ (κ : Type u) [Field κ] [CharP κ p] (r : ℕ) (d : Fin r → ℕ) (α : Fin r → ℕ → κ), IsAnisotropic p d α →
    ∀ (f : Fin r → MvPolynomial (Fin 2) κ) (γ : Polynomial κ),
      additivePolyEval p d α f = Polynomial.aeval (X 0 + X 1 : MvPolynomial (Fin 2) κ) γ -
        Polynomial.aeval (X 0) γ - Polynomial.aeval (X 1) γ →
      (∀ l, constantCoeff (f l) = 0) →
      ∃ e : Fin r → Polynomial κ, (∀ l, (e l).coeff 0 = 0) ∧ ∀ l, f l =
        Polynomial.aeval (X 0 + X 1 : MvPolynomial (Fin 2) κ) (e l) -
          Polynomial.aeval (X 0) (e l) - Polynomial.aeval (X 1) (e l)

def IsCharacterSplitting {κ : Type u} [Field κ] {m n : ℕ} (T : UnipotentTower κ m n) (c : MvPolynomial (Fin m × Fin m) κ) : Prop :=
  ∃ (r e : ℕ) (T' : UnipotentTower κ m (r + e)) (d : Fin r → ℕ) (α : Fin r → ℕ → κ), 0 < r ∧ r + e = n ∧
    IsAnisotropic p d α ∧ (∀ l, T.IsCharacter (T'.ξ (Fin.castAdd e l))) ∧
    ∀ (R : Type u) [CommRing R] [Algebra κ R], T'.points R = T.points R ∧ ∀ g ∈ T.points R,
      aeval (entries g) c = additivePolyEval p d α fun l => aeval (entries g) (T'.ξ (Fin.castAdd e l))

def ExistsCharacterSplitting : Prop :=
  ∀ (κ : Type u) [Field κ] [CharP κ p] (m n : ℕ) (T : UnipotentTower κ m n) (c : MvPolynomial (Fin m × Fin m) κ),
    T.IsCharacter c → aeval (entries T.S) c ≠ 0 → IsCharacterSplitting p T c

def IsIncreasingOnVariables {m : ℕ} (mo : MonomialOrder.{0, 0} (Fin m)) : Prop :=
  ∀ l a : Fin m, l < a → mo.toSyn (Finsupp.single l 1) < mo.toSyn (Finsupp.single a 1)

def HasMonicTriangularBasisOver {m : ℕ} (mo : MonomialOrder.{0, 0} (Fin m)) {R : Type u} [Field R] (O : Subring R)
    (V : Submodule R (MvPolynomial (Fin m) R)) : Prop :=
  ∃ (r : ℕ) (G : Fin r → MvPolynomial (Fin m) R), Submodule.span R (Set.range G) = V ∧
    (∀ s β, (G s).coeff β ∈ O) ∧ (∀ s, mo.Monic (G s)) ∧ Function.Injective fun s => mo.degree (G s)

def UnitriangularTowersAndMonicTriangularBases : Prop :=
  (∀ m, ∃ mo : MonomialOrder.{0, 0} (Fin m), IsIncreasingOnVariables mo) ∧
  (∀ (κ : Type u) [Field κ] (m : ℕ), ∃ (n : ℕ) (T : UnipotentTower κ m n),
    ∀ (R : Type u) [CommRing R] [Algebra κ R], T.points R = {g | IsUnitriangular g}) ∧
  (∀ (κ : Type u) [Field κ] (m r e : ℕ) (T : UnipotentTower κ m (r + e)), ∃ T' : UnipotentTower κ m e,
    ∀ (R : Type u) [CommRing R] [Algebra κ R],
      T'.points R = {g ∈ T.points R | ∀ l, aeval (entries g) (T.ξ (Fin.castAdd e l)) = 0}) ∧
  (∀ (m : ℕ) (mo : MonomialOrder.{0, 0} (Fin m)), IsIncreasingOnVariables mo → ∀ (R : Type u) [Field R] (O : Subring R)
    (V : Submodule R (MvPolynomial (Fin m) R)) (g : Matrix (Fin m) (Fin m) R), IsUnitriangular g →
    (∀ a l, g a l ∈ O) → HasMonicTriangularBasisOver mo O V → HasMonicTriangularBasisOver mo O (V.map (linearSubst g).toLinearMap)) ∧
  ∀ (m : ℕ) (mo : MonomialOrder.{0, 0} (Fin m)) (κ R : Type u) [Field κ] [Field R] (φ : κ →+* R) (O : Subring R)
    (J : Set (MvPolynomial (Fin m) κ)), BoundedTotalDegree J → (∀ x, φ x ∈ O) → HasMonicTriangularBasisOver mo O (spanMap φ J)

def ExistsCharacterVanishingOnStabilizer : Prop :=
  ∀ (κ : Type u) [Field κ] (m n : ℕ) (T : UnipotentTower κ m n) (J : Set (MvPolynomial (Fin m) κ))
    (mo : MonomialOrder.{0, 0} (Fin m)), IsIncreasingOnVariables mo → 0 < n → BoundedTotalDegree J → IsWound J →
    ∃ c : MvPolynomial (Fin m × Fin m) κ, T.IsCharacter c ∧ aeval (entries T.S) c ≠ 0 ∧
      (∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ T.points R, StabilizesSpan (algebraMap κ R) J g →
        aeval (entries g) c = 0) ∧
      ∀ (R : Type u) [Field R] [Algebra κ R] (O : Subring R), (∀ x, algebraMap κ R x ∈ O) →
        ∀ g ∈ T.points R, HasMonicTriangularBasisOver mo O ((spanMap (algebraMap κ R) J).map (linearSubst g).toLinearMap) →
          aeval (entries g) c ∈ O

def AnisotropicPrincipalPartNormPreserving : Prop :=
  ∀ (κ : Type u) [Field κ] [CharP κ p] (j r : ℕ) (u : Fin j → κ) (d : Fin r → ℕ) (α : Fin r → ℕ → κ),
    IsPBasis p u → IsAnisotropic p d α →
    ∀ (E : Type u) [NormedField E] [IsUltrametricDist E] (φ : κ →+* E) (e : ℕ)
      (b : Fin e → E), (∀ x, x ≠ 0 → ‖φ x‖ = 1) → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun s => φ (u s)) b) →
      ∀ (y : Fin r → E) (l₀ : Fin r), ‖y l₀‖ ^ p ^ d l₀ ≤ ‖∑ l, φ (α l (d l)) * y l ^ p ^ d l‖

end Desingularization.SemistableReduction.AdditivePolynomials

import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.FramedPullbackData
open MvPolynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm

def entry {m : ℕ} {R : Type u} (g : Matrix (Fin m) (Fin m) R) : Fin m × Fin m → R := fun z => g z.1 z.2

structure Tower (κ : Type u) [Field κ] (m n : ℕ) where
  S : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) κ)
  ξ : Fin n → MvPolynomial (Fin m × Fin m) κ
  ut : IsUpperTriangular S
  zero : S.map (aeval (0 : Fin n → κ)) = 1
  retr : ∀ i, aeval (entry S) (ξ i) = X i
  mul : ∀ (R : Type u) [CommRing R] [Algebra κ R] (x x' : Fin n → R), ∃ x'' : Fin n → R,
    S.map (aeval x) * S.map (aeval x') = S.map (aeval x'') ∧
    ∀ i, (∀ l, l < i → x l = 0 ∧ x' l = 0) → (∀ l, l < i → x'' l = 0) ∧ x'' i = x i + x' i
  inv : ∀ (R : Type u) [CommRing R] [Algebra κ R] (x : Fin n → R), ∃ x' : Fin n → R,
    S.map (aeval x) * S.map (aeval x') = 1 ∧ ∀ i, (∀ l, l < i → x l = 0) → ∀ l, l < i → x' l = 0

def Tower.image {κ : Type u} [Field κ] {m n : ℕ} (T : Tower κ m n) (R : Type u) [CommRing R] [Algebra κ R] :
    Set (Matrix (Fin m) (Fin m) R) := Set.range fun x : Fin n → R => T.S.map (aeval x)

def Tower.IsCharacteristic {κ : Type u} [Field κ] {m n : ℕ} (T : Tower κ m n) (c : MvPolynomial (Fin m × Fin m) κ) :
    Prop := ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ T.image R, ∀ g' ∈ T.image R,
  aeval (entry (g * g')) c = aeval (entry g) c + aeval (entry g') c

variable (p : ℕ)

noncomputable def addOne {κ R : Type u} [Field κ] [CommRing R] [Algebra κ R] {r : ℕ} (d : Fin r → ℕ)
    (α : Fin r → ℕ → κ) (y : Fin r → R) : R :=
  ∑ l, ∑ i ∈ Finset.range (d l + 1), algebraMap κ R (α l i) * y l ^ p ^ i

def IsAnisotropic {κ : Type u} [Field κ] {r : ℕ} (d : Fin r → ℕ) (α : Fin r → ℕ → κ) : Prop :=
  ∀ x : Fin r → κ, ∑ l, α l (d l) * x l ^ p ^ d l = 0 → x = 0

def IsAnisotropicPolynomial : Prop :=
  ∀ (κ : Type u) [Field κ] [CharP κ p] (r : ℕ) (d : Fin r → ℕ) (α : Fin r → ℕ → κ), IsAnisotropic p d α →
    ∀ (σ : Type) (f : Fin r → MvPolynomial σ κ), addOne p d α f = 0 →
      (∀ l, constantCoeff (f l) = 0) → f = 0

def additiveNormalForm : Prop :=
  ∀ (κ : Type u) [Field κ] [CharP κ p] (s : ℕ) (d : Fin s → ℕ) (α : Fin s → ℕ → κ),
    (∃ l i, i ≤ d l ∧ α l i ≠ 0) →
    ∃ (r e : ℕ) (ψ : Fin (r + e) → MvPolynomial (Fin s) κ) (ψ' : Fin s → MvPolynomial (Fin (r + e)) κ)
      (d' : Fin r → ℕ) (α' : Fin r → ℕ → κ), 0 < r ∧ r + e = s ∧ IsAnisotropic p d' α' ∧
      (∀ i, aeval ψ' (ψ i) = X i) ∧ (∀ i, aeval ψ (ψ' i) = X i) ∧
      ∀ (R : Type u) [CommRing R] [Algebra κ R] (y y' : Fin s → R),
        (∀ i, aeval (y + y') (ψ i) = aeval y (ψ i) + aeval y' (ψ i)) ∧
        addOne p d α y = addOne p d' α' fun l => aeval y (ψ (Fin.castAdd e l))

def lowerCocycle : Prop :=
  ∀ (κ : Type u) [Field κ] [CharP κ p] (r : ℕ) (d : Fin r → ℕ) (α : Fin r → ℕ → κ), IsAnisotropic p d α →
    ∀ (f : Fin r → MvPolynomial (Fin 2) κ) (γ : Polynomial κ),
      addOne p d α f = Polynomial.aeval (X 0 + X 1 : MvPolynomial (Fin 2) κ) γ -
        Polynomial.aeval (X 0) γ - Polynomial.aeval (X 1) γ →
      (∀ l, constantCoeff (f l) = 0) →
      ∃ e : Fin r → Polynomial κ, (∀ l, (e l).coeff 0 = 0) ∧ ∀ l, f l =
        Polynomial.aeval (X 0 + X 1 : MvPolynomial (Fin 2) κ) (e l) -
          Polynomial.aeval (X 0) (e l) - Polynomial.aeval (X 1) (e l)

def splittingOfDegreeOne {κ : Type u} [Field κ] {m n : ℕ} (T : Tower κ m n) (c : MvPolynomial (Fin m × Fin m) κ) : Prop :=
  ∃ (r e : ℕ) (T' : Tower κ m (r + e)) (d : Fin r → ℕ) (α : Fin r → ℕ → κ), 0 < r ∧ r + e = n ∧
    IsAnisotropic p d α ∧ (∀ l, T.IsCharacteristic (T'.ξ (Fin.castAdd e l))) ∧
    ∀ (R : Type u) [CommRing R] [Algebra κ R], T'.image R = T.image R ∧ ∀ g ∈ T.image R,
      aeval (entry g) c = addOne p d α fun l => aeval (entry g) (T'.ξ (Fin.castAdd e l))

def splitCharacter : Prop :=
  ∀ (κ : Type u) [Field κ] [CharP κ p] (m n : ℕ) (T : Tower κ m n) (c : MvPolynomial (Fin m × Fin m) κ),
    T.IsCharacteristic c → aeval (entry T.S) c ≠ 0 → splittingOfDegreeOne p T c

def IsGoodOrder {m : ℕ} (mo : MonomialOrder.{0, 0} (Fin m)) : Prop :=
  ∀ l a : Fin m, l < a → mo.toSyn (Finsupp.single l 1) < mo.toSyn (Finsupp.single a 1)

def integralBasis {m : ℕ} (mo : MonomialOrder.{0, 0} (Fin m)) {R : Type u} [Field R] (O : Subring R)
    (V : Submodule R (MvPolynomial (Fin m) R)) : Prop :=
  ∃ (r : ℕ) (G : Fin r → MvPolynomial (Fin m) R), Submodule.span R (Set.range G) = V ∧
    (∀ s β, (G s).coeff β ∈ O) ∧ (∀ s, mo.Monic (G s)) ∧ Function.Injective fun s => mo.degree (G s)

def basicTower : Prop :=
  (∀ m, ∃ mo : MonomialOrder.{0, 0} (Fin m), IsGoodOrder mo) ∧
  (∀ (κ : Type u) [Field κ] (m : ℕ), ∃ (n : ℕ) (T : Tower κ m n),
    ∀ (R : Type u) [CommRing R] [Algebra κ R], T.image R = {g | IsUpperTriangular g}) ∧
  (∀ (κ : Type u) [Field κ] (m r e : ℕ) (T : Tower κ m (r + e)), ∃ T' : Tower κ m e,
    ∀ (R : Type u) [CommRing R] [Algebra κ R],
      T'.image R = {g ∈ T.image R | ∀ l, aeval (entry g) (T.ξ (Fin.castAdd e l)) = 0}) ∧
  (∀ (m : ℕ) (mo : MonomialOrder.{0, 0} (Fin m)), IsGoodOrder mo → ∀ (R : Type u) [Field R] (O : Subring R)
    (V : Submodule R (MvPolynomial (Fin m) R)) (g : Matrix (Fin m) (Fin m) R), IsUpperTriangular g →
    (∀ a l, g a l ∈ O) → integralBasis mo O V → integralBasis mo O (V.map (substitution g).toLinearMap)) ∧
  ∀ (m : ℕ) (mo : MonomialOrder.{0, 0} (Fin m)) (κ R : Type u) [Field κ] [Field R] (φ : κ →+* R) (O : Subring R)
    (J : Set (MvPolynomial (Fin m) κ)), BoundedDegree J → (∀ x, φ x ∈ O) → integralBasis mo O (extension φ J)

def characterExtension : Prop :=
  ∀ (κ : Type u) [Field κ] (m n : ℕ) (T : Tower κ m n) (J : Set (MvPolynomial (Fin m) κ))
    (mo : MonomialOrder.{0, 0} (Fin m)), IsGoodOrder mo → 0 < n → BoundedDegree J → IsWound J →
    ∃ c : MvPolynomial (Fin m × Fin m) κ, T.IsCharacteristic c ∧ aeval (entry T.S) c ≠ 0 ∧
      (∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ T.image R, Stabilizer (algebraMap κ R) J g →
        aeval (entry g) c = 0) ∧
      ∀ (R : Type u) [Field R] [Algebra κ R] (O : Subring R), (∀ x, algebraMap κ R x ∈ O) →
        ∀ g ∈ T.image R, integralBasis mo O ((extension (algebraMap κ R) J).map (substitution g).toLinearMap) →
          aeval (entry g) c ∈ O

def IsAnisotropicNorm : Prop :=
  ∀ (κ : Type u) [Field κ] [CharP κ p] (j r : ℕ) (u : Fin j → κ) (d : Fin r → ℕ) (α : Fin r → ℕ → κ),
    IsPullback p u → IsAnisotropic p d α →
    ∀ (E : Type u) [NormedField E] [IsUltrametricDist E] (φ : κ →+* E) (e : ℕ)
      (b : Fin e → E), (∀ x, x ≠ 0 → ‖φ x‖ = 1) → IsOrthogonalBasis p (Sum.elim (fun s => φ (u s)) b) →
      ∀ (y : Fin r → E) (l₀ : Fin r), ‖y l₀‖ ^ p ^ d l₀ ≤ ‖∑ l, φ (α l (d l)) * y l ^ p ^ d l‖

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm

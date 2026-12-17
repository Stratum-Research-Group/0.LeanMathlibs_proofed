import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.FramedPullbackData
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ReductionSetting
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

def IsTriangular {m : ℕ} {R : Type u} [CommRing R] (g : Matrix (Fin m) (Fin m) R) : Prop := ∀ a l, a < l → g a l = 0

def OneParameterFamily {m : ℕ} {R : Type u} [CommRing R] (γ : Matrix (Fin m) (Fin m) (Polynomial R)) : Prop :=
  γ.map (fun f => f.coeff 0) = 1 ∧ ∀ i j : ℕ, γ.map (fun f => f.coeff i) * γ.map (fun f => f.coeff j) =
    ((i + j).choose i : R) • γ.map (fun f => f.coeff (i + j))

def SeparableHom (p : ℕ) {κ E : Type u} [Field κ] [Field E] (φ : κ →+* E) : Prop :=
  ∀ (t : ℕ) (x : Fin t → E), (∀ c : Fin t → κ, ∑ i, φ (c i) * x i = 0 → c = 0) →
    ∀ c : Fin t → κ, ∑ i, φ (c i) * x i ^ p = 0 → c = 0

def IsCanonicalFor {m : ℕ} {κ : Type u} [Field κ] (J : Set (MvPolynomial (Fin m) κ))
    (S : ∀ (E : Type u) [Field E], (κ →+* E) → Prop) : Prop :=
  ∃ (γ : Matrix (Fin m) (Fin m) (Polynomial κ)) (a₀ l₀ : Fin m), Stabilizer Polynomial.C J γ ∧ OneParameterFamily γ ∧ γ ≠ 1 ∧
    ∀ (E : Type u) [Field E] (T₁ T₂ : κ →+* E) (A : Matrix (Fin m) (Fin m) E), S E T₁ → S E T₂ →
      IsTriangular A → (∀ a, A a a ≠ 0) → (∀ G ∈ extension T₂ J, substitution A G ∈ extension T₁ J) → ∀ i : ℕ,
      γ.map (fun f => T₂ (f.coeff i)) * A = (A l₀ l₀ / A a₀ a₀) ^ i • (A * γ.map fun f => T₁ (f.coeff i))

def weight {M : ℕ} (N : ℕ) (α : Fin M →₀ ℕ) : ℕ := α.sum fun l e => e * (N + 1) ^ (l : ℕ)
def WeightLt {M : ℕ} {R : Type u} [CommRing R] (N a : ℕ) (G : MvPolynomial (Fin M) R) : Prop :=
  G.totalDegree ≤ N ∧ ∀ α ∈ G.support, weight N α < a

structure CoordinateFrame {M : ℕ} {κ : Type u} [Field κ] (I : Ideal (MvPolynomial (Fin M) κ))
    (Cb : Subalgebra κ (MvPolynomial (Fin M) κ)) where
  N : ℕ
  m : ℕ
  α : Fin m → (Fin M →₀ ℕ)
  y : Fin m → MvPolynomial (Fin M) κ
  deg : ∀ i, (α i).degree ≤ N
  mono : StrictMono fun i => weight N (α i)
  mem : ∀ i, y i ∈ Cb
  lead : ∀ i, WeightLt N (weight N (α i)) (y i - MvPolynomial.monomial (α i) 1)
  min : ∀ i G, WeightLt N (weight N (α i)) G → MvPolynomial.monomial (α i) 1 - G ∉ I
  span : ∀ G ∈ Cb, ∀ a, WeightLt N a G → ∃ c : Fin m → κ, (∀ i, a ≤ weight N (α i) → c i = 0) ∧
    G - ∑ i, C (c i) * y i ∈ I
  gen : ∀ G ∈ Cb, ∃ Q : MvPolynomial (Fin m) κ, G - aeval y Q ∈ I
  N₂ : ℕ
  rel : ∀ Q : MvPolynomial (Fin m) κ, aeval y Q ∈ I →
    Q ∈ Ideal.span {Q' : MvPolynomial (Fin m) κ | Q'.totalDegree ≤ N₂ ∧ aeval y Q' ∈ I}

def CoordinateFrame.ideal {M : ℕ} {κ : Type u} [Field κ] {I : Ideal (MvPolynomial (Fin M) κ)}
    {Cb : Subalgebra κ (MvPolynomial (Fin M) κ)} (F : CoordinateFrame I Cb) : Set (MvPolynomial (Fin F.m) κ) :=
  {Q | Q.totalDegree ≤ F.N₂ ∧ aeval F.y Q ∈ I}

noncomputable def pairing {M : ℕ} {κ R : Type u} [CommRing κ] [CommRing R] (φ : κ →+* R)
    (l : (Fin M →₀ ℕ) →₀ κ) (G : MvPolynomial (Fin M) R) : R := l.sum fun β c => φ c * G.coeff β

variable (p : ℕ) [Fact p.Prime]

def Spectrum : Prop :=
  (∀ (κ E : Type u) [Field κ] [Field E] [CharP κ p] [IsSepClosed κ] [Algebra κ E],
    SeparableHom p (algebraMap κ E) → ∀ (s : Finset E) (g : Algebra.adjoin κ (s : Set E)), g ≠ 0 →
      ∃ ψ : Algebra.adjoin κ (s : Set E) →ₐ[κ] κ, ψ g ≠ 0) ∧
  (∀ (κ E : Type u) [Field κ] [Field E] [CharP κ p] (φ : κ →+* E) (j : ℕ) (u : Fin j → κ),
    IsPullback p u → IsPullback p (fun i => φ (u i)) →
    ∃ φ' : SeparableClosure κ →+* SeparableClosure E, SeparableHom p φ' ∧
      ∀ x, φ' (algebraMap κ _ x) = algebraMap E _ (φ x)) ∧
  ∀ (κ E : Type u) [Field κ] [Field E] [CharP κ p] (φ : κ →+* E), SeparableHom p φ →
    SeparableHom p ((algebraMap E (RatFunc E)).comp φ)

def CanonicalChart : Prop :=
  ∀ (κ : Type u) [Field κ] [CharP κ p] [IsSepClosed κ] (m : ℕ) (J : Set (MvPolynomial (Fin m) κ)),
    BoundedDegree J → (∃ γ : Matrix (Fin m) (Fin m) (Polynomial κ), Stabilizer Polynomial.C J γ ∧
      γ.map (fun f => f.coeff 0) = 1 ∧ γ ≠ 1) → IsCanonicalFor J fun _ _ T => SeparableHom p T

def CanonicalForm : Prop :=
  ∀ (κ : Type u) [Field κ] [CharP κ p] (j m : ℕ) (u : Fin j → κ) (J : Set (MvPolynomial (Fin m) κ)),
    IsPullback p u → BoundedDegree J → ¬ IsWound J → IsCanonicalFor J fun _ _ T => IsPullback p fun i => T (u i)

def ExistsCoordinateFrame : Prop :=
  ∀ (κ : Type u) [Field κ] (M : ℕ) (I : Ideal (MvPolynomial (Fin M) κ))
    (Cb : Subalgebra κ (MvPolynomial (Fin M) κ)), (∀ G ∈ I, G ∈ Cb) → (∀ a, IsIntegral Cb (X a : MvPolynomial (Fin M) κ)) →
    ∀ N₀, ∃ F : CoordinateFrame I Cb, N₀ ≤ F.N

def CoordinateRepresentation : Prop :=
  ∀ (κ : Type u) [Field κ] (M : ℕ) (I : Ideal (MvPolynomial (Fin M) κ))
    (Cb : Subalgebra κ (MvPolynomial (Fin M) κ)) (F : CoordinateFrame I Cb), (∀ G ∈ I, G ∈ Cb) →
    ∃ l : Fin F.m → (Fin M →₀ ℕ) →₀ κ, ∀ (R : Type u) [CommRing R] (φ₁ φ₂ : κ →+* R)
      (g : Matrix (Fin M) (Fin M) R), IsTriangular g →
      (∀ G ∈ I, substitution g (map φ₂ G) ∈ I.map (map φ₁)) →
      (∀ i, substitution g (map φ₂ (F.y i)) ∈ Submodule.span R (map φ₁ '' (Cb : Set _))) →
      let Θ : Matrix (Fin F.m) (Fin F.m) R := Matrix.of fun i i' => pairing φ₁ (l i') (substitution g (map φ₂ (F.y i)))
      IsTriangular Θ ∧ (∀ i, Θ i i = ∏ a, g a a ^ F.α i a) ∧
      (∀ i, substitution g (map φ₂ (F.y i)) - ∑ i', C (Θ i i') * map φ₁ (F.y i') ∈ I.map (map φ₁)) ∧
      ∀ Q ∈ extension φ₂ F.ideal, substitution Θ Q ∈ extension φ₁ F.ideal

def unwoundMatrix : Prop :=
  ∀ (κ : Type u) [Field κ] [CharP κ p] (M : ℕ) (Γ : Subgroup (GL (Fin M) κ)), (∀ g ∈ Γ, IsUpperTriangular (g : Matrix (Fin M) (Fin M) κ)) →
    (Γ : Set (GL (Fin M) κ)).Infinite → ∃ G₀ : Finset (GL (Fin M) κ), (∀ g ∈ G₀, g ∈ Γ) ∧
    ∀ (m : ℕ) (σ : Matrix (Fin m) (Fin m) (MvPolynomial (Fin M × Fin M) κ)) (J : Set (MvPolynomial (Fin m) κ)),
      let s : GL (Fin M) κ → Matrix (Fin m) (Fin m) κ :=
        fun g => σ.map (eval fun z => (g : Matrix (Fin M) (Fin M) κ) z.1 z.2)
      BoundedDegree J → (∀ g ∈ Γ, Stabilizer (RingHom.id κ) J (s g)) → (∀ g ∈ Γ, ∀ g' ∈ Γ, s (g * g') = s g * s g') →
      (∀ g ∈ G₀, s g = 1) → {g | g ∈ Γ ∧ s g = 1}.Finite → ¬ IsWound J

def unwoundFrameMatrix : Prop :=
  ∀ (κ : Type u) [Field κ] [CharP κ p] (M : ℕ) (ψ : Matrix (Fin M) (Fin M) (PowerSeries κ)), IsUpperTriangular ψ →
    ψ.map (PowerSeries.coeff 0) = 1 → (∀ i j : ℕ, ψ.map (PowerSeries.coeff i) * ψ.map (PowerSeries.coeff j) =
      ((i + j).choose i : κ) • ψ.map (PowerSeries.coeff (i + j))) →
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ (m : ℕ) (σ : Matrix (Fin m) (Fin m) (MvPolynomial (Fin M × Fin M) κ))
      (J : Set (MvPolynomial (Fin m) κ)),
      let s : Matrix (Fin m) (Fin m) (PowerSeries κ) := σ.map (aeval fun z => ψ z.1 z.2)
      BoundedDegree J → Stabilizer (PowerSeries.C : κ →+* PowerSeries κ) J s → s.map (PowerSeries.coeff 0) = 1 → s ≠ 1 →
      (∀ a l n, PowerSeries.coeff n (s a l) ≠ 0 → p ^ N ∣ n) → ¬ IsWound J

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame

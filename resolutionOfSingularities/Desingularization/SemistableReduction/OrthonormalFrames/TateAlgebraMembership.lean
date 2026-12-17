import Desingularization.SemistableReduction.OrthonormalFrames.DeckTransformations
import Desingularization.SemistableReduction.TaylorPolydiscs.UniversalPolydiscFiber
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.ArcSettings
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc
variable (p : ℕ)

def LinearDisjointOfFreeAlgClosed : Prop :=
  ∀ (k₀ Ω : Type u) [Field k₀] [IsAlgClosed k₀] [Field Ω] [Algebra k₀ Ω] (A B : IntermediateField k₀ Ω)
    (m : ℕ) (y : Fin m → Ω), (∀ i, y i ∈ A) → AlgebraicIndependent B y →
    (∀ a ∈ A, IsAlgebraic (IntermediateField.adjoin k₀ (Set.range y)) a) → A.LinearDisjoint B

def LinearDisjointOfPrimarySeparable : Prop :=
  ∀ (k₀ Ω : Type u) [Field k₀] [CharP k₀ p] [Field Ω] [Algebra k₀ Ω] (A B : IntermediateField k₀ Ω)
    (m : ℕ) (y : Fin m → Ω), (∀ i, y i ∈ A) → AlgebraicIndependent B y →
    (∀ a ∈ A, IsAlgebraic (IntermediateField.adjoin k₀ (Set.range y)) a) →
    (∀ a ∈ A, IsSeparable k₀ a → a ∈ (⊥ : IntermediateField k₀ Ω)) →
    (∀ (r : ℕ) (b : Fin r → B), LinearIndependent k₀ b → LinearIndependent k₀ fun i => b i ^ p) →
    A.LinearDisjoint B

def FiniteOfUnipotentAction : Prop :=
  ∀ (κ A : Type u) [Field κ] [CommRing A] [IsDomain A] [Algebra κ A] (Γ : Subgroup (A ≃ₐ[κ] A))
    (N : ℕ) (a : Fin N → A) (A₀ : Subalgebra κ A), Algebra.adjoin κ (Set.range a) = ⊤ →
    (∀ g ∈ Γ, ∀ s, g (a s) - a s ∈ Submodule.span κ (a '' {s' | s' < s})) →
    (∀ x : A, (∀ g ∈ Γ, g x = x) → x ∈ (⊥ : Subalgebra κ A)) →
    (∀ g ∈ Γ, ∀ x ∈ A₀, g x ∈ A₀) → (∀ x : A, IsAlgebraic A₀ x) → Module.Finite A₀ A

def IsFFinite (κ : Type u) [Field κ] : Prop :=
  ∃ (r : ℕ) (b : Fin r → κ), ∀ x : κ, ∃ c : Fin r → κ, x = ∑ i, b i * c i ^ p

def NormalizationFiniteDegreeBound : Prop :=
  ∀ (κ Ω : Type u) [Field κ] [CharP κ p] [Field Ω] [Algebra κ Ω] (m d : ℕ) (w : Fin m → Ω) (e : Fin d → Ω)
    (A : IntermediateField κ Ω), IsFFinite p κ → AlgebraicIndependent κ w → (∀ i, w i ∈ A) → (∀ i, e i ∈ A) →
    (∀ a ∈ A, a ∈ Submodule.span (IntermediateField.adjoin κ (Set.range w)) (Set.range e)) →
    ∃ (δ : MvPolynomial (Fin m) κ) (c : ℕ), δ ≠ 0 ∧ ∀ a ∈ A, ∀ (N s : ℕ) (f : Fin s → MvPolynomial (Fin m) κ),
      (∀ i, (f i).totalDegree ≤ (s - i) * N) → a ^ s + ∑ i, MvPolynomial.aeval w (f i) * a ^ (i : ℕ) = 0 →
      ∃ g : Fin d → MvPolynomial (Fin m) κ, (∀ i, (g i).totalDegree ≤ N + c) ∧
        MvPolynomial.aeval w δ * a = ∑ i, MvPolynomial.aeval w (g i) * e i

def ExistsFiniteNoetherNormalization : Prop :=
  ∀ (k₀ κ : Type u) [Field k₀] [CharP k₀ p] [Field κ] [IsAlgClosed κ] [Algebra k₀ κ] (m M : ℕ)
    (R : Subalgebra k₀ (MvPolynomial (Fin m) κ)) (x : Fin M → MvPolynomial (Fin m) κ), IsFFinite p k₀ →
    (∀ a, x a ∈ R) → Module.Finite (Algebra.adjoin κ (Set.range x)) (MvPolynomial (Fin m) κ) →
    (∀ w : Fin m → MvPolynomial (Fin m) κ, (∀ i, w i ∈ Algebra.adjoin k₀ (Set.range x)) →
      AlgebraicIndependent k₀ w → ∃ D : ℕ, ∀ f : Fin (D + 1) → R,
        ¬ LinearIndependent (Algebra.adjoin k₀ (Set.range w)) fun i => (f i : MvPolynomial (Fin m) κ)) →
    (∀ w : Fin (m + 1) → R, ¬ AlgebraicIndependent k₀ w) →
    ∃ (w : Fin m → MvPolynomial (Fin m) κ) (s : ℕ) (b : Fin s → MvPolynomial (Fin m) κ),
      (∀ i, w i ∈ Algebra.adjoin k₀ (Set.range x)) ∧ AlgebraicIndependent κ w ∧
      Module.Finite (Algebra.adjoin κ (Set.range w)) (MvPolynomial (Fin m) κ) ∧ (∀ i, b i ∈ R) ∧
      ∀ f ∈ R, f ∈ Submodule.span (Algebra.adjoin k₀ (Set.range w)) (Set.range b)

def MemBotOfRadicialFrobenius : Prop :=
  ∀ (k₀ A : Type u) [Field k₀] [CharP k₀ p] [Field A] [Algebra k₀ A] [Algebra.EssFiniteType k₀ A] (x : A),
    (∃ e : ℕ, x ^ p ^ e ∈ (⊥ : IntermediateField k₀ A)) →
    (∀ N : ℕ, x ∈ IntermediateField.adjoin k₀ (Set.range fun a : A => a ^ p ^ N)) →
    x ∈ (⊥ : IntermediateField k₀ A)

def IsGaussVariables {E : Type u} [NormedField E] (K' : Subfield E) {m : ℕ} (w : Fin m → E) : Prop :=
  (∀ i, ‖w i‖ ≤ 1) ∧ ∀ G : MvPolynomial (Fin m) E, (∀ I, G.coeff I ∈ K') →
    ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval w G‖

def adjoinSubfield {E : Type u} [Field E] (K' : Subfield E) {m : ℕ} (w : Fin m → E) : Subfield E :=
  K' ⊔ Subfield.closure (Set.range w)

def StabilityOverMaximal : Prop :=
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E] [CompleteSpace E] [IsAlgClosed E] [CharP E p]
    (K' F : Subfield E) (j m : ℕ) (u : Fin j → K') (w : Fin m → E), Desingularization.AbsorbingWords.SphericallyComplete K' →
    (∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r ∧ ∀ e : ℕ, ∃ y ∈ K', y ^ p ^ e = x) → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u → IsGaussVariables K' w →
    adjoinSubfield K' w ≤ F → (∃ (s : ℕ) (θ : Fin s → E), ∀ y ∈ F, y ∈ Submodule.span (adjoinSubfield K' w) (Set.range θ)) →
    ∃ (d : ℕ) (e : Fin d → E), (∀ i, e i ∈ F ∧ ‖e i‖ ≤ 1) ∧
      (∀ c : Fin d → E, (∀ i, c i ∈ adjoinSubfield K' w) → ∀ i, ‖c i‖ ≤ ‖∑ i', c i' * e i'‖) ∧
      ∀ y ∈ F, ∀ ε : ℝ, 0 < ε → ∃ c : Fin d → E, (∀ i, c i ∈ adjoinSubfield K' w) ∧ ‖y - ∑ i, c i * e i‖ < ε

def ExistsNormOneRetraction : Prop :=
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E] (K' : Subfield E), Desingularization.AbsorbingWords.SphericallyComplete K' →
    ∃ π : E →ₗ[K'] K', (∀ c : K', π c = c) ∧ ∀ x, ‖π x‖ ≤ ‖x‖

def MemTateAlgebra {E : Type u} [NormedField E] (K' : Subfield E) {m : ℕ} (w : Fin m → E) (ρ : ℝ) (y : E) : Prop :=
  ∃ c : MvPowerSeries (Fin m) E, Desingularization.NonarchimedeanAnalysis.IsRestricted c ∧ (∀ I, coeff I c ∈ K' ∧ ‖coeff I c‖ ≤ ρ) ∧ Desingularization.NonarchimedeanAnalysis.evalTsum w c = y

def MinpolyMemTate : Prop :=
  ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (P Pc : Subfield H) (A : Subring H)
    (m s : ℕ) (w : Fin m → H) (b : Fin s → H), IsClosed (P : Set H) → (∀ r : ℝ, 0 ≤ r → ∃ x ∈ P, ‖x‖ = r) →
    IsGaussVariables P w → (Pc : Set H) = closure (adjoinSubfield P w : Set H) → (∀ i, b i ∈ A ∧ ‖b i‖ ≤ 1) →
    (∀ y ρ, MemTateAlgebra P w ρ y → y ∈ A) →
    (∀ y ∈ A, ∃ c : Fin s → H, (∀ i, MemTateAlgebra P w ‖y‖ (c i)) ∧ y = ∑ i, c i * b i) →
    ∀ y ∈ A, ‖y‖ ≤ 1 → ∀ i, MemTateAlgebra P w 1 ((minpoly Pc y).coeff i : Pc)

def MinpolyMemTateOfMaximal : Prop :=
  ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] [CharP H p]
    (P K' Kc Pc : Subfield H) (m : ℕ) (w : Fin m → H) (y : H), UniversalPolydiscs.IsMaximalValuedField P → K' ≤ P → Desingularization.AbsorbingWords.SphericallyComplete K' →
    Cardinal.mk K' < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) → Cardinal.aleph0 < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) → IsGaussVariables P w →
    (Kc : Set H) = closure (adjoinSubfield K' w : Set H) → IsAlgebraic Kc y →
    (Pc : Set H) = closure (adjoinSubfield P w : Set H) → (∀ i, MemTateAlgebra P w 1 ((minpoly Pc y).coeff i : Pc)) →
    ∀ i, MemTateAlgebra K' w 1 ((minpoly Kc y).coeff i : Kc)

def TateDecompositionOfFiniteReduction : Prop :=
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E] [CompleteSpace E] [CharP E p] (K' Kc : Subfield E)
    (A : Subring E) (j : ℕ) (u : Fin j → K'), Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u → ∀ (m d s : ℕ) (w : Fin m → E) (e : Fin d → E) (b : Fin s → E), IsClosed (K' : Set E) →
    (∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r) → IsGaussVariables K' w → (Kc : Set E) = closure (adjoinSubfield K' w : Set E) →
    IsClosed (A : Set E) → K'.toSubring ≤ A → (∀ i, w i ∈ A) → (∀ i, e i ∈ A ∧ ‖e i‖ ≤ 1) →
    (∀ i, b i ∈ A ∧ ‖b i‖ ≤ 1) → (∀ c : Fin d → E, (∀ i, c i ∈ Kc) → ∀ i, ‖c i‖ ≤ ‖∑ i', c i' * e i'‖) →
    (∀ y ∈ A, y ∈ Submodule.span Kc (Set.range e)) →
    (∀ y ∈ A, ∀ i, ∃ ρ, MemTateAlgebra K' w ρ ((minpoly Kc y).coeff i : Kc)) →
    (∀ y ∈ A, ‖y‖ ≤ 1 → ∃ c : Fin s → E, (∀ i, MemTateAlgebra K' w 1 (c i)) ∧ ‖y - ∑ i, c i * b i‖ < 1) →
    ∀ y ∈ A, ∃ c : Fin s → E, (∀ i, MemTateAlgebra K' w ‖y‖ (c i)) ∧ y = ∑ i, c i * b i

def KernelIdempotentRelation : Prop :=
  ∀ (E : Type u) [NormedField E] [IsUltrametricDist E] [CompleteSpace E] [CharP E p] (K' : Subfield E)
    (j M m : ℕ) (u : Fin j → K') (x : Fin M → E) (y : Fin m → MvPolynomial (Fin M) E),
    IsClosed (K' : Set E) → (∀ r : ℝ, 0 ≤ r → ∃ c ∈ K', ‖c‖ = r) → Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u → (∀ a, ‖x a‖ ≤ 1) →
    (∀ l I, (y l).coeff I ∈ K') →
    (∀ a, ∃ r : (Fin j → Fin p) → (Fin m → Fin p) → MvPolynomial (Fin M) E, (∀ I J α, (r I J).coeff α ∈ K') ∧
      x a = ∑ I, ∑ J, basisMonomial (fun i => (u i : E)) I * basisMonomial (fun l => MvPolynomial.eval x (y l)) J *
        MvPolynomial.eval x (r I J) ^ p) →
    (∀ c : (Fin j → Fin p) → (Fin m → Fin p) → E, (∀ I J, ∃ ρ, MemTateAlgebra K' x ρ (c I J)) →
      ∑ I, ∑ J, basisMonomial (fun i => (u i : E)) I * basisMonomial (fun l => MvPolynomial.eval x (y l)) J * c I J ^ p = 0 →
      c = 0) →
    ∃ (s : ℕ) (G : Fin s → MvPolynomial (Fin M) E) (ε : ℝ), 0 < ε ∧ (∀ l I, (G l).coeff I ∈ K') ∧
      (∀ l, ‖MvPolynomial.eval x (G l)‖ ≤ ε) ∧
      ∀ (R : Type u) [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R] (φ : K' →+* R) (z : Fin M → R),
        (∀ c, ‖φ c‖ ≤ ‖c‖) → ‖(1 : R)‖ ≤ 1 → (∀ a, ‖z a‖ ≤ 1) →
        (∀ Gk : MvPolynomial (Fin M) K', MvPolynomial.eval₂ K'.subtype x Gk = 0 → MvPolynomial.eval₂ φ z Gk = 0) →
        (∀ (l : Fin s) (Gk : MvPolynomial (Fin M) K'), MvPolynomial.map K'.subtype Gk = G l →
          ‖MvPolynomial.eval₂ φ z Gk‖ ≤ ε) →
        ∀ c : MvPowerSeries (Fin M) K', Desingularization.NonarchimedeanAnalysis.IsRestricted c → Desingularization.NonarchimedeanAnalysis.evalTsum x (map K'.subtype c) = 0 →
          HasSum (fun I : Fin M →₀ ℕ => φ (coeff I c) * I.prod fun a n => z a ^ n) 0

end Desingularization.SemistableReduction.AffinoidFrames

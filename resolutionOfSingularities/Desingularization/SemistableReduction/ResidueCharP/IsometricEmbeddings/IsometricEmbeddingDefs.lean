import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.RealHahnSeriesField
import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.EmbeddingExtensionDefs

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.IsometricHahnEmbedding
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

structure ValuedFieldWithResidue (kF : Type u) [Field kF] where
  F : Type u
  [instField : Field F]
  v : Valuation F ℝ≥0
  ρ : v.integer →+* kF
  ρ_surj : Function.Surjective ρ
  ρ_ker : ∀ x : v.integer, ρ x = 0 ↔ v (x : F) < 1

attribute [instance] ValuedFieldWithResidue.instField

def ValuedFieldWithResidue.IsValue {kF : Type u} [Field kF] (D : ValuedFieldWithResidue kF) (g : ℝ) : Prop := ∃ x : D.F, ((D.v x : ℝ≥0) : ℝ) = Real.exp (-g)

structure ValuedFieldWithResidue.ValueSection {kF : Type u} [Field kF] (D : ValuedFieldWithResidue kF) where
  s : ℝ → D.F
  s_val : ∀ g, D.IsValue g → ((D.v (s g) : ℝ≥0) : ℝ) = Real.exp (-g)
  s_add : ∀ g h, D.IsValue g → D.IsValue h → s (g + h) = s g * s h

noncomputable def leadingCoeff {κ : Type u} [Field κ] (y : RealHahnSeriesField κ) : κ := y.coeff y.order

def restrictedSeries {κ : Type u} [Field κ] (G : AddSubgroup ℝ) (A : Subring κ) : Set (RealHahnSeriesField κ) := {x | ∀ g, x.coeff g ∈ A ∧ (x.coeff g ≠ 0 → g ∈ G)}

def LeadingTermsMatch {kF κ : Type u} [Field kF] [Field κ] (D : ValuedFieldWithResidue kF) (s : D.ValueSection) (ι : kF →+* κ) (x : D.F) (y : RealHahnSeriesField κ) : Prop :=
  (x = 0 ∧ y = 0) ∨ (y ≠ 0 ∧ ((D.v x : ℝ≥0) : ℝ) = Real.exp (-y.order) ∧ ∃ u : D.v.integer, (u : D.F) * s.s y.order = x ∧ ι (D.ρ u) = leadingCoeff y)

structure ValuedFieldWithResidue.CoefficientField {kF : Type u} [Field kF] (D : ValuedFieldWithResidue kF) where
  cf : kF →+* D.F
  le : ∀ c, D.v (cf c) ≤ 1
  sec : ∀ c, D.ρ ⟨cf c, le c⟩ = c

def ExistsValueSection : Prop :=
  ∀ (kF : Type u) [Field kF] (D : ValuedFieldWithResidue kF) [IsAlgClosed D.F], Nonempty D.ValueSection

def MatchedEmbeddingExtendsSubring : Prop :=
  ∀ (kF κ : Type u) [Field kF] [Field κ] (D : ValuedFieldWithResidue kF) [IsAlgClosed D.F] (s : D.ValueSection) (ι : kF →+* κ) (G : AddSubgroup ℝ) (A : Subfield κ),
    (∀ g ∈ G, ∀ n : ℕ, 0 < n → ∃ h ∈ G, (n : ℝ) * h = g) → (∀ g, D.IsValue g → g ∈ G) → IsAlgClosed A → (∀ a, ι a ∈ A) →
    ∀ 𝒢₀ : Subring (D.F × RealHahnSeriesField κ), (∀ q ∈ 𝒢₀, LeadingTermsMatch D s ι q.1 q.2 ∧ q.2 ∈ restrictedSeries G A.toSubring) →
    ∃ j : D.F →+* RealHahnSeriesField κ, (∀ x, LeadingTermsMatch D s ι x (j x) ∧ j x ∈ restrictedSeries G A.toSubring) ∧ ∀ q ∈ 𝒢₀, j q.1 = q.2

def CoefficientFieldDiagMatched : Prop :=
  ∀ (kF κ : Type u) [Field kF] [Field κ] (D : ValuedFieldWithResidue kF) (s : D.ValueSection) (ι : kF →+* κ) (G : AddSubgroup ℝ) (A : Subring κ) (c₀ : D.CoefficientField),
    (∀ a, ι a ∈ A) → ∀ c, LeadingTermsMatch D s ι (c₀.cf c) (RealHahnSeriesField.C (ι c)) ∧ RealHahnSeriesField.C (ι c) ∈ restrictedSeries G A

def IsometryOfLeadingTermsMatch : Prop :=
  ∀ (kF κ : Type u) [Field kF] [Field κ] (D : ValuedFieldWithResidue kF) (s : D.ValueSection) (ι : kF →+* κ) (j : D.F →+* RealHahnSeriesField κ), (∀ x, LeadingTermsMatch D s ι x (j x)) →
    (∀ x, ‖j x‖ = ((D.v x : ℝ≥0) : ℝ)) ∧ ∀ u : D.v.integer, (j (u : D.F)).coeff 0 = ι (D.ρ u)

def ExistsSectionOfIsometry : Prop :=
  ∀ (kF κ : Type u) [Field kF] [Field κ] (D : ValuedFieldWithResidue kF) [IsAlgClosed D.F] (ι : kF →+* κ) (j : D.F →+* RealHahnSeriesField κ), (∀ x, ‖j x‖ = ((D.v x : ℝ≥0) : ℝ)) →
    (∀ u : D.v.integer, (j (u : D.F)).coeff 0 = ι (D.ρ u)) → (∀ x, ∃ a : kF, ι a = leadingCoeff (j x)) →
    ∃ s : D.ValueSection, ∀ x, LeadingTermsMatch D s ι x (j x)

def ExistsMatchedIsometricEmbedding : Prop :=
  ∀ (kF κ : Type u) [Field kF] [Field κ] (D : ValuedFieldWithResidue kF) [IsAlgClosed D.F] (ι : kF →+* κ) (G : AddSubgroup ℝ) (c₀ : D.CoefficientField), (∀ g, g ∈ G ↔ D.IsValue g) →
    ∃ (s : D.ValueSection) (j : D.F →+* RealHahnSeriesField κ), (∀ x, LeadingTermsMatch D s ι x (j x)) ∧ (∀ x, ‖j x‖ = ((D.v x : ℝ≥0) : ℝ)) ∧
      (∀ u : D.v.integer, (j (u : D.F)).coeff 0 = ι (D.ρ u)) ∧ (∀ c, j (c₀.cf c) = RealHahnSeriesField.C (ι c)) ∧ ∀ x, j x ∈ restrictedSeries G ι.fieldRange.toSubring

def RestrictedSeriesIsSubfield : Prop :=
  ∀ (κ : Type u) [Field κ] (G : AddSubgroup ℝ) (A : Subfield κ), ∃ S : Subfield (RealHahnSeriesField κ), (S : Set (RealHahnSeriesField κ)) = restrictedSeries G A.toSubring

def SphericallyCompleteAndAlgClosed : Prop :=
  ∀ (κ : Type u) [Field κ] (G : AddSubgroup ℝ) (A : Subfield κ) (S : Subfield (RealHahnSeriesField κ)), (∀ g ∈ G, ∀ n : ℕ, 0 < n → ∃ h ∈ G, (n : ℝ) * h = g) →
    IsAlgClosed A → (S : Set (RealHahnSeriesField κ)) = restrictedSeries G A.toSubring → TeichmullerExpansion.TeichmullerSeries.SphericallyComplete S ∧ TeichmullerExpansion.TeichmullerSeries.SphericallyCompleteOpen S ∧ IsAlgClosed S

def ExtendsIsometricToFinitelyGenerated : Prop :=
  ∀ (kF κ : Type u) [Field kF] [Field κ] [IsAlgClosed κ] [Algebra kF κ] (D : ValuedFieldWithResidue kF) [IsAlgClosed D.F] (s : D.ValueSection) (j : D.F →+* RealHahnSeriesField κ),
    (∀ n : ℕ, ∃ a : Fin n → κ, AlgebraicIndependent kF a) → (∀ x, LeadingTermsMatch D s (algebraMap kF κ) x (j x)) →
    ∀ (L : Type u) [Field L] [Algebra D.F L] (w : Valuation L ℝ≥0), (∀ x : D.F, w (algebraMap D.F L x) = D.v x) →
    (∃ t : Finset L, ∀ x : L, IsAlgebraic (IntermediateField.adjoin D.F (t : Set L)) x) →
    ∃ J : L →+* RealHahnSeriesField κ, (∀ x : D.F, J (algebraMap D.F L x) = j x) ∧ ∀ x : L, ‖J x‖ = ((w x : ℝ≥0) : ℝ)

def IsometryExtendsToRingEquiv : Prop :=
  ∀ (κ : Type u) [Field κ] [IsAlgClosed κ]
    (k₁ : Subfield κ) (G : AddSubgroup ℝ) (F₁ L : Subfield (RealHahnSeriesField κ)), IsAlgClosed k₁ → IsAlgClosed F₁ →
    (∀ n : ℕ, ∃ a : Fin n → κ, AlgebraicIndependent k₁ a) → (∀ x ∈ F₁, x ∈ restrictedSeries G k₁.toSubring) →
    (∀ g ∈ G, ∃ x ∈ F₁, x ≠ 0 ∧ x.order = g) → (∀ a ∈ k₁, ∃ x ∈ F₁, ‖x‖ ≤ 1 ∧ x.coeff 0 = a) → F₁ ≤ L →
    (∃ t : Finset (RealHahnSeriesField κ), ∀ x ∈ L, IsAlgebraic (IntermediateField.adjoin F₁ (t : Set (RealHahnSeriesField κ))) x) →
    ∀ σ : L →+* RealHahnSeriesField κ, (∀ x : L, ‖σ x‖ = ‖(x : RealHahnSeriesField κ)‖) → (∀ x : L, (x : RealHahnSeriesField κ) ∈ F₁ → σ x = x) →
    ∃ T : RealHahnSeriesField κ ≃+* RealHahnSeriesField κ, (∀ x, ‖T x‖ = ‖x‖) ∧ ∀ x : L, T x = σ x

def GaussNormBoundOfAlgebraicIndependent : Prop :=
  ∀ (κ : Type u) [Field κ]
    (L : Subfield (RealHahnSeriesField κ)) (κ₁ : Subfield κ), (∀ f ∈ L, leadingCoeff f ∈ κ₁) → ∀ (m : ℕ) (a : Fin m → κ) (g : Fin m → ℝ),
    AlgebraicIndependent κ₁ a → ∀ (f : MvPolynomial (Fin m) L) (I : Fin m →₀ ℕ),
    ‖((f.coeff I : L) : RealHahnSeriesField κ)‖ * Real.exp (-(∑ i, (I i : ℝ) * g i)) ≤ ‖MvPolynomial.aeval (fun i => (RealHahnSeriesField.single (g i) (a i) : RealHahnSeriesField κ)) f‖

def LeadingCoeffsAlgebraicOverFiniteAdjoin : Prop :=
  ∀ (κ : Type u) [Field κ] [IsAlgClosed κ]
    (k₁ : Subfield κ) (G : AddSubgroup ℝ) (F₁ L : Subfield (RealHahnSeriesField κ)), (∀ x ∈ F₁, x ∈ restrictedSeries G k₁.toSubring) →
    (∀ g ∈ G, ∃ x ∈ F₁, x ≠ 0 ∧ x.order = g) → (∀ g ∈ G, ∀ n : ℕ, 0 < n → ∃ h ∈ G, (n : ℝ) * h = g) → F₁ ≤ L →
    (∃ t : Finset (RealHahnSeriesField κ), ∀ x ∈ L, IsAlgebraic (IntermediateField.adjoin F₁ (t : Set (RealHahnSeriesField κ))) x) →
    ∃ (κ₁ : Subfield κ) (t : Finset κ), k₁ ≤ κ₁ ∧ IsAlgClosed κ₁ ∧ (∀ f ∈ L, leadingCoeff f ∈ κ₁) ∧ ∀ a ∈ κ₁, IsAlgebraic (IntermediateField.adjoin k₁ (t : Set κ)) a

end Desingularization.SemistableReduction.LevelIdeals.IsometricHahnEmbedding

import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.PullbackProperties
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.ChartData
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm
variable (p : ℕ)

def endomorphismAlgebra : Prop :=
  ∀ (κ L : Type u) [Field κ] [IsAlgClosed κ] [CharP κ p] [Field L] [Algebra κ L]
    (k₁ : IntermediateField κ L) (N m j : ℕ) (u : Fin j → k₁) (w : Fin N → L) (x : Fin m → L)
    (J : Set (MvPolynomial (Fin m) k₁)) (Γ : Subgroup (L ≃ₐ[κ] L)), IsPullback p u → BoundedDegree J → IsWound J →
    LinearIndependent κ w → LinearIndependent k₁ x →
    (∀ a, x a ∈ IntermediateField.adjoin k₁ (Set.range w)) →
    (∀ i, IsAlgebraic (IntermediateField.adjoin k₁ (Set.range x)) (w i)) →
    (∀ g ∈ Γ, (∀ y ∈ k₁, g y = y) ∧ (∀ i, g (w i) - w i ∈ Submodule.span κ (w '' {i' | i' < i})) ∧
      ∃ A : Matrix (Fin m) (Fin m) k₁, Stabilizer (RingHom.id k₁) J A ∧ ∀ a, g (x a) = ∑ l, A a l • x l) →
    ∀ i, {y | ∃ g ∈ Γ, y = g (w i)}.Finite

structure EndomorphismData (KK : Type u) [NormedField KK] [IsUltrametricDist KK] where
  K' : Subfield KK
  L : Subfield KK
  cpl : IsComplete (K' : Set KK)
  F : FramedDatum p K'
  sph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete F.P
  ac : IsAlgClosed F.P
  h : Fin F.m → KK
  h_mem : ∀ l, h l ∈ L
  x_le : ∀ a, ‖∑ l, (F.M a l : KK) * h l‖ ≤ 1
  orth : ∀ (c : Fin F.m → K') a, ‖c a‖ ≤ ‖∑ b, (c b : KK) * ∑ l, (F.M b l : KK) * h l‖
  N : ℕ
  I_eq : ∀ G : MvPolynomial (Fin F.m) K', G ∈ Submodule.span K' F.I ↔
    G.totalDegree ≤ N ∧ eval₂ K'.subtype h G = 0
  e : ℕ
  s : Fin e → K'
  opb : IsOrthogonalBasis p s
  s_mem : ∀ i, (s i : KK) ∈ F.P.map K'.subtype ⊔ L
  Kc : Subfield K'
  Kc_eq : (Kc : Set K') = closure ((F.P ⊔ Subfield.closure (Set.range s) : Subfield K') : Set K')
  θ₀ : K'
  sep : IsSeparable Kc θ₀
  B_le : F.B ≤ Kc ⊔ Subfield.closure {θ₀}
  i : ℕ
  τ : Fin i → KK
  alg : ∀ y ∈ L, IsAlgebraic (Kc.map K'.subtype ⊔ Subfield.closure (Set.range τ) : Subfield KK) y
  Y : Fin i → MvPolynomial (Fin F.m) K'
  Y_le : ∀ l β, ‖(Y l).coeff β‖ ≤ 1
  Y_ind : ∀ (G : MvPolynomial (Fin i) K') β, ‖G.coeff β‖ ≤
    ‖eval₂ K'.subtype (fun l => eval₂ K'.subtype (fun a => ∑ l', (F.M a l' : KK) * h l') (Y l)) G‖

namespace EndomorphismData
variable {p} {KK : Type u} [NormedField KK] [IsUltrametricDist KK] (Z : EndomorphismData p KK)
def fieldExtension : Subfield KK := Z.F.P.map Z.K'.subtype ⊔ Z.L
end EndomorphismData

def IsNormalCrossingsEndomorphism : Prop :=
  ∀ (KK : Type u) [NormedField KK] [IsUltrametricDist KK] [CompleteSpace KK] [CharP KK p]
    (Z : EndomorphismData p KK), IsWound (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.reduction Z.F.M Z.F.I) →
    ∀ (N : Subfield KK) (O : Subring KK), IsClosed (N : Set KK) → Z.K' ≤ N → Z.L ≤ N →
      (∀ y, y ∈ O ↔ y ∈ N ∧ ‖y‖ ≤ 1) →
    ∀ (D : Type u) [CommRing D] [IsDomain D] (C : Subring D) (ρ : O →+* D), IsField C →
      (∀ d : D, IsIntegral C d → d ∈ C) → (∀ y : O, ‖(y : KK)‖ < 1 → ρ y = 0) →
      (∀ y : O, (y : KK) ∈ Z.K' → ρ y ∈ C) →
      (∀ y : O, (y : KK) ∈ Subring.closure ((Z.F.P.map Z.K'.subtype : Set KK) ∪ Z.L) → ρ y ∈ C) →
      ∀ (y : O) a, (y : KK) = ∑ l, (Z.F.M a l : KK) * Z.h l → ρ y ∈ C

def IsFiniteEndomorphism : Prop :=
  ∀ (KK : Type u) [NormedField KK] [IsUltrametricDist KK] [CompleteSpace KK] [CharP KK p]
    (Z : EndomorphismData p KK), IsWound (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree.reduction Z.F.M Z.F.I) →
    ∀ Γ : Subgroup (Z.fieldExtension ≃+* Z.fieldExtension), (∀ g ∈ Γ, (∀ y, ‖(g y : KK)‖ = ‖(y : KK)‖) ∧
      (∀ y : Z.fieldExtension, (y : KK) ∈ Z.L → g y = y) ∧ (∀ (y : Z.fieldExtension) i, (y : KK) = Z.s i → g y = y) ∧
      ∀ y : Z.fieldExtension, (y : KK) ∈ Z.F.P.map Z.K'.subtype → ((g y : Z.fieldExtension) : KK) ∈ Z.F.P.map Z.K'.subtype ∧
        (y ≠ 0 → ‖((g y - y : Z.fieldExtension) : KK)‖ < ‖(y : KK)‖)) →
    ∀ y ∈ Subring.closure ((Z.F.P.map Z.K'.subtype : Set KK) ∪ Z.L), ‖y‖ ≤ 1 → ∀ hy : y ∈ Z.fieldExtension,
      ∃ T : Finset KK, ∀ g ∈ Γ, ∃ t ∈ T, ‖(g ⟨y, hy⟩ : KK) - t‖ < 1

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm

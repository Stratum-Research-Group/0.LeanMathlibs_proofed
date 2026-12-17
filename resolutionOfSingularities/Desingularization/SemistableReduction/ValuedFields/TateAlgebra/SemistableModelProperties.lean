import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.AffineReductionProperties
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}

noncomputable def LiftedReductionData.restriction (T : LiftedReductionData p η n n' j m) (x : T.KK) : series m P := subst T.lift (T.taylorExpansion x)

structure IsWeightFrame (T : ReductionSetting p η n n' j) {M : ℕ} (h : Fin M → K) (A : Matrix (Fin M) (Fin M) P) : Prop where
  mem : ∀ a l, A a l ∈ T.K'
  diag : ∀ a, A a a ∈ T.P₀ ∧ A a a ≠ 0
  tri : ∀ a l, a < l → A a l = 0
  le : ∀ a, ‖∑ l, A a l * η (h l)‖ ≤ 1
  orth : ∀ c : Fin M → P, (∀ a, c a ∈ T.K') → ∀ a, ‖c a‖ ≤ ‖∑ b, c b * ∑ l, A b l * η (h l)‖

noncomputable def LiftedReductionData.coordinate (T : LiftedReductionData p η n n' j m) {M : ℕ} (h : Fin M → K) (A : Matrix (Fin M) (Fin M) P)
    (a : Fin M) : series m P := ∑ l, A a l • T.H.ex ⟨h l, trivial⟩

def LiftedReductionData.large (T : LiftedReductionData p η n n' j m) {M : ℕ} (h : Fin M → K) : Prop :=
  (∀ l, (X l : series m P) ∈ Submodule.span P (Set.range fun a => T.H.ex ⟨h a, trivial⟩)) ∧
  ∃ y : Fin m → series m P, (∀ l, y l ∈ Submodule.span T.K' (Set.range fun a => T.H.ex ⟨h a, trivial⟩) ∧ IntegralityCondition (y l)) ∧
    ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (MvPolynomial.aeval y G)

def LiftedReductionData.finiteness (T : LiftedReductionData p η n n' j m) {M : ℕ} (h : Fin M → K) (A : Matrix (Fin M) (Fin M) P) : Prop :=
  ∃ (s : ℕ) (b : Fin s → MvPolynomial (Fin m) P), (∀ i I, ‖(b i).coeff I‖ ≤ 1) ∧
    ∀ G : MvPolynomial (Fin m) P, (∀ I, ‖G.coeff I‖ ≤ 1) →
      ∃ c : Fin s → MvPolynomial (Fin M) P, (∀ i I, ‖(c i).coeff I‖ ≤ 1) ∧
        Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm ((G : series m P) - ∑ i, MvPolynomial.aeval (T.coordinate h A) (c i) * (b i : series m P)) < 1

def ReductionSetting.affineWeight (T : ReductionSetting p η n n' j) (m : ℕ) {M : ℕ} (x : Fin M → P) : Prop :=
  ∃ (W : Fin m → MvPolynomial (Fin M) P) (s : ℕ) (b : Fin s → P), (∀ l I, (W l).coeff I ∈ T.K' ∧ ‖(W l).coeff I‖ ≤ 1) ∧
    GaussLemma T.K' (fun l => MvPolynomial.eval x (W l)) ∧ (∀ i, b i ∈ T.ambientAlgebra ∧ ‖b i‖ ≤ 1) ∧
    ∀ y ∈ T.ambientAlgebra, ∃ c : Fin s → P, (∀ i, MemTateAlgebra T.K' (fun l => MvPolynomial.eval x (W l)) ‖y‖ (c i)) ∧
      y = ∑ i, c i * b i
end

variable (k : Type u) [Field k] (p : ℕ)

def AllBaseSemistableModels (X : ∀ {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    {η : K →ₐ[k] P} {n n' j : ℕ}, ReductionSetting p η n n' j → Prop) : Prop :=
  ∀ (K P : Type u) [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (η : K →ₐ[k] P) (n n' j : ℕ) (T : ReductionSetting p η n n' j), LargeAction k P → X T
def AllSemistableModels (X : ∀ {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    {η : K →ₐ[k] P} {n n' j m : ℕ}, LiftedReductionData p η n n' j m → Prop) : Prop :=
  ∀ (K P : Type u) [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (η : K →ₐ[k] P) (n n' j m : ℕ) (T : LiftedReductionData p η n n' j m), Algebra.EssFiniteType k K → X T

def TaylorFactorization : Prop := AllBaseSemistableModels k p fun {_ P _ _ _ _ _ _ _ _ j} T => ∃ tay' : T.K' →+* series j P,
  (∀ x, constantCoeff (tay' x) = x) ∧ (∀ m, tay' (T.u m) = C (T.u m : P) + X m) ∧
  (∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖) ∧ ∀ x : T.K', T.taylorExpansion ⟨x, T.le₂ x.2⟩ = subst T.st (tay' x)

def TaylorExpansionAtPoint : Prop := AllBaseSemistableModels k p fun {_ P _ _ _ _ _ _ n n' _} T => ∀ E : FieldExtensionData k P,
  (∀ a : Fin n ⊕ Fin n' → E.Q, (∀ m, ‖a m‖ < 1) → ∃ g : E.Q ≃ₐ[k] E.Q, MemValueGroup g ∧
    ∀ x : T.KK, g (E.i x) = evalAt a (map (E.i : P →+* E.Q) (T.taylorExpansion x))) ∧
  ∀ (φ : T.KK →+* E.Q) (c : ℝ), c < 1 → (∀ x, ‖φ x - E.i x‖ ≤ c * ‖x‖) →
    ∀ x, φ x = evalAt (fun m => φ (T.ε m) - E.i (T.ε m)) (map (E.i : P →+* E.Q) (T.taylorExpansion x))

def TensorProductStable [Fact p.Prime] : Prop := AllSemistableModels k p fun {_ P _ _ _ _ _ η _ _ _ _} T => ∀ [CharP P p] (D : ℕ),
  TensorIso (power p D η.fieldRange.toSubfield) η.fieldRange.toSubfield (power p D T.KK)

def ResidueFieldProperties : Prop := AllSemistableModels k p fun T =>
  (∀ x y, T.restriction (x + y) = T.restriction x + T.restriction y ∧ T.restriction (x * y) = T.restriction x * T.restriction y) ∧
  (∀ x, IsBounded (T.restriction x) ∧ constantCoeff (T.restriction x) = x ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (T.restriction x) = ‖x‖) ∧
  (∀ x : T.KK, x.1 ∈ T.K' → T.restriction x = C x.1) ∧ (∀ x ∈ T.toReductionSetting.ambientAlgebra, x ∈ T.KK) ∧
  ∀ x : T.KK, x.1 ∈ T.toReductionSetting.ambientAlgebra → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (T.restriction x)

def ExistsOrthogonalBasis : Prop := AllSemistableModels k p fun T => T.toReductionSetting.orthogonalComplement

def ExistsWeightFrame : Prop := AllBaseSemistableModels k p fun {K _ _ _ _ _ _ η _ _ _} T => ∀ (r : ℕ) (h₀ : Fin r → K) (S : Finset K),
  LinearIndependent T.K' (fun s => η (h₀ s)) → ∃ (M : ℕ) (hr : r ≤ M) (h : Fin M → K)
    (A : Matrix (Fin M) (Fin M) _), IsWeightFrame T h A ∧ (∀ s, h (Fin.castLE hr s) = h₀ s) ∧
    ∀ g ∈ S, η g ∈ Submodule.span T.K' (Set.range fun a => η (h a))

def ValuationInvariant : Prop := AllBaseSemistableModels k p fun {K P _ _ _ _ _ η _ _ _} T => T.orthogonalComplement → ∀ (M : ℕ) (h : Fin M → K)
  (A : Matrix (Fin M) (Fin M) P), IsWeightFrame T h A → ∀ (E : FieldExtensionData k P) (g : E.Q ≃ₐ[k] E.Q),
    IsIsoOver (Set.range fun h => E.i (η h)) g → DimensionThree.LiesWithin (A.map E.i) (A.map fun x => g (E.i x)) 1

def FiniteExtensionBound : Prop := AllSemistableModels k p fun {K P _ _ _ _ _ _ _ _ _ _} T => T.toReductionSetting.orthogonalComplement → ∀ (M : ℕ) (h : Fin M → K)
  (A : Matrix (Fin M) (Fin M) P), IsWeightFrame T.toReductionSetting h A → T.large h → T.finiteness h A

def AffineSemistableReduction : Prop := AllSemistableModels k p fun {K P _ _ _ _ _ η _ _ _ m} T => ∀ (M : ℕ) (h : Fin M → K)
  (A : Matrix (Fin M) (Fin M) P), IsWeightFrame T.toReductionSetting h A → T.finiteness h A →
    T.toReductionSetting.affineWeight m fun a => ∑ l, A a l * η (h l)

def ExistsFrame : Prop := AllSemistableModels k p fun {K _ _ _ _ _ _ η _ _ _ m} T =>
  (∀ S : Finset K, ∃ (M : ℕ) (h : Fin M → K) (A : Matrix (Fin M) (Fin M) _), IsWeightFrame T.toReductionSetting h A ∧
    T.toReductionSetting.affineWeight m (fun a => ∑ l, A a l * η (h l)) ∧ T.large h ∧
    ∀ g ∈ S, η g ∈ Submodule.span T.K' (Set.range fun a => η (h a))) →
  ∀ (r : ℕ) (h₀ : Fin (r + 1) → K), h₀ 0 = 1 → LinearIndependent T.K' (fun s => η (h₀ s)) →
    ∃ (F : OrthogonalFrame T.toReductionSetting) (hr : r + 1 ≤ F.M), ∀ s, F.h (Fin.castLE hr s) = h₀ s

def ConstantExtension : Prop := AllSemistableModels k p fun {K _ _ _ _ _ _ η _ _ _ _} T => Nonempty (OrthogonalFrame T.toReductionSetting) →
  ∀ g : K, g ≠ 0 → ∃ c ∈ T.K', ‖η g - c‖ < ‖η g‖

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

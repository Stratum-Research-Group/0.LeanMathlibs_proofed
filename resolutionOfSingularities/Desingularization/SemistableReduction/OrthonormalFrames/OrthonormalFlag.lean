import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.OrthonormalFrames.TateAlgebraMembership
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}

noncomputable def HullSetting.restriction (T : HullSetting p η n n' j m) (x : T.KK) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P := subst T.lift (T.taylor x)

structure IsOrthonormalFlag (T : TangentSetting p η n n' j) {M : ℕ} (h : Fin M → K) (A : Matrix (Fin M) (Fin M) P) : Prop where
  mem : ∀ a l, A a l ∈ T.K'
  diag : ∀ a, A a a ∈ T.P₀ ∧ A a a ≠ 0
  tri : ∀ a l, a < l → A a l = 0
  le : ∀ a, ‖∑ l, A a l * η (h l)‖ ≤ 1
  orth : ∀ c : Fin M → P, (∀ a, c a ∈ T.K') → ∀ a, ‖c a‖ ≤ ‖∑ b, c b * ∑ l, A b l * η (h l)‖

noncomputable def HullSetting.restrictCoord (T : HullSetting p η n n' j m) {M : ℕ} (h : Fin M → K) (A : Matrix (Fin M) (Fin M) P)
    (a : Fin M) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P := ∑ l, A a l • T.H.ex ⟨h l, trivial⟩

def HullSetting.IsLarge (T : HullSetting p η n n' j m) {M : ℕ} (h : Fin M → K) : Prop :=
  (∀ l, (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) ∈ Submodule.span P (Set.range fun a => T.H.ex ⟨h a, trivial⟩)) ∧
  ∃ y : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, (∀ l, y l ∈ Submodule.span T.K' (Set.range fun a => T.H.ex ⟨h a, trivial⟩) ∧ CoeffsNormLeOne (y l)) ∧
    ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval y G)

def HullSetting.ReductionFinite (T : HullSetting p η n n' j m) {M : ℕ} (h : Fin M → K) (A : Matrix (Fin M) (Fin M) P) : Prop :=
  ∃ (s : ℕ) (b : Fin s → MvPolynomial (Fin m) P), (∀ i I, ‖(b i).coeff I‖ ≤ 1) ∧
    ∀ G : MvPolynomial (Fin m) P, (∀ I, ‖G.coeff I‖ ≤ 1) →
      ∃ c : Fin s → MvPolynomial (Fin M) P, (∀ i I, ‖(c i).coeff I‖ ≤ 1) ∧
        Desingularization.NonarchimedeanAnalysis.supNorm ((G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) - ∑ i, MvPolynomial.aeval (T.restrictCoord h A) (c i) * (b i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)) < 1

def TangentSetting.TateDecomposition (T : TangentSetting p η n n' j) (m : ℕ) {M : ℕ} (x : Fin M → P) : Prop :=
  ∃ (W : Fin m → MvPolynomial (Fin M) P) (s : ℕ) (b : Fin s → P), (∀ l I, (W l).coeff I ∈ T.K' ∧ ‖(W l).coeff I‖ ≤ 1) ∧
    IsGaussVariables T.K' (fun l => MvPolynomial.eval x (W l)) ∧ (∀ i, b i ∈ T.adjoinClosure ∧ ‖b i‖ ≤ 1) ∧
    ∀ y ∈ T.adjoinClosure, ∃ c : Fin s → P, (∀ i, MemTateAlgebra T.K' (fun l => MvPolynomial.eval x (W l)) ‖y‖ (c i)) ∧
      y = ∑ i, c i * b i
end

variable (k : Type u) [Field k] (p : ℕ)

def ForallBaseData (X : ∀ {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    {η : K →ₐ[k] P} {n n' j : ℕ}, TangentSetting p η n n' j → Prop) : Prop :=
  ∀ (K P : Type u) [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (η : K →ₐ[k] P) (n n' j : ℕ) (T : TangentSetting p η n n' j), Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P → X T
def ForallHullData (X : ∀ {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    {η : K →ₐ[k] P} {n n' j m : ℕ}, HullSetting p η n n' j m → Prop) : Prop :=
  ∀ (K P : Type u) [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (η : K →ₐ[k] P) (n n' j m : ℕ) (T : HullSetting p η n n' j m), Algebra.EssFiniteType k K → X T

def TaylorFactors : Prop := ForallBaseData k p fun {_ P _ _ _ _ _ _ _ _ j} T => ∃ tay' : T.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P,
  (∀ x, constantCoeff (tay' x) = x) ∧ (∀ m, tay' (T.u m) = C (T.u m : P) + X m) ∧
  (∀ x I, ‖coeff I (tay' x)‖ ≤ ‖x‖) ∧ ∀ x : T.K', T.taylor ⟨x, T.le₂ x.2⟩ = subst T.st (tay' x)

def TaylorPoints : Prop := ForallBaseData k p fun {_ P _ _ _ _ _ _ n n' _} T => ∀ E : BigIsometricExtension k P,
  (∀ a : Fin n ⊕ Fin n' → E.Q, (∀ m, ‖a m‖ < 1) → ∃ g : E.Q ≃ₐ[k] E.Q, Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧
    ∀ x : T.KK, g (E.i x) = Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E.i : P →+* E.Q) (T.taylor x))) ∧
  ∀ (φ : T.KK →+* E.Q) (c : ℝ), c < 1 → (∀ x, ‖φ x - E.i x‖ ≤ c * ‖x‖) →
    ∀ x, φ x = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => φ (T.ε m) - E.i (T.ε m)) (map (E.i : P →+* E.Q) (T.taylor x))

def TensorIsometric [Fact p.Prime] : Prop := ForallHullData k p fun {_ P _ _ _ _ _ η _ _ _ _} T => ∀ [CharP P p] (D : ℕ),
  HasTensorNorm (iterateFrobeniusImage p D η.fieldRange.toSubfield) η.fieldRange.toSubfield (iterateFrobeniusImage p D T.KK)

def RestrictionIsometric : Prop := ForallHullData k p fun T =>
  (∀ x y, T.restriction (x + y) = T.restriction x + T.restriction y ∧ T.restriction (x * y) = T.restriction x * T.restriction y) ∧
  (∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T.restriction x) ∧ constantCoeff (T.restriction x) = x ∧ Desingularization.NonarchimedeanAnalysis.supNorm (T.restriction x) = ‖x‖) ∧
  (∀ x : T.KK, x.1 ∈ T.K' → T.restriction x = C x.1) ∧ (∀ x ∈ T.toTangentSetting.adjoinClosure, x ∈ T.KK) ∧
  ∀ x : T.KK, x.1 ∈ T.toTangentSetting.adjoinClosure → Desingularization.NonarchimedeanAnalysis.IsRestricted (T.restriction x)

def AllOrthonormal : Prop := ForallHullData k p fun T => T.toTangentSetting.OrthonormalPreserved

def ExistsOrthonormalFlag : Prop := ForallBaseData k p fun {K _ _ _ _ _ _ η _ _ _} T => ∀ (r : ℕ) (h₀ : Fin r → K) (S : Finset K),
  LinearIndependent T.K' (fun s => η (h₀ s)) → ∃ (M : ℕ) (hr : r ≤ M) (h : Fin M → K)
    (A : Matrix (Fin M) (Fin M) _), IsOrthonormalFlag T h A ∧ (∀ s, h (Fin.castLE hr s) = h₀ s) ∧
    ∀ g ∈ S, η g ∈ Submodule.span T.K' (Set.range fun a => η (h a))

def FlagInvariantOfIso : Prop := ForallBaseData k p fun {K P _ _ _ _ _ η _ _ _} T => T.OrthonormalPreserved → ∀ (M : ℕ) (h : Fin M → K)
  (A : Matrix (Fin M) (Fin M) P), IsOrthonormalFlag T h A → ∀ (E : BigIsometricExtension k P) (g : E.Q ≃ₐ[k] E.Q),
    IsIsometryFixing (Set.range fun h => E.i (η h)) g → UnipotentFrames.MatrixDistLe (A.map E.i) (A.map fun x => g (E.i x)) 1

def ReductionFiniteOfLarge : Prop := ForallHullData k p fun {K P _ _ _ _ _ _ _ _ _ _} T => T.toTangentSetting.OrthonormalPreserved → ∀ (M : ℕ) (h : Fin M → K)
  (A : Matrix (Fin M) (Fin M) P), IsOrthonormalFlag T.toTangentSetting h A → T.IsLarge h → T.ReductionFinite h A

def TateDecompositionOfFlag : Prop := ForallHullData k p fun {K P _ _ _ _ _ η _ _ _ m} T => ∀ (M : ℕ) (h : Fin M → K)
  (A : Matrix (Fin M) (Fin M) P), IsOrthonormalFlag T.toTangentSetting h A → T.ReductionFinite h A →
    T.toTangentSetting.TateDecomposition m fun a => ∑ l, A a l * η (h l)

def FrameExtension : Prop := ForallHullData k p fun {K _ _ _ _ _ _ η _ _ _ m} T =>
  (∀ S : Finset K, ∃ (M : ℕ) (h : Fin M → K) (A : Matrix (Fin M) (Fin M) _), IsOrthonormalFlag T.toTangentSetting h A ∧
    T.toTangentSetting.TateDecomposition m (fun a => ∑ l, A a l * η (h l)) ∧ T.IsLarge h ∧
    ∀ g ∈ S, η g ∈ Submodule.span T.K' (Set.range fun a => η (h a))) →
  ∀ (r : ℕ) (h₀ : Fin (r + 1) → K), h₀ 0 = 1 → LinearIndependent T.K' (fun s => η (h₀ s)) →
    ∃ (F : OrthonormalFlagFrame T.toTangentSetting) (hr : r + 1 ≤ F.M), ∀ s, F.h (Fin.castLE hr s) = h₀ s

def ResidueConstant : Prop := ForallHullData k p fun {K _ _ _ _ _ _ η _ _ _ _} T => Nonempty (OrthonormalFlagFrame T.toTangentSetting) →
  ∀ g : K, g ≠ 0 → ∃ c ∈ T.K', ‖η g - c‖ < ‖η g‖

end Desingularization.SemistableReduction.AffinoidFrames

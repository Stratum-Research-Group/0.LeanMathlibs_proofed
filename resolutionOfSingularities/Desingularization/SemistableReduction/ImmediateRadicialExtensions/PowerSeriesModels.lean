import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.FiberHullStates
import Desingularization.CompleteValuedFields.AffineLineFibrationDefs

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields

def CoeffsNormLeOne {σ : Type} {P : Type u} [NormedField P] (f : MvPowerSeries σ P) : Prop := ∀ I, ‖coeff I f‖ ≤ 1

def HasConstantNorm {σ : Type} {P : Type u} [NormedField P] (f : MvPowerSeries σ P) : Prop :=
  constantCoeff f ≠ 0 ∧ ∀ I, ‖coeff I f‖ ≤ ‖constantCoeff f‖

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]

structure PowerSeriesModel (p : ℕ) (ι : K →ₐ[k] P) {n : ℕ} (t : Fin n → K) (j : ℕ) where
  M : IntermediateField k K
  a : ℕ
  pow_mem : ∀ g : K, g ^ p ^ a ∈ M
  base_mem : ∀ m : Desingularization.NonarchimedeanAnalysis.FinBelow n j, t m.1 ∈ M
  Φ : M →ₐ[k] MvPowerSeries (Fin n) P
  vc : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p (ι.comp M.val) Φ
  base : ∀ m : Desingularization.NonarchimedeanAnalysis.FinBelow n j, Desingularization.NonarchimedeanAnalysis.VarsSubset {m' : Fin n | (m' : ℕ) < j} (Φ ⟨t m.1, base_mem m⟩)

namespace PowerSeriesModel
variable {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} (S : PowerSeriesModel p ι t j)

def HasFiberRestrictionCoordsBoundingCoeffs : Prop :=
  ∃ y : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) P,
    (∀ l, y l ∈ Submodule.span P (Set.range fun h : S.M => restrictToFrameVariables (j := j) (S.Φ h)) ∧ CoeffsNormLeOne (y l)) ∧
    ∀ (G : MvPolynomial (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) P) I, ∃ I', ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval y G)‖

end PowerSeriesModel
end

variable (k : Type u) [Field k] (p : ℕ)

def ExistsPowerSeriesModel {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0) {n : ℕ} (t : Fin n → K) (j : ℕ) :
    Prop :=
  ∃ (P : Type u) (_ : NormedField P) (_ : IsUltrametricDist P) (_ : Algebra k P) (ι : K →ₐ[k] P),
    Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P ∧ (∀ g, ‖ι g‖ = v g) ∧ ∃ S : PowerSeriesModel p ι t j, S.HasFiberRestrictionCoordsBoundingCoeffs

def ThickOfRadicialSubfield : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0), Algebra.EssFiniteType k K → HasBoundedDerivations k v →
    ∀ (M : IntermediateField k K) (a : ℕ), (∀ g : K, g ^ p ^ a ∈ M) →
      HasBoundedDerivations k (v.comap (algebraMap M K))

def ExistsPthRootChart : Prop :=
  ∀ (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P], Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (f : MvPowerSeries σ P) (i : σ), Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f →
      coeff (Finsupp.single i 1) f ≠ 0 →
      (∀ m I, ‖coeff I (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m f)‖ ≤ ‖coeff (Finsupp.single i 1) f‖) →
      ∃ (c : σ → MvPowerSeries σ P) (g : MvPowerSeries σ P),
        (∀ m, CoeffsNormLeOne (c m) ∧ constantCoeff (c m) = 0) ∧
        ‖Matrix.det (Matrix.of fun l m => coeff (Finsupp.single m 1) (c l))‖ = 1 ∧ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧
        g ^ p = subst (fun m => if m = i then (X m : MvPowerSeries σ P) ^ p else X m) (subst c f) ∧
        coeff (Finsupp.single i 1) g ≠ 0

def IsLineFlow {σ : Type} [DecidableEq σ] {P : Type u} [NormedField P] (β : σ → MvPowerSeries σ P) (i : σ)
    (lam : P) (φ : σ → MvPowerSeries (Option σ) P) : Prop :=
  (∀ m, CoeffsNormLeOne (φ m) ∧ constantCoeff (φ m) = 0) ∧
  (∀ m (I : σ →₀ ℕ), coeff (Finsupp.mapDomain some I) (φ m) = coeff I (X m : MvPowerSeries σ P)) ∧
  ∀ m, subst φ (β m) = subst (fun m' => (X (some m') : MvPowerSeries (Option σ) P)) (β m) +
    if m = i then C lam * X none else 0

noncomputable def taylorExpansionAt {P : Type u} [NormedField P] (e₀ : P) (H : PowerSeries P) : PowerSeries P :=
  PowerSeries.mk fun m => ∑' l : ℕ, ((l + m).choose m : P) * PowerSeries.coeff (l + m) H * e₀ ^ l

def ArtinSchreierSplitsOn {P : Type u} [NormedField P] (π : P) (H : PowerSeries P) (e₀ : P) (r : ℝ) : Prop :=
  ∃ y : PowerSeries P, y ^ p - PowerSeries.C (π ^ (p - 1)) * y = taylorExpansionAt e₀ H ∧
    Filter.Tendsto (fun m => ‖PowerSeries.coeff m y‖ * r ^ m) Filter.atTop (nhds 0)

end Desingularization.SemistableReduction.AlgClosedValuedFields

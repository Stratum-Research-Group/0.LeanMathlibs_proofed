import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.UniformizationCharts
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.KummerHom
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves

def IntegralityCondition {σ : Type} {P : Type u} [NormedField P] (f : MvPowerSeries σ P) : Prop := ∀ I, ‖coeff I f‖ ≤ 1

def HasConstantNorm {σ : Type} {P : Type u} [NormedField P] (f : MvPowerSeries σ P) : Prop :=
  constantCoeff f ≠ 0 ∧ ∀ I, ‖coeff I f‖ ≤ ‖constantCoeff f‖

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]

structure ChartPredatum (p : ℕ) (ι : K →ₐ[k] P) {n : ℕ} (t : Fin n → K) (j : ℕ) where
  M : IntermediateField k K
  a : ℕ
  pow_mem : ∀ g : K, g ^ p ^ a ∈ M
  base_mem : ∀ m : basisSet n j, t m.1 ∈ M
  Φ : M →ₐ[k] MvPowerSeries (Fin n) P
  vc : IsValuationCompatible p (ι.comp M.val) Φ
  base : ∀ m : basisSet n j, SupportedIn {m' : Fin n | (m' : ℕ) < j} (Φ ⟨t m.1, base_mem m⟩)

namespace ChartPredatum
variable {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} (S : ChartPredatum p ι t j)

def ideal : Prop :=
  ∃ y : valuationVector n j → MvPowerSeries (valuationVector n j) P,
    (∀ l, y l ∈ Submodule.span P (Set.range fun h : S.M => fiber (j := j) (S.Φ h)) ∧ IntegralityCondition (y l)) ∧
    ∀ (G : MvPolynomial (valuationVector n j) P) I, ∃ I', ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval y G)‖

end ChartPredatum
end

variable (k : Type u) [Field k] (p : ℕ)

def ChartState {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0) {n : ℕ} (t : Fin n → K) (j : ℕ) :
    Prop :=
  ∃ (P : Type u) (_ : NormedField P) (_ : IsUltrametricDist P) (_ : Algebra k P) (ι : K →ₐ[k] P),
    LargeAction k P ∧ (∀ g, ‖ι g‖ = v g) ∧ ∃ S : ChartPredatum p ι t j, S.ideal

def ThickSubset : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (v : Valuation K ℝ≥0), Algebra.EssFiniteType k K → IsBroad k v →
    ∀ (M : IntermediateField k K) (a : ℕ), (∀ g : K, g ^ p ^ a ∈ M) →
      IsBroad k (v.comap (algebraMap M K))

def RootChart : Prop :=
  ∀ (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P], LargeAction k P →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (f : MvPowerSeries σ P) (i : σ), IsBounded f →
      coeff (Finsupp.single i 1) f ≠ 0 →
      (∀ m I, ‖coeff I (pairing m f)‖ ≤ ‖coeff (Finsupp.single i 1) f‖) →
      ∃ (c : σ → MvPowerSeries σ P) (g : MvPowerSeries σ P),
        (∀ m, IntegralityCondition (c m) ∧ constantCoeff (c m) = 0) ∧
        ‖Matrix.det (Matrix.of fun l m => coeff (Finsupp.single m 1) (c l))‖ = 1 ∧ IsBounded g ∧
        g ^ p = subst (fun m => if m = i then (X m : MvPowerSeries σ P) ^ p else X m) (subst c f) ∧
        coeff (Finsupp.single i 1) g ≠ 0

def IsFlow {σ : Type} [DecidableEq σ] {P : Type u} [NormedField P] (β : σ → MvPowerSeries σ P) (i : σ)
    (lam : P) (φ : σ → MvPowerSeries (Option σ) P) : Prop :=
  (∀ m, IntegralityCondition (φ m) ∧ constantCoeff (φ m) = 0) ∧
  (∀ m (I : σ →₀ ℕ), coeff (Finsupp.mapDomain some I) (φ m) = coeff I (X m : MvPowerSeries σ P)) ∧
  ∀ m, subst φ (β m) = subst (fun m' => (X (some m') : MvPowerSeries (Option σ) P)) (β m) +
    if m = i then C lam * X none else 0

noncomputable def recenter {P : Type u} [NormedField P] (e₀ : P) (H : PowerSeries P) : PowerSeries P :=
  PowerSeries.mk fun m => ∑' l : ℕ, ((l + m).choose m : P) * PowerSeries.coeff (l + m) H * e₀ ^ l

def SplitsOn {P : Type u} [NormedField P] (π : P) (H : PowerSeries P) (e₀ : P) (r : ℝ) : Prop :=
  ∃ y : PowerSeries P, y ^ p - PowerSeries.C (π ^ (p - 1)) * y = recenter e₀ H ∧
    Filter.Tendsto (fun m => ‖PowerSeries.coeff m y‖ * r ^ m) Filter.atTop (nhds 0)

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves

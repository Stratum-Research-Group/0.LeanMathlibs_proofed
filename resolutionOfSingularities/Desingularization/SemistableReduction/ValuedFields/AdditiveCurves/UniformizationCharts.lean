import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.AdaptedBases
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ValuedCharts
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.FlatModelFrame
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves

noncomputable def fiber {n j : ℕ} {P : Type u} [CommRing P] (f : MvPowerSeries (Fin n) P) :
    MvPowerSeries (valuationVector n j) P := fun I => coeff (Finsupp.mapDomain Subtype.val I) f

structure UniformizationChart (k K : Type u) [Field k] [Field K] [Algebra k K] (v : Valuation K ℝ≥0) (p : ℕ)
    {n : ℕ} (t : Fin n → K) (j : ℕ) where
  P : Type u
  [nf : NormedField P]
  [um : IsUltrametricDist P]
  [alg : Algebra k P]
  big : LargeAction k P
  ι : K →ₐ[k] P
  iso : ∀ g, ‖ι g‖ = v g
  F : IntermediateField k P
  y : Fin n → F
  e : Fin n → ℕ
  root : ∀ m, (y m : P) ^ p ^ e m = ι (t m)
  e_anti : ∀ m m' : Fin n, m ≤ m' → e m' ≤ e m
  e_base : ∀ m m' : Fin n, (m : ℕ) < j → (m' : ℕ) < j → e m = e m'
  F_eq : F = ι.fieldRange ⊔ IntermediateField.adjoin k (Set.range fun m => (y m : P))
  Φ : F →ₐ[k] MvPowerSeries (Fin n) P
  vc : IsValuationCompatible p F.val Φ
  base : ∀ m : Fin n, (m : ℕ) < j → SupportedIn {m' : Fin n | (m' : ℕ) < j} (Φ (y m))
  hv : valuationVector n j → MvPowerSeries (valuationVector n j) P
  hv_mem : ∀ l, hv l ∈ Submodule.span P (Set.range fun h : F => fiber (j := j) (Φ h))
  hv_zero : ∀ l, constantCoeff (hv l) = 0
  hv_le : ∀ l I, ‖coeff I (hv l)‖ ≤ 1
  hv_jac : ‖Matrix.det (Matrix.of fun l m : valuationVector n j => coeff (Finsupp.single m 1) (hv l))‖ = 1
  ex : F →ₐ[k] MvPowerSeries (valuationVector n j) P
  ex_restr : ∀ h, IsRestricted (ex h)
  ex_eq : ∀ h, subst hv (ex h) = fiber (j := j) (Φ h)
  cls : ∀ h : F, h ≠ 0 → ∀ I, I ≠ 0 → ‖coeff I (ex h)‖ < ‖(h : P)‖

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves

import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.UnitMonomialExpansion
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.TaylorStableIdeals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ChartMonomialTerms

open scoped BigOperators NNReal
open MvPowerSeries IsLocalRing

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.MonomialHasseExpansion
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra

structure LogCoordTaylorData (k K : Type u) [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] where
  R : Subalgebra vk.integer K
  πR : Set K
  L : LogCoordinates R πR
  τ : K →ₐ[k] MvPowerSeries (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) K
  h0 : ∀ f, constantCoeff (τ f) = f
  hT : IsLogTranslation L 1 τ
  hK : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f)
  hy : ∀ j, L.y j ≠ 0
  isU_iff : ∀ x : R, IsUnitIn R (x : K) ↔ IsUnit x

namespace LogCoordTaylorData
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (Q : LogCoordTaylorData k K vk)

abbrev TaylorIndex := Fin Q.L.r ⊕ Fin Q.L.c ⊕ Fin Q.L.d

noncomputable def taylorFun (f : Q.R) : MvPowerSeries Q.TaylorIndex Q.R := fun N => ⟨coeff N (Q.τ f), Q.hK f f.2 N⟩

theorem map_taylorFun (f : Q.R) : MvPowerSeries.map Q.R.val.toRingHom (Q.taylorFun f) = Q.τ f := by
  ext N; rw [coeff_map]; rfl

theorem map_subalgebra_val_injective : Function.Injective (MvPowerSeries.map (σ := Q.TaylorIndex) Q.R.val.toRingHom) := by
  intro F G h; ext N
  have := congrArg (coeff N) h
  rw [coeff_map, coeff_map] at this
  exact this

noncomputable def taylorRingHom : Q.R →+* MvPowerSeries Q.TaylorIndex Q.R where
  toFun := Q.taylorFun
  map_one' := Q.map_subalgebra_val_injective (by rw [map_taylorFun, map_one, OneMemClass.coe_one, map_one])
  map_mul' f g := Q.map_subalgebra_val_injective (by rw [map_taylorFun, map_mul, map_taylorFun, map_taylorFun, MulMemClass.coe_mul, map_mul])
  map_zero' := Q.map_subalgebra_val_injective (by rw [map_taylorFun, map_zero, ZeroMemClass.coe_zero, map_zero])
  map_add' f g := Q.map_subalgebra_val_injective (by
    rw [map_taylorFun, RingHom.map_add, map_taylorFun, map_taylorFun, AddMemClass.coe_add]
    exact Q.τ.toRingHom.map_add (f : K) (g : K))

theorem coeff_taylorRingHom (f : Q.R) (N : Q.TaylorIndex →₀ ℕ) : ((coeff N (Q.taylorRingHom f) : Q.R) : K) = coeff N (Q.τ f) := rfl

noncomputable def hasse (N : Q.TaylorIndex →₀ ℕ) : Q.R →+ Q.R where
  toFun f := coeff N (Q.taylorRingHom f)
  map_zero' := by rw [map_zero, map_zero]
  map_add' f g := by rw [RingHom.map_add, (coeff N).map_add]

theorem hasse_coe (N : Q.TaylorIndex →₀ ℕ) (f : Q.R) : ((Q.hasse N f : Q.R) : K) = coeff N (Q.τ f) := rfl

theorem hasse_zero (f : Q.R) : Q.hasse 0 f = f := by
  apply Subtype.ext
  rw [hasse_coe, coeff_zero_eq_constantCoeff_apply, Q.h0]

theorem hasse_mul (N : Q.TaylorIndex →₀ ℕ) (f g : Q.R) :
    Q.hasse N (f * g) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal N, Q.hasse x.1 f * Q.hasse x.2 g := by
  show coeff N (Q.taylorRingHom (f * g)) = _
  rw [map_mul, coeff_mul]
  rfl

theorem freeParameters_mem (j : Fin Q.L.c) : Q.L.y j ∈ Q.R := by
  have : Q.L.y j ∈ nonunitsIn Q.R := by rw [Q.L.maxl]; exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  exact this.1

noncomputable def coordUnit : Q.TaylorIndex → Kˣ := Sum.elim Q.L.e (Sum.elim (fun j => Units.mk0 (Q.L.y j) (Q.hy j)) (fun _ => 1))

noncomputable def laurentMonomial (p : Q.TaylorIndex → ℤ) : K := ((∏ i, Q.coordUnit i ^ p i : Kˣ) : K)

noncomputable def fieldMonomial (p : ℤ × (Q.TaylorIndex → ℤ)) : K := algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ p.1) * Q.laurentMonomial p.2

def isYDirection : Q.TaylorIndex → Bool := Sum.elim (fun _ => false) (Sum.elim (fun _ => true) (fun _ => false))
def isWDirection : Q.TaylorIndex → Bool := Sum.elim (fun _ => false) (Sum.elim (fun _ => false) (fun _ => true))

def IsExponent (p : ℤ × (Q.TaylorIndex → ℤ)) : Prop :=
  (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ p.1, fun i => p.2 (Sum.inl i)) ∈ Q.L.monoid ∧ (∀ j, 0 ≤ p.2 (Sum.inr (Sum.inl j))) ∧
    ∀ j, p.2 (Sum.inr (Sum.inr j)) = 0

noncomputable def yPart (p : ℤ × (Q.TaylorIndex → ℤ)) : Q.TaylorIndex →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => if Q.isYDirection i then (p.2 i).toNat else 0)

open Classical in
noncomputable def monomial (p : ℤ × (Q.TaylorIndex → ℤ)) : Q.R := if h : Q.IsExponent p ∧ Q.fieldMonomial p ∈ Q.R then ⟨Q.fieldMonomial p, h.2⟩ else 0

end LogCoordTaylorData

def MonomialsInSubalgebra : Prop :=
  ∀ (k K : Type u) [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (Q : LogCoordTaylorData k K vk),
    (∀ p, Q.IsExponent p → Q.fieldMonomial p ∈ Q.R) ∧ (∀ p q, Q.fieldMonomial (p + q) = Q.fieldMonomial p * Q.fieldMonomial q) ∧ Q.fieldMonomial 0 = 1 ∧
    (∀ p q, Q.IsExponent p → Q.IsExponent q → Q.IsExponent (p + q)) ∧ Q.IsExponent 0 ∧ (∀ i, Q.isYDirection i = true → Q.IsExponent (0, Pi.single i 1)) ∧
    (Q.L.m ≠ 0 → Q.IsExponent (1, 0))

def LogHasseMonomialFormula : Prop :=
  ∀ (k K : Type u) [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (Q : LogCoordTaylorData k K vk),
    (∀ p, Q.IsExponent p → ∀ N, Q.fieldMonomial (yExponentPair Q.isYDirection N) * coeff N (Q.τ (Q.fieldMonomial p)) = ((coeffProdOneAddXZpow p.2 N : Q.R) : K) * Q.fieldMonomial p) ∧
    (∀ p, Q.IsExponent p → ∀ N : Q.TaylorIndex →₀ ℕ, (∃ i, Q.isWDirection i = true ∧ N i ≠ 0) → (coeffProdOneAddXZpow p.2 N : Q.R) = 0) ∧
    (∀ p, Q.IsExponent p → (coeffProdOneAddXZpow p.2 (Q.yPart p) : Q.R) = 1 ∧ Q.IsExponent (p - yExponentPair Q.isYDirection (Q.yPart p)) ∧
      (∀ i, Q.isYDirection i = true → (p - yExponentPair Q.isYDirection (Q.yPart p)).2 i = 0) ∧ p = yExponentPair Q.isYDirection (Q.yPart p) + (p - yExponentPair Q.isYDirection (Q.yPart p)))

def MaximalIdealSpanByMonomials : Prop :=
  ∀ (k K : Type u) [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [Field K] [Algebra k K] (Q : LogCoordTaylorData k K vk) [IsLocalRing Q.R],
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk → IsDiscreteBase vk → Q.L.m ≠ 0 → maximalIdeal Q.R = Ideal.span {x | ∃ p, Q.IsExponent p ∧ p ≠ 0 ∧ x = Q.monomial p}

def ExponentMonoidFG : Prop :=
  ∀ (k K : Type u) [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (Q : LogCoordTaylorData k K vk),
    IsDiscreteBase vk → Q.L.m ≠ 0 → ∃ G : Finset (ℤ × (Q.TaylorIndex → ℤ)), (∀ g ∈ G, Q.IsExponent g ∧ g ≠ 0) ∧
      ∀ p, Q.IsExponent p → p ∈ AddSubmonoid.closure (G : Set (ℤ × (Q.TaylorIndex → ℤ)))

def ExistsApproxConstantLift : Prop :=
  ∀ (k K : Type u) [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (Q : LogCoordTaylorData k K vk) [IsLocalRing Q.R],
    (∀ (n : ℕ) (N : Q.TaylorIndex →₀ ℕ) (x : Q.R), x ∈ maximalIdeal Q.R ^ n → Q.hasse N x ∈ maximalIdeal Q.R ^ (n - yDegree Q.isYDirection N)) →
    ∀ (n : ℕ) (u : Q.R), ∃ l, u - l ∈ maximalIdeal Q.R ∧ ∀ N : Q.TaylorIndex →₀ ℕ, (∀ i, Q.isWDirection i = true → N i = 0) →
      N ≠ 0 → Q.hasse N l ∈ maximalIdeal Q.R ^ (n - N.degree)

end Desingularization.SemistableReduction.LevelIdeals.MonomialHasseExpansion

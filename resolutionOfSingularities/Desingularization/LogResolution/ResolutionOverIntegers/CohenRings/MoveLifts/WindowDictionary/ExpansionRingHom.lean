import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoveSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ValuationBoundOfCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation
open MvPowerSeries

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

namespace MovesSymmetric

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {kb K : Type u} [Field kb] [Field K] [Algebra kb K]

noncomputable def integralValueHom {A : Subalgebra kb K} (ζ : TiltPoint V kb K) (hA : A ≤ ζ.R)
    (hO : ∀ x : A, ∃ c : O, ζ.η ⟨x, hA x.2⟩ = algebraMap O (FractionRing O) c) : A →+* O where
  toFun x := (hO x).choose
  map_one' := by
    apply ExistsChartFormOfTiltPoint.inj
    rw [← (hO 1).choose_spec, map_one]
    have e : (⟨((1 : A) : K), hA (1 : A).2⟩ : ζ.R) = 1 := Subtype.ext rfl
    rw [e, map_one]
  map_mul' x y := by
    apply ExistsChartFormOfTiltPoint.inj
    rw [← (hO (x * y)).choose_spec, map_mul, ← (hO x).choose_spec, ← (hO y).choose_spec, ← map_mul]
    rfl
  map_zero' := by
    apply ExistsChartFormOfTiltPoint.inj
    rw [← (hO 0).choose_spec, map_zero]
    have e : (⟨((0 : A) : K), hA (0 : A).2⟩ : ζ.R) = 0 := Subtype.ext rfl
    rw [e, map_zero]
  map_add' x y := by
    apply ExistsChartFormOfTiltPoint.inj
    rw [← (hO (x + y)).choose_spec, map_add, ← (hO x).choose_spec, ← (hO y).choose_spec, ← map_add]
    rfl

theorem residueMap_eq_algebraMap_integralValueHom {A : Subalgebra kb K} (ζ : TiltPoint V kb K) (hA : A ≤ ζ.R)
    (hO : ∀ x : A, ∃ c : O, ζ.η ⟨x, hA x.2⟩ = algebraMap O (FractionRing O) c) (x : A) :
    ζ.η ⟨x, hA x.2⟩ = algebraMap O (FractionRing O) (integralValueHom ζ hA hO x) := (hO x).choose_spec

noncomputable def expansionOn (A : Subalgebra kb K) (q : LocalPresentation kb K) (hco : ∀ f ∈ A, HasCoeffsIn (A : Set K) (q.τ f)) (f : A) :
    MvPowerSeries (Fin q.N) A := fun d => ⟨coeff d (q.τ f), hco f f.2 d⟩

theorem map_val_expansionOn (A : Subalgebra kb K) (q : LocalPresentation kb K) (hco : ∀ f ∈ A, HasCoeffsIn (A : Set K) (q.τ f)) (f : A) :
    MvPowerSeries.map (A.val : A →+* K) (expansionOn A q hco f) = q.τ f := by
  ext d; rw [coeff_map]; rfl

theorem eq_of_map_val_eq {A : Subalgebra kb K} {σ : Type} {F G : MvPowerSeries σ A}
    (h : MvPowerSeries.map (A.val : A →+* K) F = MvPowerSeries.map (A.val : A →+* K) G) : F = G := by
  ext d
  have := congrArg (coeff d) h
  rwa [coeff_map, coeff_map] at this

noncomputable def expansionRingHom (A : Subalgebra kb K) (q : LocalPresentation kb K) (hco : ∀ f ∈ A, HasCoeffsIn (A : Set K) (q.τ f)) :
    A →+* MvPowerSeries (Fin q.N) A where
  toFun := expansionOn A q hco
  map_one' := eq_of_map_val_eq (by rw [map_val_expansionOn, map_one, OneMemClass.coe_one, map_one])
  map_mul' f g := eq_of_map_val_eq (by rw [map_val_expansionOn, map_mul, map_val_expansionOn, map_val_expansionOn, Subalgebra.coe_mul, map_mul])
  map_zero' := eq_of_map_val_eq (by rw [map_val_expansionOn, map_zero, ZeroMemClass.coe_zero, map_zero])
  map_add' f g := eq_of_map_val_eq (by rw [map_val_expansionOn, map_add, map_val_expansionOn, map_val_expansionOn, Subalgebra.coe_add, map_add])

theorem map_val_expansionRingHom (A : Subalgebra kb K) (q : LocalPresentation kb K) (hco : ∀ f ∈ A, HasCoeffsIn (A : Set K) (q.τ f)) (f : A) :
    MvPowerSeries.map (A.val : A →+* K) (expansionRingHom A q hco f) = q.τ f := map_val_expansionOn A q hco f

theorem constantCoeff_expansionRingHom (A : Subalgebra kb K) (q : LocalPresentation kb K) (hco : ∀ f ∈ A, HasCoeffsIn (A : Set K) (q.τ f)) (f : A) :
    constantCoeff (expansionRingHom A q hco f) = f := by
  apply Subtype.ext
  show coeff 0 (q.τ f) = f
  rw [coeff_zero_eq_constantCoeff_apply]; exact q.id0 f

theorem v_eval_sub_constantCoeff_le_sup {N : ℕ} (a : Fin N → O) (ψ : MvPowerSeries (Fin N) O →+* O) (hψ : IsPowerSeriesEval V a ψ)
    (F : MvPowerSeries (Fin N) O) :
    V.v (ψ F - constantCoeff F) ≤ Finset.univ.sup fun i => V.v (a i) := by
  have h := hψ.2.2 1 (F - C (constantCoeff F)) (fun d hd => by
    have hd0 : d = 0 := by
      ext i
      have : d i ≤ ∑ j, d j := Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)
      simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
    subst hd0
    rw [map_sub, coeff_C, if_pos rfl, coeff_zero_eq_constantCoeff_apply, sub_self])
  rwa [map_sub, hψ.2.1, pow_one] at h

end MovesSymmetric

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

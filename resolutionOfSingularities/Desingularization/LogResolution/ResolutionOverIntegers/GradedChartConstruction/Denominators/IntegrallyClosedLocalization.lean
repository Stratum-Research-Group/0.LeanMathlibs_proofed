import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.MonomialDenominators
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.TrivialSeminormOnPieces
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

universe u

namespace IntegralClosureLocalization

variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem isIntegral_of_mem {A : Subalgebra k L} {y : L} (hy : y ∈ A) : IsIntegral A y :=
  isIntegral_algebraMap (R := A) (A := L) (x := (⟨y, hy⟩ : A))

theorem isIntegral_of_le {S S' : Subalgebra k L} (h : S ≤ S') {x : L} (hx : IsIntegral S x) : IsIntegral S' x := by
  let : Algebra S S' := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower S S' L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact hx.tower_top

theorem mem_normalization_iff {A : Subalgebra k L} {x : L} : x ∈ normalization A ↔ IsIntegral A x := by
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact hx
    | algebraMap r => exact isIntegral_of_mem (A.algebraMap_mem r)
    | add x y _ _ a b => exact a.add b
    | mul x y _ _ a b => exact a.mul b
  · intro hx
    exact Algebra.subset_adjoin hx

theorem le_normalization (A : Subalgebra k L) : A ≤ normalization A := fun _ hy =>
  mem_normalization_iff.2 (isIntegral_of_mem hy)

end IntegralClosureLocalization

open Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.IntegralClosureLocalization

variable (k : Type u) [CommRing k]

theorem integrallyClosedNormalization : IntegrallyClosedNormalization k := by
  intro L _ _ A x hx
  let : Algebra A (normalization A) := (Subalgebra.inclusion (le_normalization A)).toRingHom.toAlgebra
  have : IsScalarTower A (normalization A) L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsIntegral A (normalization A) :=
    ⟨fun y => IsIntegral.tower_bot (B := L) Subtype.val_injective (mem_normalization_iff.1 y.2)⟩
  exact mem_normalization_iff.2 (isIntegral_trans x hx)

theorem isLocalSubalgebra_localizationAt {L : Type u} [Field L] [Algebra k L] (A : Subalgebra k L) (P : Ideal A) (hP : P.IsPrime) :
    IsLocalSubalgebra k (localizationAt A P) := fun _ hx _ hy h => TrivialSeminorm.isUnitIn_or_of_isUnitIn_add hP hx hy h

theorem integrallyClosedLocalization : IntegrallyClosedLocalization k := by
  intro L _ _ A P hP hA x hx
  let : Algebra A (localizationAt A P) := (Subalgebra.inclusion (TrivialSeminorm.le_localizationAt A P)).toRingHom.toAlgebra
  have : IsScalarTower A (localizationAt A P) L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsLocalization P.primeCompl (localizationAt A P) :=
    { map_units := by
        rintro ⟨y, hy⟩
        have hy' : y ∉ P := hy
        refine isUnit_iff_exists_inv.2 ⟨⟨(y : L)⁻¹, TrivialSeminorm.inv_mem_localizationAt hy'⟩, Subtype.ext ?_⟩
        change (y : L) * (y : L)⁻¹ = 1
        exact mul_inv_cancel₀ (TrivialSeminorm.coe_ne_zero_of_not_mem hy')
      surj := by
        rintro ⟨z, hz⟩
        obtain ⟨a, b, hb, rfl⟩ := (TrivialSeminorm.mem_localizationAt_iff hP).1 hz
        refine ⟨(a, ⟨b, hb⟩), Subtype.ext ?_⟩
        change (a : L) / b * b = a
        exact div_mul_cancel₀ _ (TrivialSeminorm.coe_ne_zero_of_not_mem hb)
      exists_of_eq := by
        intro x y h
        refine ⟨1, ?_⟩
        have : (x : L) = y := congrArg (fun z : localizationAt A P => (z : L)) h
        rw [Subtype.ext this (a1 := x)] }
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (M := P.primeCompl)
    (Rₘ := localizationAt A P) x hx
  have hmx : m • x ∈ A := hA _ hm
  refine (TrivialSeminorm.mem_localizationAt_iff hP).2 ⟨⟨_, hmx⟩, (m : A), m.2, ?_⟩
  change x = (m • x) / ((m : A) : L)
  rw [Submonoid.smul_def, Algebra.smul_def]
  change x = ((m : A) : L) * x / ((m : A) : L)
  rw [mul_div_cancel_left₀ _ (TrivialSeminorm.coe_ne_zero_of_not_mem m.2)]

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

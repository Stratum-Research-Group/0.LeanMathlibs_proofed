import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.TubeLiftAlongResidueMap
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularityOfSncCharts
import Desingularization.LogResolution.FunctionFieldModels.RegularIsNormal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.AdmissibleIdealPullback

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnitIn_mul {O : Subalgebra k K} {a b : K} (ha : IsUnitIn O a) (hb : IsUnitIn O b) : IsUnitIn O (a * b) :=
  ⟨O.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact O.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_one (O : Subalgebra k K) : IsUnitIn O 1 := ⟨O.one_mem, one_ne_zero, by simpa using O.one_mem⟩

theorem isUnitIn_pow {O : Subalgebra k K} {a : K} (ha : IsUnitIn O a) (n : ℕ) : IsUnitIn O (a ^ n) := by
  induction n with
  | zero => simpa using isU_one' O
  | succ n ih => rw [pow_succ]; exact isUnitIn_mul ih ha

theorem isUnitIn_prod {O : Subalgebra k K} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, IsUnitIn O (f i)) :
    IsUnitIn O (∏ i ∈ s, f i) :=
  Finset.prod_induction f (IsUnitIn O) (fun _ _ => isUnitIn_mul) (isUnitIn_one O) h

theorem mul_mem_nonUnitsIn {O : Subalgebra k K} {z r : K} (hz : z ∈ nonUnitsIn O) (hr : r ∈ O) : z * r ∈ nonUnitsIn O := by
  refine ⟨O.mul_mem hz.1 hr, fun hU => hz.2 ⟨hz.1, fun h0 => hU.2.1 (by rw [h0, zero_mul]), ?_⟩⟩
  have hz0 : z ≠ 0 := fun h0 => hU.2.1 (by rw [h0, zero_mul])
  have e : z⁻¹ = r * (z * r)⁻¹ := by
    have hr0 : r ≠ 0 := fun h0 => hU.2.1 (by rw [h0, mul_zero])
    field_simp
  rw [e]; exact O.mul_mem hr hU.2.2

theorem add_mem_nonUnitsIn {O : Subalgebra k K} (hO : IsValuationSubalgebra O) {x y : K} (hx : x ∈ nonUnitsIn O) (hy : y ∈ nonUnitsIn O) :
    x + y ∈ nonUnitsIn O := by
  by_cases hy0 : y = 0
  · rw [hy0, add_zero]; exact hx
  by_cases hx0 : x = 0
  · rw [hx0, zero_add]; exact hy
  rcases hO (x / y) with h | h
  · have e : x + y = y * (x / y + 1) := by field_simp
    rw [e]; exact mul_mem_nonUnitsIn hy (O.add_mem h O.one_mem)
  · have e : x + y = x * (y / x + 1) := by field_simp; ring
    rw [e]; refine mul_mem_nonUnitsIn hx (O.add_mem ?_ O.one_mem)
    simpa using h

theorem spanIn_subset_nonUnitsIn {R O : Subalgebra k K} (hRO : R ≤ O) (hO : IsValuationSubalgebra O) {G : Set K} (hG : G ⊆ nonUnitsIn O) :
    spanIn R G ⊆ nonUnitsIn O := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hG hy
  | zero => exact ⟨O.zero_mem, fun h => h.2.1 rfl⟩
  | add y z _ _ hy hz => exact add_mem_nonUnitsIn hO hy hz
  | smul a y _ hy =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]; exact mul_mem_nonUnitsIn hy (hRO a.2)

theorem exists_boundaryEquation_mem_nonUnitsIn {R O : Subalgebra k K} (hRO : R ≤ O) {πR : Set K} (C : LogCoordinates R πR)
    (hS : IsPositiveOrthant C) (hπ : spanIn R πR ⊆ nonUnitsIn O) : ∃ i, C.boundaryEquation i ∈ nonUnitsIn O := by
  obtain ⟨a₀, ha₀, -, hrad⟩ := C.bdry
  set m0 : K := ((∏ i, C.e i ^ a₀ i : Kˣ) : K) with hm0
  have hm0R : m0 ∈ R := C.mem a₀ ha₀
  have h1 : m0 ∈ radicalIn R {m0} := ⟨hm0R, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
  rw [← hrad] at h1
  obtain ⟨-, n, hn⟩ := h1
  have hnU := hπ hn
  set b : Fin C.r → ℕ := fun j => (a₀ j).toNat with hb
  have hnn := (hS a₀).mp ha₀
  have hab : a₀ = fun j => ((b j : ℕ) : ℤ) := funext fun j => (Int.toNat_of_nonneg (hnn j)).symm
  have hmono : m0 = monomial C.boundaryEquation b := by rw [hm0, hab, MonomialDegreeIdeal.coe_prod_chartUnits_zpow]
  by_contra hall
  push Not at hall
  have hU : ∀ i, IsUnitIn O (C.boundaryEquation i) := fun i => by
    by_contra h; exact hall i ⟨hRO (MonomialDegreeIdeal.boundaryEquation_mem C hS i), h⟩
  have hUm : IsUnitIn O m0 := by
    rw [hmono]; exact isUnitIn_prod _ _ fun i _ => isUnitIn_pow (hU i) _
  exact hnU.2 (isUnitIn_pow hUm n)

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.AdmissibleIdealPullback

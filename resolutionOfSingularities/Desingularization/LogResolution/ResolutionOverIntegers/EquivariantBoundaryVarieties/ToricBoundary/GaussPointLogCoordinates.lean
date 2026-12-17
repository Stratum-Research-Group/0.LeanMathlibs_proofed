import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ChartUnitsFactorization
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointCoaction
universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem spanIn_subset {O : Subalgebra k L} {X : Set L} (h : X ⊆ O) : spanIn O X ⊆ O := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact O.zero_mem
  | add a b _ _ ha hb => exact O.add_mem ha hb
  | smul r a _ ha => exact O.mul_mem r.2 ha

theorem isUnitIn_mul {O : Subalgebra k L} {x y : L} (hx : IsUnitIn O x) (hy : IsUnitIn O y) : IsUnitIn O (x * y) :=
  ⟨O.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact O.mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_inv {O : Subalgebra k L} {x : L} (hx : IsUnitIn O x) : IsUnitIn O x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

end

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ}

theorem isUnitIn_gaussPoint_algebraMap (R : Subalgebra k K) [IsLocalRing R] {u : K} (hu : IsUnitIn R u) :
    IsUnitIn (gaussPoint (j := j) R) (algebraMap K (RationalFunctionField K j) u) :=
  ⟨algebraMap_mem_gaussPoint R hu.1, (map_ne_zero _).2 hu.2.1, by rw [← map_inv₀]; exact algebraMap_mem_gaussPoint R hu.2.2⟩

theorem nonempty_logCoordinates_of_gaussPoint (hP1 : GaussExtensionPrincipalDescent k) (hP2 : GaussExtensionKrullDimEq k) (hP3 : GaussExtensionRegularityDescent k) (R : Subalgebra k K)
    [IsLocalRing R] (hN : IsNoetherianRing R) (hI : IsIntegrallyClosed R) (hF : IsFractionRing R K)
    {S : Set K} (hS : S ⊆ R) {f₀ : K} (hf₀ : f₀ ∈ spanIn R S) (hf0 : f₀ ≠ 0)
    (C : LogCoordinates (gaussPoint (j := j) R) (spanIn (gaussPoint (j := j) R) (algebraMap K (RationalFunctionField K j) '' S))) :
    Nonempty (LogCoordinates R (spanIn R S)) := by
  have hf₀R : f₀ ∈ R := spanIn_subset hS hf₀
  have hrad : algebraMap K (RationalFunctionField K j) f₀ ∈
      radicalIn (gaussPoint (j := j) R) (spanIn (gaussPoint (j := j) R) (algebraMap K (RationalFunctionField K j) '' S)) :=
    ⟨algebraMap_mem_gaussPoint R hf₀R, 1, by rw [pow_one, spanIn_spanIn]; exact algebraMap_mem_spanIn_gaussPoint R hf₀⟩
  obtain ⟨e', v, hv, hev⟩ := exists_units_map_eq_chartUnits_mul hP1 R hN hI hF C hf₀R hf0 hrad
  have hchi : ∀ a, algebraMap K (RationalFunctionField K j) ((unitMonomial e' a : Kˣ) : K) =
      ((unitMonomial C.e a : (RationalFunctionField K j)ˣ) : RationalFunctionField K j) * ((unitMonomial v a : (RationalFunctionField K j)ˣ) : RationalFunctionField K j) := by
    intro a
    have h := map_unitMonomial (algebraMap K (RationalFunctionField K j)) e' a
    have hf : (fun i => Units.map ((algebraMap K (RationalFunctionField K j) : K →+* RationalFunctionField K j) : K →* RationalFunctionField K j) (e' i)) =
        fun i => C.e i * v i := funext hev
    rw [hf, unitMonomial_mul] at h
    rw [← Units.val_mul, ← h, Units.coe_map]; rfl
  have hU : ∀ a, IsUnitIn (gaussPoint (j := j) R) ((unitMonomial v a : (RationalFunctionField K j)ˣ) : RationalFunctionField K j) :=
    fun a => isUnitIn_of_mem_unitsSubgroup (unitMonomial_mem_unitsSubgroup v hv a)
  have mem' : ∀ a ∈ C.Q, ((unitMonomial e' a : Kˣ) : K) ∈ R := fun a ha =>
    mem_of_algebraMap_mem_gaussPoint R (by rw [hchi]; exact (gaussPoint (j := j) R).mul_mem (C.mem a ha) (hU a).1)
  let T : Set K := {f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((unitMonomial e' a : Kˣ) : K)}
  let T' : Set (RationalFunctionField K j) := {f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((unitMonomial C.e a : (RationalFunctionField K j)ˣ) : RationalFunctionField K j)}
  have hTR : T ⊆ R := by rintro _ ⟨a, ha, -, rfl⟩; exact mem' a ha
  have hT'O : T' ⊆ gaussPoint (j := j) R := by rintro _ ⟨a, ha, -, rfl⟩; exact C.mem a ha
  have hspan : spanIn (gaussPoint (j := j) R) T' = spanIn (gaussPoint (j := j) R) (algebraMap K (RationalFunctionField K j) '' T) := by
    refine spanIn_eq_of_unit_multiples ?_ ?_
    · rintro _ ⟨a, ha, ha0, rfl⟩
      refine ⟨((unitMonomial v a : (RationalFunctionField K j)ˣ) : RationalFunctionField K j)⁻¹, _, isUnitIn_inv (hU a), ⟨_, ⟨a, ha, ha0, rfl⟩, rfl⟩, ?_⟩
      rw [hchi, mul_left_comm, inv_mul_cancel₀ (hU a).2.1, mul_one]
    · rintro _ ⟨_, ⟨a, ha, ha0, rfl⟩, rfl⟩
      exact ⟨_, _, hU a, ⟨a, ha, ha0, rfl⟩, by rw [hchi, mul_comm]⟩
  obtain ⟨y', hy'R, hmaxl, hdimq⟩ :=
    hP3 K j R inferInstance hN T T' C.c C.y hTR hT'O hspan C.yR C.maxl C.dimq
  have hdim : ringKrullDim R = ((C.r + C.c : ℕ) : WithBot ℕ∞) := by
    rw [← hP2 K j R inferInstance hN]; exact C.dim
  obtain ⟨a₀, ha₀, hsat, hrad'⟩ := C.bdry
  have hchi0 : ((unitMonomial C.e a₀ : (RationalFunctionField K j)ˣ) : RationalFunctionField K j) =
      ((unitMonomial v a₀ : (RationalFunctionField K j)ˣ) : RationalFunctionField K j)⁻¹ * algebraMap K (RationalFunctionField K j) ((unitMonomial e' a₀ : Kˣ) : K) := by
    rw [hchi, mul_left_comm, inv_mul_cancel₀ (hU a₀).2.1, mul_one]
  have h1 : radicalIn (gaussPoint (j := j) R) (algebraMap K (RationalFunctionField K j) '' S) =
      radicalIn (gaussPoint (j := j) R) {algebraMap K (RationalFunctionField K j) ((unitMonomial e' a₀ : Kˣ) : K)} := by
    rw [← radicalIn_spanIn, hrad']
    show radicalIn (gaussPoint (j := j) R) {((unitMonomial C.e a₀ : (RationalFunctionField K j)ˣ) : RationalFunctionField K j)} = _
    rw [hchi0, radicalIn_singleton_mul_of_isUnitIn (isUnitIn_inv (hU a₀))]
  refine ⟨⟨C.r, C.c, e', C.Q, y', C.fg, C.sat, C.gen, mem', hy'R, hmaxl, hdimq, hdim, ?_, ?_,
    ⟨a₀, ha₀, hsat, ?_⟩⟩⟩
  · intro m hm hm0 hsm
    have hsub : spanIn (gaussPoint (j := j) R) (algebraMap K (RationalFunctionField K j) '' S) ⊆
        radicalIn (gaussPoint (j := j) R) {algebraMap K (RationalFunctionField K j) m} := by
      refine spanIn_subset_radicalIn_singleton (algebraMap_mem_gaussPoint R hm) ?_
      rintro _ ⟨s, hs, rfl⟩
      have := algebraMap_mem_radicalIn_gaussPoint (j := j) R (hsm (Submodule.subset_span hs))
      rwa [Set.image_singleton] at this
    obtain ⟨a, ha, u, hu, hmu⟩ := C.mono _ (algebraMap_mem_gaussPoint R hm) ((map_ne_zero _).2 hm0) hsub
    have hc0 := (unitMonomial e' a).ne_zero
    refine ⟨a, ha, m / ((unitMonomial e' a : Kˣ) : K), isUnitIn_of_isUnitIn_gaussPoint (j := j) R ?_, (div_mul_cancel₀ m hc0).symm⟩
    have e : algebraMap K (RationalFunctionField K j) (m / ((unitMonomial e' a : Kˣ) : K)) =
        u * ((unitMonomial v a : (RationalFunctionField K j)ˣ) : RationalFunctionField K j)⁻¹ := by
      rw [map_div₀, hchi, hmu]
      have := (unitMonomial C.e a).ne_zero
      have := (unitMonomial v a).ne_zero
      field_simp
      rfl
    rw [e]; exact isUnitIn_mul hu (isUnitIn_inv (hU a))
  · intro a ha b hb u hu he
    refine C.inj a ha b hb (algebraMap K (RationalFunctionField K j) u * ((unitMonomial v b : (RationalFunctionField K j)ˣ) : RationalFunctionField K j) *
      ((unitMonomial v a : (RationalFunctionField K j)ˣ) : RationalFunctionField K j)⁻¹) (isUnitIn_mul (isUnitIn_mul (isUnitIn_gaussPoint_algebraMap R hu) (hU b)) (isUnitIn_inv (hU a))) ?_
    have he' := congrArg (algebraMap K (RationalFunctionField K j))
      (show ((unitMonomial e' a : Kˣ) : K) = u * ((unitMonomial e' b : Kˣ) : K) from he)
    rw [map_mul, hchi, hchi] at he'
    have := (unitMonomial v a).ne_zero
    show ((unitMonomial C.e a : (RationalFunctionField K j)ˣ) : RationalFunctionField K j) = _ * ((unitMonomial C.e b : (RationalFunctionField K j)ˣ) : RationalFunctionField K j)
    field_simp
    linear_combination he'
  · rw [radicalIn_spanIn]
    ext x
    constructor
    · intro hx
      have := algebraMap_mem_radicalIn_gaussPoint (j := j) R hx
      rw [h1, ← Set.image_singleton] at this
      exact mem_radicalIn_of_algebraMap_mem_radicalIn_gaussPoint R (Set.singleton_subset_iff.2 (mem' a₀ ha₀)) hx.1 this
    · intro hx
      have := algebraMap_mem_radicalIn_gaussPoint (j := j) R (X := {((unitMonomial e' a₀ : Kˣ) : K)}) hx
      rw [Set.image_singleton, ← h1] at this
      exact mem_radicalIn_of_algebraMap_mem_radicalIn_gaussPoint R hS hx.1 this
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussDescent

import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GoodDescentFromGaussExtension
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.SncExtendBoundary
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusInvariantNormalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussPointCoaction Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussDescent
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ}

theorem exists_logCoordinates_of_gaussPoint (hP1 : GaussExtensionPrincipalDescent k) (hP2 : GaussExtensionKrullDimEq k) (hP3 : GaussExtensionRegularityDescent k) (R : Subalgebra k K)
    [IsLocalRing R] (hN : IsNoetherianRing R) (hI : IsIntegrallyClosed R) (hF : IsFractionRing R K)
    {S : Set K} (hS : S ⊆ R) {f₀ : K} (hf₀ : f₀ ∈ spanIn R S) (hf0 : f₀ ≠ 0)
    {T : Set (RationalFunctionField K j)} (hT : T = spanIn (gaussPoint (j := j) R) (algebraMap K (RationalFunctionField K j) '' S)) (C : LogCoordinates (gaussPoint (j := j) R) T)
    (hC : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) :
    ∃ C' : LogCoordinates R (spanIn R S), ∀ a, a ∈ C'.Q ↔ ∀ i, 0 ≤ a i := by
  subst hT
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
  have hU : ∀ a, IsUnitIn (gaussPoint (j := j) R) ((unitMonomial v a : (RationalFunctionField K j)ˣ) : RationalFunctionField K j) := fun a => isUnitIn_of_mem_unitsSubgroup (unitMonomial_mem_unitsSubgroup v hv a)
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
  obtain ⟨y', hy'R, hmaxl, hdimq⟩ := hP3 K j R inferInstance hN T T' C.c C.y hTR hT'O hspan C.yR C.maxl C.dimq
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
    ⟨a₀, ha₀, hsat, ?_⟩⟩, hC⟩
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
    have e : algebraMap K (RationalFunctionField K j) (m / ((unitMonomial e' a : Kˣ) : K)) = u * ((unitMonomial v a : (RationalFunctionField K j)ˣ) : RationalFunctionField K j)⁻¹ := by
      rw [map_div₀, hchi, hmu]
      have := (unitMonomial C.e a).ne_zero
      have := (unitMonomial v a).ne_zero
      field_simp
      rfl
    rw [e]; exact isUnitIn_mul hu (isUnitIn_inv (hU a))
  · intro a ha b hb u hu he
    refine C.inj a ha b hb (algebraMap K (RationalFunctionField K j) u * ((unitMonomial v b : (RationalFunctionField K j)ˣ) : RationalFunctionField K j) *
      ((unitMonomial v a : (RationalFunctionField K j)ˣ) : RationalFunctionField K j)⁻¹) (isUnitIn_mul (isUnitIn_mul (isUnitIn_gaussPoint_algebraMap R hu) (hU b)) (isUnitIn_inv (hU a))) ?_
    have he' := congrArg (algebraMap K (RationalFunctionField K j)) (show ((unitMonomial e' a : Kˣ) : K) = u * ((unitMonomial e' b : Kˣ) : K) from he)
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

end

theorem isSncAt_of_gaussPoint (k : Type u) [CommRing k] [IsDomain k] [IsNoetherianRing k] [CharZero k]
    (hP1 : GaussExtensionPrincipalDescent k) (hP2 : GaussExtensionKrullDimEq k) (hP3 : GaussExtensionRegularityDescent k) {K : Type u} [Field K] [Algebra k K]
    [FaithfulSMul k K] {j : ℕ} {π : IdealSheaf k K} {A : Subalgebra k K} {S : Set K} {p : ℕ} (hp : p.Prime)
    (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hg : IsGeneratedOn A π S) (hpπ : ∀ R ∈ spec A, (p : K) ∈ π R) (R : Subalgebra k K)
    [IsLocalRing R] (hRA : R ∈ spec A) (hs : IsSncAt (extendBoundary (inclusionAlgHom (k := k) (K := K) (j := j)) S) (gaussPoint (j := j) R)) :
    IsSncAt π R := by
  have hB := chartAxioms_of_isNoetherianRing k
  obtain ⟨-, -, -, hN, hF, hI, -⟩ := hB.pt ⟨A, hA, hRA⟩
  have hAR : A ≤ R := (hB.spec_iff.1 hRA).2.1
  have hSR : S ⊆ R := fun s hs => hAR (hg.1 hs)
  have hio : (inclusionAlgHom (k := k) (K := K) (j := j) : K → RationalFunctionField K j) = algebraMap K (RationalFunctionField K j) := funext inclusionAlgHom_apply
  obtain ⟨C, hC⟩ := hs
  have hT : extendBoundary (inclusionAlgHom (k := k) (K := K) (j := j)) S (gaussPoint (j := j) R) =
      spanIn (gaussPoint (j := j) R) (algebraMap K (RationalFunctionField K j) '' S) := by
    unfold extendBoundary; rw [hio]
  have hπ := hg.2 R hRA
  have hpS : (p : K) ∈ spanIn R S := hπ ▸ hpπ R hRA
  have hp0 : (p : K) ≠ 0 := by
    rw [← map_natCast (algebraMap k K)]
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective k K)).2 (Nat.cast_ne_zero.2 hp.ne_zero)
  obtain ⟨C', hC'⟩ := exists_logCoordinates_of_gaussPoint hP1 hP2 hP3 R hN hI hF hSR hpS hp0 hT C hC
  unfold IsSncAt
  rw [hπ]
  exact ⟨C', hC'⟩

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.SncExtendBoundary

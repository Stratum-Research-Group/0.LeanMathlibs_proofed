import Desingularization.SemistableReduction.LogChartAlgebra.LogChartMonomials
import Desingularization.SemistableReduction.SncBlowups.JacobianCriterionDefs
open Polynomial
namespace Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordIsNormal
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts
universe u

section
variable {k F : Type*} [CommRing k] [CommRing F] {σ : Type*}

noncomputable def evalOneVariable (κ : k →+* F) (w : σ → F) (q : MvPolynomial (Option σ) k) : F[X] :=
  MvPolynomial.eval₂ (Polynomial.C.comp κ) (fun o => Option.elim o Polynomial.X (fun l => Polynomial.C (w l))) q

theorem derivative_evalOneVariable (κ : k →+* F) (w : σ → F) (q : MvPolynomial (Option σ) k) :
    Polynomial.derivative (evalOneVariable κ w q) = evalOneVariable κ w (MvPolynomial.pderiv none q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [evalOneVariable]
  | add p q hp hq => simp only [evalOneVariable] at *; simp [hp, hq]
  | mul_X p n ih =>
    simp only [evalOneVariable] at *
    rw [MvPolynomial.eval₂_mul, Polynomial.derivative_mul, ih, Derivation.leibniz, MvPolynomial.eval₂_add,
      smul_eq_mul, smul_eq_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.pderiv_X]
    cases n with
    | none => simp [add_comm, mul_comm]
    | some l => simp [mul_comm]

theorem isSeparable_of_aeval_derivative_ne_zero {F E : Type*} [Field F] [Field E] [Algebra F E] (x : E) (Q : F[X])
    (h0 : Polynomial.aeval x Q = 0) (h1 : Polynomial.aeval x (Polynomial.derivative Q) ≠ 0) :
    IsSeparable F x := by
  have hQ : Q ≠ 0 := by rintro rfl; simp at h1
  have hint : IsIntegral F x := (IsAlgebraic.isIntegral ⟨Q, hQ, h0⟩)
  obtain ⟨h, hh⟩ := minpoly.dvd F x h0
  have hd : Polynomial.aeval x (Polynomial.derivative (minpoly F x)) ≠ 0 := by
    intro hz
    apply h1
    rw [hh, Polynomial.derivative_mul, map_add, map_mul, map_mul, hz, minpoly.aeval, zero_mul, zero_mul, add_zero]
  have hd' : Polynomial.derivative (minpoly F x) ≠ 0 := by rintro hz; rw [hz, map_zero] at hd; exact hd rfl
  exact (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)).mpr hd'
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {πR : Set K}

abbrev CoordIndex (C : Desingularization.LogRegularModels.LogCoordinates R πR) := Fin C.r ⊕ Fin C.c ⊕ Fin C.d

noncomputable def coordsInField (C : Desingularization.LogRegularModels.LogCoordinates R πR) : CoordIndex C → K := Sum.elim (fun i => (C.e i : K)) (Sum.elim C.y C.W)

theorem single_mem_monoid (C : Desingularization.LogRegularModels.LogCoordinates R πR) (hC : IsSncLogCoord C) (i : Fin C.r) : (Pi.single i 1 : Fin C.r → ℤ) ∈ C.Q :=
  (hC _).mpr (fun j => by by_cases h : j = i <;> simp [h])

theorem laurentMonomial_single (C : Desingularization.LogRegularModels.LogCoordinates R πR) (i : Fin C.r) : laurentMonomial C.e (Pi.single i 1) = (C.e i : K) := by
  classical
  simp [laurentMonomial, Pi.single_apply]

theorem monomialBase_mem_nonUnits (C : Desingularization.LogRegularModels.LogCoordinates R πR) (hC : IsSncLogCoord C) (i : Fin C.r) : (C.e i : K) ∈ Desingularization.LogRegularModels.nonUnits R := by
  rw [← laurentMonomial_single C i]
  exact laurentMonomial_mem_nonunits C (single_mem_monoid C hC i) (by simp)

theorem coordsInField_mem (C : Desingularization.LogRegularModels.LogCoordinates R πR) (hC : IsSncLogCoord C) (i : CoordIndex C) : coordsInField C i ∈ R := by
  rcases i with i | i | i
  · exact (monomialBase_mem_nonUnits C hC i).1
  · exact y_mem C i
  · exact W_mem C i
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {πR : Set K}

theorem formallyUnramified_of_isSncLogCoord (hB : SubalgebraSpectrumProperties k) (C : Desingularization.LogRegularModels.LogCoordinates R πR) (hC : IsSncLogCoord C) [IsLocalRing R] [Algebra.EssFiniteType k R]
    [Algebra (MvPolynomial (CoordIndex C) k) R] [IsScalarTower k (MvPolynomial (CoordIndex C) k) R]
    (hX : ∀ i, ((algebraMap (MvPolynomial (CoordIndex C) k) R (MvPolynomial.X i) : R) : K) = coordsInField C i) :
    Algebra.FormallyUnramified (MvPolynomial (CoordIndex C) k) R := by
  classical
  set P := MvPolynomial (CoordIndex C) k
  set p₀ := (IsLocalRing.maximalIdeal R).comap (algebraMap P R) with hp₀
  have hu : ∀ s : p₀.primeCompl, IsUnit (algebraMap P R s) := by
    intro s
    by_contra h
    exact s.2 ((IsLocalRing.mem_maximalIdeal _).mpr h)
  let φ : Localization.AtPrime p₀ →+* R := IsLocalization.lift hu
  let _ : Algebra (Localization.AtPrime p₀) R := φ.toAlgebra
  have : IsScalarTower P (Localization.AtPrime p₀) R :=
    IsScalarTower.of_algebraMap_eq (fun x => (IsLocalization.lift_eq hu x).symm)
  have : IsLocalHom (algebraMap (Localization.AtPrime p₀) R) := by
    constructor
    intro z hz
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p₀.primeCompl z
    rw [IsLocalization.AtPrime.isUnit_mk'_iff]
    intro ha
    have h1 : algebraMap P R a = algebraMap (Localization.AtPrime p₀) R
        (IsLocalization.mk' (Localization.AtPrime p₀) a s) * algebraMap P R s := by
      rw [IsScalarTower.algebraMap_apply P (Localization.AtPrime p₀) R s, ← map_mul,
        IsLocalization.mk'_spec, ← IsScalarTower.algebraMap_apply]
    have h2 : IsUnit (algebraMap P R a) := h1 ▸ hz.mul (hu s)
    exact (IsLocalRing.mem_maximalIdeal _).mp ha h2
  have hJ : ∀ i, coordsInField C i ∈ Desingularization.LogRegularModels.nonUnits R → ∀ z : R,
      (z : K) * coordsInField C i ∈ (Submodule.map (Algebra.linearMap R K) (p₀.map (algebraMap P R)) : Set K) := by
    intro i hi z
    have hmem : MvPolynomial.X i ∈ p₀ := by
      rw [hp₀, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hU
      apply hi.2
      rw [← hX i]
      exact (hB.isU_iff _).mpr hU
    refine ⟨z * algebraMap P R (MvPolynomial.X i), Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hmem), ?_⟩
    change ((z * algebraMap P R (MvPolynomial.X i) : R) : K) = _
    rw [Subalgebra.coe_mul, hX]
  have H : (IsLocalRing.maximalIdeal (Localization.AtPrime p₀)).map
      (algebraMap (Localization.AtPrime p₀) R) = IsLocalRing.maximalIdeal R := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
    apply le_antisymm Ideal.map_comap_le
    intro x hx
    have hxK : (x : K) ∈ Desingularization.LogRegularModels.nonUnits R := ⟨x.2, fun hU => (IsLocalRing.mem_maximalIdeal x).mp hx ((hB.isU_iff x).mp hU)⟩
    rw [C.maxl] at hxK
    have hsub : ({f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((∏ i, C.e i ^ a i : Kˣ) : K)} ∪ Set.range C.y) ⊆
        (Submodule.map (Algebra.linearMap R K) (p₀.map (algebraMap P R)) : Set K) := by
      rintro f (⟨a, ha, ha0, rfl⟩ | ⟨j, rfl⟩)
      · have hpos : ∀ j, 0 ≤ a j := (hC a).mp ha
        obtain ⟨i, hi⟩ := Function.ne_iff.mp ha0
        have ha' : a - Pi.single i 1 ∈ C.Q := by
          refine (hC _).mpr (fun j => ?_)
          by_cases h : j = i
          · subst h; have := hpos j; simp only [Pi.sub_apply, Pi.single_eq_same]; simp at hi; omega
          · simp [h, hpos j]
        have hsplit : ((∏ i, C.e i ^ a i : Kˣ) : K) = laurentMonomial C.e (a - Pi.single i 1) * coordsInField C (Sum.inl i) := by
          rw [coordsInField, Sum.elim_inl, ← laurentMonomial_single C i, ← laurentMonomial_add, sub_add_cancel]; rfl
        rw [hsplit]
        exact hJ (Sum.inl i) (monomialBase_mem_nonUnits C hC i) ⟨_, laurentMonomial_mem C ha'⟩
      · have := hJ (Sum.inr (Sum.inl j)) (y_mem_nonunits C j) 1
        simpa [coordsInField] using this
    obtain ⟨y, hy, hyx⟩ := (Submodule.span_le.mpr hsub) hxK
    have : y = x := Subtype.ext (by simpa using hyx)
    exact this ▸ hy
  have : IsScalarTower k (Localization.AtPrime p₀) R := IsScalarTower.of_algebraMap_eq (fun c => by
    rw [IsScalarTower.algebraMap_apply k P (Localization.AtPrime p₀), ← IsScalarTower.algebraMap_apply P (Localization.AtPrime p₀) R,
      ← IsScalarTower.algebraMap_apply k P R])
  have hsep : Algebra.IsSeparable (IsLocalRing.ResidueField (Localization.AtPrime p₀))
      (IsLocalRing.ResidueField R) := by
    constructor
    intro e
    obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective e
    obtain ⟨q, hq0, hq1⟩ := C.sep f f.2
    let κ : k →+* IsLocalRing.ResidueField (Localization.AtPrime p₀) :=
      (algebraMap (Localization.AtPrime p₀) _).comp ((algebraMap P (Localization.AtPrime p₀)).comp (algebraMap k P))
    let w : Fin C.d → IsLocalRing.ResidueField (Localization.AtPrime p₀) :=
      fun l => algebraMap (Localization.AtPrime p₀) _ (algebraMap P _ (MvPolynomial.X (Sum.inr (Sum.inr l))))
    let vR : Option (Fin C.d) → R := fun o => Option.elim o f (fun l => ⟨C.W l, W_mem C l⟩)
    have hvR : ∀ q' : MvPolynomial (Option (Fin C.d)) k,
        ((MvPolynomial.aeval vR q' : R) : K) = MvPolynomial.aeval (fun o => Option.elim o (f : K) C.W) q' := by
      intro q'
      rw [← Subalgebra.val_apply, MvPolynomial.comp_aeval_apply]
      congr 2; funext o; cases o <;> rfl
    have key : ∀ q' : MvPolynomial (Option (Fin C.d)) k,
        Polynomial.aeval (IsLocalRing.residue R f) (evalOneVariable κ w q') = IsLocalRing.residue R (MvPolynomial.aeval vR q') := by
      intro q'
      rw [evalOneVariable, Polynomial.aeval_def, ← Polynomial.coe_eval₂RingHom, MvPolynomial.eval₂_comp_left,
        MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
      congr 1
      · ext c
        simp only [κ, RingHom.coe_comp, Function.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        rw [IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.ResidueField.algebraMap_residue,
          ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      · funext o
        cases o with
        | none => simp [vR]
        | some l =>
          simp only [Function.comp_apply, Option.elim, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, w, vR]
          rw [IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.ResidueField.algebraMap_residue,
            ← IsScalarTower.algebraMap_apply]
          congr 1
          exact Subtype.ext (hX _)
    refine isSeparable_of_aeval_derivative_ne_zero _ (evalOneVariable κ w q) ?_ ?_
    · rw [key, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hU
      apply hq0.2
      rw [← hvR]
      exact (hB.isU_iff _).mpr hU
    · rw [derivative_evalOneVariable, key, Ne, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
        mem_nonunits_iff, not_not]
      apply (hB.isU_iff _).mp
      rw [hvR]
      exact hq1
  have : Algebra.EssFiniteType (Localization.AtPrime p₀) R := Algebra.EssFiniteType.of_comp k _ _
  have : Algebra.FormallyUnramified (Localization.AtPrime p₀) R :=
    Algebra.FormallyUnramified.of_map_maximalIdeal H
  have : Algebra.FormallyUnramified P (Localization.AtPrime p₀) :=
    Algebra.FormallyUnramified.of_isLocalization p₀.primeCompl
  exact Algebra.FormallyUnramified.comp P (Localization.AtPrime p₀) R
end

end Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordIsNormal

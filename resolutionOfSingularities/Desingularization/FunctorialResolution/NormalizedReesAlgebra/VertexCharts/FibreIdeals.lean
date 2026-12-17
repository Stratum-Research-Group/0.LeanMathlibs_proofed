import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.SquareRootCharts.Regularity.DimensionBounds
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.FibreIdeals
universe u

section

open MvPolynomial IsLocalRing

section

variable {C : Type u} [CommRing C] {r : ℕ} (l : Fin r → C) (Sset : Finset (Fin r))

noncomputable abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexMk : MvPolynomial (Fin r ⊕ Fin r) C →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l Sset := Ideal.Quotient.mk _

noncomputable abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexX (D : Fin r) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l Sset := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexMk l Sset (X (Sum.inl D))

noncomputable abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexY (D : Fin r) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l Sset := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexMk l Sset (X (Sum.inr D))

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.algebraMap_vertexRing_eq_vertexMk (c : C) :
    algebraMap C (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l Sset) c = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexMk l Sset (MvPolynomial.C c) := rfl

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.algebraMap_eq_vertexX_sq_mul_vertexY {D : Fin r} (h : D ∈ Sset) :
    algebraMap C (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l Sset) (l D) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexX l Sset D ^ 2 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexY l Sset D := by
  rw [← sub_eq_zero, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.algebraMap_vertexRing_eq_vertexMk, ← map_pow, ← map_mul, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  have : (MvPolynomial.C (l D) - X (Sum.inl D) ^ 2 * X (Sum.inr D) : MvPolynomial (Fin r ⊕ Fin r) C) =
      (if D ∈ Sset then MvPolynomial.C (l D) - MvPolynomial.X (Sum.inl D) ^ 2 * MvPolynomial.X (Sum.inr D)
        else MvPolynomial.X (Sum.inr D) : MvPolynomial (Fin r ⊕ Fin r) C) := by rw [if_pos h]
  rw [this]
  exact Ideal.subset_span ⟨D, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexY_eq_zero_of_not_mem {D : Fin r} (h : D ∉ Sset) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexY l Sset D = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  have : (X (Sum.inr D) : MvPolynomial (Fin r ⊕ Fin r) C) =
      (if D ∈ Sset then MvPolynomial.C (l D) - MvPolynomial.X (Sum.inl D) ^ 2 * MvPolynomial.X (Sum.inr D)
        else MvPolynomial.X (Sum.inr D) : MvPolynomial (Fin r ⊕ Fin r) C) := by rw [if_neg h]
  rw [this]
  exact Ideal.subset_span ⟨D, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.isUnit_vertexX {D : Fin r} (h : D ∈ Sset) (hu : IsUnit (l D)) : IsUnit (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexX l Sset D) := by
  have : IsUnit (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexX l Sset D ^ 2 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexY l Sset D) := by
    rw [← _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.algebraMap_eq_vertexX_sq_mul_vertexY l Sset h]; exact hu.map _
  exact isUnit_of_dvd_unit (Dvd.intro _ (by rw [pow_two, mul_assoc])) this

end

section

variable {C : Type u} [CommRing C] [IsLocalRing C] {r : ℕ} (l : Fin r → C) (Sset : Finset (Fin r))
  (N : Finset (Fin r))

open Classical in
noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexGenerator (D : Fin r) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l Sset := if D ∈ N then _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexX l Sset D else _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexY l Sset D

noncomputable abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.fiberIdeal : Ideal (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l Sset) :=
  (maximalIdeal C).map (algebraMap C (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l Sset)) ⊔
    Ideal.span (Set.range fun D : {D : Fin r // D ∈ Sset ∧ ¬ IsUnit (l D)} => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexGenerator l Sset N D)

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexGenerator_mem_fiberIdeal (D : Fin r) (h : D ∈ Sset ∧ ¬ IsUnit (l D)) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexGenerator l Sset N D ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.fiberIdeal l Sset N :=
  Ideal.mem_sup_right (Ideal.subset_span ⟨⟨D, h⟩, rfl⟩)

open Classical in
noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.unitVariablesProduct : MvPolynomial (Fin r) (ResidueField C) :=
  ∏ D : Fin r, if D ∈ Sset ∧ IsUnit (l D) then X D else 1

abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.ResidueFiberModel : Type u := Localization.Away (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.unitVariablesProduct l Sset)

noncomputable abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelVariable (D : Fin r) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.ResidueFiberModel l Sset :=
  algebraMap (MvPolynomial (Fin r) (ResidueField C)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.ResidueFiberModel l Sset) (X D)

open Classical in
theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.isUnit_modelVariable {D : Fin r} (h : D ∈ Sset ∧ IsUnit (l D)) : IsUnit (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelVariable l Sset D) := by
  refine isUnit_of_dvd_unit ?_ (IsLocalization.Away.algebraMap_isUnit (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.unitVariablesProduct l Sset))
  have e : algebraMap (MvPolynomial (Fin r) (ResidueField C)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.ResidueFiberModel l Sset) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.unitVariablesProduct l Sset) =
      ∏ D' : Fin r, algebraMap (MvPolynomial (Fin r) (ResidueField C)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.ResidueFiberModel l Sset)
        (if D' ∈ Sset ∧ IsUnit (l D') then X D' else 1) := by
    rw [← map_prod]; rfl
  rw [e]
  have := Finset.dvd_prod_of_mem (fun D' : Fin r => algebraMap (MvPolynomial (Fin r) (ResidueField C))
    (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.ResidueFiberModel l Sset) (if D' ∈ Sset ∧ IsUnit (l D') then X D' else 1)) (Finset.mem_univ D)
  simp only [if_pos h] at this
  exact this

noncomputable abbrev _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.residueToModel : C →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.ResidueFiberModel l Sset :=
  (algebraMap (ResidueField C) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.ResidueFiberModel l Sset)).comp (residue C)

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.residueToModel_of_not_isUnit {c : C} (h : ¬ IsUnit c) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.residueToModel l Sset c = 0 := by
  simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.residueToModel, RingHom.comp_apply, (residue_eq_zero_iff _).mpr ((mem_maximalIdeal _).mpr h), map_zero]

open Classical in
noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelValues : Fin r ⊕ Fin r → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.ResidueFiberModel l Sset :=
  Sum.elim (fun D => if D ∈ Sset ∧ ¬ IsUnit (l D) ∧ D ∈ N then 0 else _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelVariable l Sset D)
    (fun D => if D ∈ Sset ∧ IsUnit (l D) then _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.residueToModel l Sset (l D) * Ring.inverse (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelVariable l Sset D) ^ 2
      else if D ∈ Sset ∧ ¬ IsUnit (l D) ∧ D ∈ N then _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelVariable l Sset D else 0)

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexPolynomialToModel : MvPolynomial (Fin r ⊕ Fin r) C →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.ResidueFiberModel l Sset := eval₂Hom (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.residueToModel l Sset) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelValues l Sset N)

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexRingToModel : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l Sset →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.ResidueFiberModel l Sset :=
  Ideal.Quotient.lift _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexPolynomialToModel l Sset N) (fun a ha => by
    refine (Ideal.span_le (I := RingHom.ker (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexPolynomialToModel l Sset N))).mpr ?_ ha
    rintro _ ⟨D, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    by_cases hS : D ∈ Sset
    · simp only [if_pos hS, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexPolynomialToModel, coe_eval₂Hom, eval₂_sub, eval₂_pow, eval₂_mul, eval₂_X, eval₂_C, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelValues,
        Sum.elim_inl, Sum.elim_inr]
      by_cases hu : IsUnit (l D)
      · have hi := Ring.mul_inverse_cancel _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.isUnit_modelVariable l Sset ⟨hS, hu⟩)
        simp only [hS, hu, not_true_eq_false, false_and, and_false, if_false, and_self, if_true]
        linear_combination (-(_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.residueToModel l Sset (l D))) * (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelVariable l Sset D * Ring.inverse (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelVariable l Sset D) + 1) * hi
      · by_cases hN : D ∈ N
        · simp [hS, hu, hN, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.residueToModel_of_not_isUnit l Sset hu]
        · simp [hS, hu, hN, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.residueToModel_of_not_isUnit l Sset hu]
    · simp [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexPolynomialToModel, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelValues, hS])

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexRingToModel_vertexMk (p : MvPolynomial (Fin r ⊕ Fin r) C) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexRingToModel l Sset N (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexMk l Sset p) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexPolynomialToModel l Sset N p := rfl

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexFiberToModel : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l Sset ⧸ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.fiberIdeal l Sset N →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.ResidueFiberModel l Sset :=
  Ideal.Quotient.lift _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexRingToModel l Sset N) (fun a ha => by
    refine (sup_le ?_ ?_ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.fiberIdeal l Sset N ≤ RingHom.ker (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexRingToModel l Sset N)) ha
    · rw [Ideal.map_le_iff_le_comap]
      intro b hb
      rw [Ideal.mem_comap, RingHom.mem_ker, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.algebraMap_vertexRing_eq_vertexMk, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexRingToModel_vertexMk]
      simp [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexPolynomialToModel, (residue_eq_zero_iff _).mpr hb]
    · rw [Ideal.span_le]
      rintro _ ⟨⟨D, hS, hu⟩, rfl⟩
      show _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexRingToModel l Sset N (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexGenerator l Sset N D) = 0
      unfold _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexGenerator
      by_cases hN : D ∈ N
      · simp [hN, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexRingToModel_vertexMk, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexPolynomialToModel, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelValues, hS, hu]
      · simp [hN, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexRingToModel_vertexMk, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexPolynomialToModel, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelValues, hS, hu])

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexFiberToModel_mk_vertexMk (p : MvPolynomial (Fin r ⊕ Fin r) C) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexFiberToModel l Sset N (Ideal.Quotient.mk _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexMk l Sset p)) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexPolynomialToModel l Sset N p := rfl

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.residueFieldToVertexFiber : ResidueField C →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l Sset ⧸ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.fiberIdeal l Sset N :=
  Ideal.Quotient.lift (maximalIdeal C)
    ((Ideal.Quotient.mk (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.fiberIdeal l Sset N)).comp (algebraMap C (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l Sset)))
    (fun b hb => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hb))

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.residueFieldToVertexFiber_residue (b : C) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.residueFieldToVertexFiber l Sset N (residue C b) = Ideal.Quotient.mk _ (algebraMap C (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l Sset) b) := rfl

open Classical in
noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexFiberCoordinate (D : Fin r) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l Sset ⧸ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.fiberIdeal l Sset N :=
  Ideal.Quotient.mk _ (if D ∈ Sset ∧ ¬ IsUnit (l D) ∧ D ∈ N then _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexY l Sset D else _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexX l Sset D)

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.isUnit_vertexFiberCoordinate {D : Fin r} (h : D ∈ Sset ∧ IsUnit (l D)) : IsUnit (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexFiberCoordinate l Sset N D) := by
  have h' : ¬ (D ∈ Sset ∧ ¬ IsUnit (l D) ∧ D ∈ N) := fun h' => h'.2.1 h.2
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexFiberCoordinate, if_neg h']
  exact (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.isUnit_vertexX l Sset h.1 h.2).map _

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.residuePolynomialToVertexFiber : MvPolynomial (Fin r) (ResidueField C) →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l Sset ⧸ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.fiberIdeal l Sset N :=
  eval₂Hom (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.residueFieldToVertexFiber l Sset N) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexFiberCoordinate l Sset N)

noncomputable def _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelToVertexFiber : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.ResidueFiberModel l Sset →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l Sset ⧸ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.fiberIdeal l Sset N :=
  IsLocalization.Away.lift (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.unitVariablesProduct l Sset) (g := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.residuePolynomialToVertexFiber l Sset N) (by
    rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.unitVariablesProduct, map_prod]
    refine IsUnit.prod_univ_iff.mpr fun D => ?_
    split_ifs with h
    · simpa [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.residuePolynomialToVertexFiber] using _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.isUnit_vertexFiberCoordinate l Sset N h
    · simp)

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelToVertexFiber_algebraMap (p : MvPolynomial (Fin r) (ResidueField C)) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelToVertexFiber l Sset N (algebraMap _ _ p) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.residuePolynomialToVertexFiber l Sset N p := IsLocalization.Away.lift_eq _ _ _

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.residueToModel_eq_algebraMap (b : C) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.residueToModel l Sset b =
    algebraMap (MvPolynomial (Fin r) (ResidueField C)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.ResidueFiberModel l Sset) (MvPolynomial.C (residue C b)) := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.residueToModel, RingHom.comp_apply, IsScalarTower.algebraMap_apply (ResidueField C)
    (MvPolynomial (Fin r) (ResidueField C)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.ResidueFiberModel l Sset), MvPolynomial.algebraMap_eq]

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelToVertexFiber_residueToModel (b : C) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelToVertexFiber l Sset N (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.residueToModel l Sset b) = Ideal.Quotient.mk _ (algebraMap C (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l Sset) b) := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.residueToModel_eq_algebraMap, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelToVertexFiber_algebraMap, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.residuePolynomialToVertexFiber, coe_eval₂Hom, eval₂_C, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.residueFieldToVertexFiber_residue]

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelToVertexFiber_modelVariable (D : Fin r) : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelToVertexFiber l Sset N (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelVariable l Sset D) = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexFiberCoordinate l Sset N D := by
  rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelToVertexFiber_algebraMap, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.residuePolynomialToVertexFiber, coe_eval₂Hom, eval₂_X]

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexFiberToModel_comp_modelToVertexFiber : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexFiberToModel l Sset N).comp (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelToVertexFiber l Sset N) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.unitVariablesProduct l Sset))
  apply MvPolynomial.ringHom_ext
  · intro c
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective c
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [← _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.residueToModel_eq_algebraMap, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelToVertexFiber_residueToModel, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.algebraMap_vertexRing_eq_vertexMk, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexFiberToModel_mk_vertexMk]
    simp [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexPolynomialToModel]
  · intro D
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelToVertexFiber_modelVariable, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexFiberCoordinate]
    split_ifs with h
    · rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexFiberToModel_mk_vertexMk]
      have h2 : ¬ (D ∈ Sset ∧ IsUnit (l D)) := fun h2 => h.2.1 h2.2
      simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexPolynomialToModel, coe_eval₂Hom, eval₂_X, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelValues, Sum.elim_inr, if_neg h2, if_pos h]
    · rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexFiberToModel_mk_vertexMk]
      simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexPolynomialToModel, coe_eval₂Hom, eval₂_X, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelValues, Sum.elim_inl, if_neg h]

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelToVertexFiber_comp_vertexFiberToModel : (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelToVertexFiber l Sset N).comp (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexFiberToModel l Sset N) = RingHom.id _ := by
  apply Ideal.Quotient.ringHom_ext
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro b
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexFiberToModel_mk_vertexMk]
    simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexPolynomialToModel, coe_eval₂Hom, eval₂_C]
    rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelToVertexFiber_residueToModel, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.algebraMap_vertexRing_eq_vertexMk]
  · intro i
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexFiberToModel_mk_vertexMk]
    simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexPolynomialToModel, coe_eval₂Hom, eval₂_X]
    cases i with
    | inl D =>
      simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelValues, Sum.elim_inl]
      split_ifs with h
      · rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
        have := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexGenerator_mem_fiberIdeal l Sset N D ⟨h.1, h.2.1⟩
        rwa [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexGenerator, if_pos h.2.2] at this
      · rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelToVertexFiber_modelVariable, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexFiberCoordinate, if_neg h]
    | inr D =>
      simp only [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelValues, Sum.elim_inr]
      split_ifs with h h'
      · rw [map_mul, map_pow, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelToVertexFiber_residueToModel, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.algebraMap_eq_vertexX_sq_mul_vertexY l Sset h.1, map_mul, map_pow]
        have hi : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelToVertexFiber l Sset N (Ring.inverse (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelVariable l Sset D)) * Ideal.Quotient.mk _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexX l Sset D) = 1 := by
          have h2 : ¬ (D ∈ Sset ∧ ¬ IsUnit (l D) ∧ D ∈ N) := fun h2 => h2.2.1 h.2
          have := congrArg (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelToVertexFiber l Sset N) (Ring.inverse_mul_cancel _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.isUnit_modelVariable l Sset h))
          rwa [map_mul, map_one, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelToVertexFiber_modelVariable, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexFiberCoordinate, if_neg h2] at this
        linear_combination (Ideal.Quotient.mk (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.fiberIdeal l Sset N) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexY l Sset D)) *
          (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelToVertexFiber l Sset N (Ring.inverse (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelVariable l Sset D)) * Ideal.Quotient.mk _ (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexX l Sset D) + 1) * hi
      · rw [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelToVertexFiber_modelVariable, _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexFiberCoordinate, if_pos h']
      · rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
        by_cases hS : D ∈ Sset
        · have hu : ¬ IsUnit (l D) := fun hu => h ⟨hS, hu⟩
          have hN : D ∉ N := fun hN => h' ⟨hS, hu, hN⟩
          have := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexGenerator_mem_fiberIdeal l Sset N D ⟨hS, hu⟩
          rwa [_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexGenerator, if_neg hN] at this
        · convert Ideal.zero_mem (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.fiberIdeal l Sset N)
          exact _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexY_eq_zero_of_not_mem l Sset hS

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.isRegularRing_vertexFiber : IsRegularRing (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexRing l Sset ⧸ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.fiberIdeal l Sset N) := by
  haveI : IsRegularRing (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.ResidueFiberModel l Sset) := _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.isRegularRing_localization_submonoid _
  exact IsRegularRing.of_ringEquiv
    (RingEquiv.ofRingHom (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelToVertexFiber l Sset N) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexFiberToModel l Sset N) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.modelToVertexFiber_comp_vertexFiberToModel l Sset N) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.vertexFiberToModel_comp_modelToVertexFiber l Sset N))

end

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.VertexCharts.FibreIdeals

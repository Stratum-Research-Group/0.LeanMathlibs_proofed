import Desingularization.FunctorialResolution.SquareRootCharts.Definitions
import Desingularization.FunctorialResolution.SquareRootCharts.Regularity.DimensionBounds
namespace Desingularization.FunctorialResolution.SquareRootCharts.Regularity.ClosedFibre
universe u

section

open MvPolynomial IsLocalRing

section

variable {B : Type u} [CommRing B] {r : ℕ} (l : Fin r → B)

noncomputable abbrev _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.coverMk : _root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverLocalization B r →+* _root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l := Ideal.Quotient.mk _

noncomputable abbrev _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.rootVariable (D : Fin r) : _root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l :=
  _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.coverMk l (algebraMap (_root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverPolynomials B r) (_root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverLocalization B r) (X (Sum.inl D)))

noncomputable abbrev _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.unitVariable (D : Fin r) : _root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l :=
  _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.coverMk l (algebraMap (_root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverPolynomials B r) (_root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverLocalization B r) (X (Sum.inr D)))

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.algebraMap_squareRootCover_eq (b : B) :
    algebraMap B (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l) b = _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.coverMk l (algebraMap (_root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverPolynomials B r) (_root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverLocalization B r) (C b)) := rfl

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.rootVariable_sq_eq (D : Fin r) : _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.rootVariable l D ^ 2 = _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.unitVariable l D * algebraMap B (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l) (l D) := by
  rw [← sub_eq_zero, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.algebraMap_squareRootCover_eq, ← map_pow, ← map_mul, ← map_sub, ← map_pow, ← map_mul,
    ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨D, rfl⟩

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.isUnit_algebraMap_X_inr (D : Fin r) :
    IsUnit (algebraMap (_root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverPolynomials B r) (_root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverLocalization B r) (X (Sum.inr D))) := by
  refine isUnit_of_dvd_unit ?_ (IsLocalization.Away.algebraMap_isUnit
    (∏ D : Fin r, (X (Sum.inr D) : _root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverPolynomials B r)))
  rw [map_prod]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ D)

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.isUnit_unitVariable (D : Fin r) : IsUnit (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.unitVariable l D) := (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.isUnit_algebraMap_X_inr D).map _

end

section

variable {B : Type u} [CommRing B] [IsLocalRing B] {r : ℕ} (l : Fin r → B)

variable (B r) in
abbrev _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.ResidueLaurentRing : Type u :=
  Localization.Away (∏ D : Fin r, (X D : MvPolynomial (Fin r) (ResidueField B)))

noncomputable abbrev _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelVariable (D : Fin r) : _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.ResidueLaurentRing B r :=
  algebraMap (MvPolynomial (Fin r) (ResidueField B)) (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.ResidueLaurentRing B r) (X D)

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.isUnit_modelVariable (D : Fin r) : IsUnit (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelVariable (B := B) D) := by
  refine isUnit_of_dvd_unit ?_ (IsLocalization.Away.algebraMap_isUnit
    (∏ D : Fin r, (X D : MvPolynomial (Fin r) (ResidueField B))))
  rw [map_prod]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ D)

open Classical in
noncomputable def _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.inverseOrZero (D : Fin r) : B := if h : IsUnit (l D) then ↑h.unit⁻¹ else 0

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.mul_inverseOrZero {D : Fin r} (h : IsUnit (l D)) : l D * _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.inverseOrZero l D = 1 := by
  rw [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.inverseOrZero, dif_pos h]
  exact h.mul_val_inv

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.isUnit_inverseOrZero {D : Fin r} (h : IsUnit (l D)) : IsUnit (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.inverseOrZero l D) :=
  ⟨⟨_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.inverseOrZero l D, l D, by rw [mul_comm, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.mul_inverseOrZero l h], _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.mul_inverseOrZero l h⟩, rfl⟩

variable (B r) in
noncomputable abbrev _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.residueToModel : B →+* _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.ResidueLaurentRing B r := (algebraMap (ResidueField B) (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.ResidueLaurentRing B r)).comp (residue B)

open Classical in
noncomputable def _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelValues : Fin r ⊕ Fin r → _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.ResidueLaurentRing B r :=
  Sum.elim (fun D => if IsUnit (l D) then _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelVariable D else 0)
    (fun D => if IsUnit (l D) then _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelVariable D ^ 2 * _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.residueToModel B r (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.inverseOrZero l D) else _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelVariable D)

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.isUnit_modelValues_inr (D : Fin r) : IsUnit (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelValues l (Sum.inr D)) := by
  simp only [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelValues, Sum.elim_inr]
  split_ifs with h
  · exact ((_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.isUnit_modelVariable D).pow 2).mul ((_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.isUnit_inverseOrZero l h).map _)
  · exact _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.isUnit_modelVariable D

noncomputable def _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.polynomialToModel : _root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverPolynomials B r →+* _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.ResidueLaurentRing B r := eval₂Hom (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.residueToModel B r) (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelValues l)

noncomputable def _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.localizedPolynomialToModel : _root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverLocalization B r →+* _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.ResidueLaurentRing B r :=
  IsLocalization.Away.lift (∏ D : Fin r, (X (Sum.inr D) : _root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverPolynomials B r)) (g := _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.polynomialToModel l) (by
    rw [map_prod]
    exact IsUnit.prod_univ_iff.mpr fun D => by simpa [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.polynomialToModel] using _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.isUnit_modelValues_inr l D)

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.localizedPolynomialToModel_algebraMap (p : _root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverPolynomials B r) : _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.localizedPolynomialToModel l (algebraMap _ _ p) = _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.polynomialToModel l p :=
  IsLocalization.Away.lift_eq _ _ _

noncomputable def _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.coverToModel : _root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l →+* _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.ResidueLaurentRing B r :=
  Ideal.Quotient.lift _ (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.localizedPolynomialToModel l) (fun a ha => by
    refine (Ideal.span_le (I := RingHom.ker (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.localizedPolynomialToModel l))).mpr ?_ ha
    rintro _ ⟨D, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.localizedPolynomialToModel_algebraMap]
    simp only [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.polynomialToModel, coe_eval₂Hom, eval₂_sub, eval₂_pow, eval₂_mul, eval₂_X, eval₂_C, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelValues,
      Sum.elim_inl, Sum.elim_inr]
    split_ifs with h
    · rw [mul_assoc, ← map_mul, mul_comm (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.inverseOrZero l D), _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.mul_inverseOrZero l h, map_one, mul_one, sub_self]
    · have : _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.residueToModel B r (l D) = 0 := by
        simp only [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.residueToModel, RingHom.comp_apply,
          (residue_eq_zero_iff _).mpr ((mem_maximalIdeal _).mpr h), map_zero]
      rw [this]
      ring)

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.coverToModel_coverMk (x : _root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverLocalization B r) : _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.coverToModel l (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.coverMk l x) = _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.localizedPolynomialToModel l x := rfl

noncomputable abbrev _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberIdeal : Ideal (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l) :=
  (maximalIdeal B).map (algebraMap B (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l)) ⊔
    Ideal.span (Set.range fun D : {D : Fin r // ¬ IsUnit (l D)} => _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.rootVariable l D)

noncomputable def _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberToModel : _root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l ⧸ _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberIdeal l →+* _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.ResidueLaurentRing B r :=
  Ideal.Quotient.lift _ (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.coverToModel l) (fun a ha => by
    refine (sup_le ?_ ?_ : _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberIdeal l ≤ RingHom.ker (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.coverToModel l)) ha
    · rw [Ideal.map_le_iff_le_comap]
      intro b hb
      rw [Ideal.mem_comap, RingHom.mem_ker, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.algebraMap_squareRootCover_eq, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.coverToModel_coverMk, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.localizedPolynomialToModel_algebraMap]
      simp [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.polynomialToModel, (residue_eq_zero_iff _).mpr hb]
    · rw [Ideal.span_le]
      rintro _ ⟨⟨D, hD⟩, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.coverToModel_coverMk, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.localizedPolynomialToModel_algebraMap]
      simp [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.polynomialToModel, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelValues, hD])

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberToModel_mk (x : _root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l) : _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberToModel l (Ideal.Quotient.mk _ x) = _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.coverToModel l x := rfl

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberToModel_mk_polynomial (p : _root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverPolynomials B r) :
    _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberToModel l (Ideal.Quotient.mk _ (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.coverMk l (algebraMap _ _ p))) = _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.polynomialToModel l p := by
  rw [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberToModel_mk, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.coverToModel_coverMk, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.localizedPolynomialToModel_algebraMap]

noncomputable def _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.residueFieldToClosedFiber : ResidueField B →+* _root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l ⧸ _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberIdeal l :=
  Ideal.Quotient.lift (maximalIdeal B) ((Ideal.Quotient.mk (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberIdeal l)).comp (algebraMap B (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l)))
    (fun b hb => by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hb))

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.residueFieldToClosedFiber_residue (b : B) :
    _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.residueFieldToClosedFiber l (residue B b) = Ideal.Quotient.mk _ (algebraMap B (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l) b) := rfl

open Classical in
noncomputable def _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberCoordinate (D : Fin r) : _root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l ⧸ _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberIdeal l :=
  Ideal.Quotient.mk _ (if IsUnit (l D) then _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.rootVariable l D else _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.unitVariable l D)

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.isUnit_rootVariable {D : Fin r} (h : IsUnit (l D)) : IsUnit (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.rootVariable l D) := by
  have : IsUnit (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.rootVariable l D ^ 2) := by
    rw [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.rootVariable_sq_eq]
    exact (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.isUnit_unitVariable l D).mul (h.map _)
  exact isUnit_of_dvd_unit (dvd_pow_self _ two_ne_zero) this

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.isUnit_closedFiberCoordinate (D : Fin r) : IsUnit (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberCoordinate l D) := by
  unfold _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberCoordinate
  split_ifs with h
  · exact (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.isUnit_rootVariable l h).map _
  · exact (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.isUnit_unitVariable l D).map _

noncomputable def _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.residuePolynomialToClosedFiber : MvPolynomial (Fin r) (ResidueField B) →+* _root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l ⧸ _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberIdeal l :=
  eval₂Hom (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.residueFieldToClosedFiber l) (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberCoordinate l)

noncomputable def _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelToClosedFiber : _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.ResidueLaurentRing B r →+* _root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l ⧸ _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberIdeal l :=
  IsLocalization.Away.lift (∏ D : Fin r, (X D : MvPolynomial (Fin r) (ResidueField B)))
    (g := _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.residuePolynomialToClosedFiber l) (by
      rw [map_prod]
      exact IsUnit.prod_univ_iff.mpr fun D => by simpa [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.residuePolynomialToClosedFiber] using _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.isUnit_closedFiberCoordinate l D)

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelToClosedFiber_algebraMap (p : MvPolynomial (Fin r) (ResidueField B)) :
    _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelToClosedFiber l (algebraMap _ _ p) = _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.residuePolynomialToClosedFiber l p := IsLocalization.Away.lift_eq _ _ _

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.residueToModel_eq_algebraMap (b : B) :
    _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.residueToModel B r b = algebraMap (MvPolynomial (Fin r) (ResidueField B)) (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.ResidueLaurentRing B r) (C (residue B b)) := by
  rw [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.residueToModel, RingHom.comp_apply, IsScalarTower.algebraMap_apply (ResidueField B)
    (MvPolynomial (Fin r) (ResidueField B)) (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.ResidueLaurentRing B r), MvPolynomial.algebraMap_eq]

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelToClosedFiber_residueToModel (b : B) : _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelToClosedFiber l (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.residueToModel B r b) = Ideal.Quotient.mk _ (algebraMap B (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l) b) := by
  rw [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.residueToModel_eq_algebraMap, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelToClosedFiber_algebraMap, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.residuePolynomialToClosedFiber, coe_eval₂Hom, eval₂_C, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.residueFieldToClosedFiber_residue]

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelToClosedFiber_modelVariable (D : Fin r) : _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelToClosedFiber l (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelVariable D) = _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberCoordinate l D := by
  rw [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelToClosedFiber_algebraMap, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.residuePolynomialToClosedFiber, coe_eval₂Hom, eval₂_X]

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberToModel_comp_modelToClosedFiber : (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberToModel l).comp (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelToClosedFiber l) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext
    (Submonoid.powers (∏ D : Fin r, (X D : MvPolynomial (Fin r) (ResidueField B))))
  apply MvPolynomial.ringHom_ext
  · intro c
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective c
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [← _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.residueToModel_eq_algebraMap, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelToClosedFiber_residueToModel, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.algebraMap_squareRootCover_eq, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberToModel_mk_polynomial]
    simp [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.polynomialToModel]
  · intro D
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelToClosedFiber_modelVariable, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberCoordinate]
    split_ifs with h
    · rw [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberToModel_mk_polynomial]; simp [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.polynomialToModel, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelValues, h]
    · rw [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberToModel_mk_polynomial]; simp [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.polynomialToModel, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelValues, h]

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.rootVariable_mem_closedFiberIdeal (D : Fin r) (h : ¬ IsUnit (l D)) : _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.rootVariable l D ∈ _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberIdeal l :=
  Ideal.mem_sup_right (Ideal.subset_span ⟨⟨D, h⟩, rfl⟩)

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelToClosedFiber_comp_closedFiberToModel : (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelToClosedFiber l).comp (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberToModel l) = RingHom.id _ := by
  apply Ideal.Quotient.ringHom_ext
  apply Ideal.Quotient.ringHom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers (∏ D : Fin r, (X (Sum.inr D) : _root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverPolynomials B r)))
  apply MvPolynomial.ringHom_ext
  · intro b
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberToModel_mk_polynomial]
    simp only [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.polynomialToModel, coe_eval₂Hom, eval₂_C]
    rw [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelToClosedFiber_residueToModel, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.algebraMap_squareRootCover_eq]
  · intro i
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberToModel_mk_polynomial]
    simp only [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.polynomialToModel, coe_eval₂Hom, eval₂_X]
    cases i with
    | inl D =>
      simp only [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelValues, Sum.elim_inl]
      split_ifs with h
      · rw [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelToClosedFiber_modelVariable, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberCoordinate, if_pos h]
      · rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
        exact _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.rootVariable_mem_closedFiberIdeal l D h
    | inr D =>
      simp only [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelValues, Sum.elim_inr]
      split_ifs with h
      · rw [map_mul, map_pow, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelToClosedFiber_modelVariable, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelToClosedFiber_residueToModel, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberCoordinate, if_pos h, ← map_pow, ← map_mul, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.rootVariable_sq_eq,
          mul_assoc, ← map_mul, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.mul_inverseOrZero l h, map_one, mul_one]
      · rw [_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelToClosedFiber_modelVariable, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberCoordinate, if_neg h]

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.isRegularRing_closedFiber : IsRegularRing (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l ⧸ _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberIdeal l) := by
  haveI : IsRegularRing (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.ResidueLaurentRing B r) := _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.isRegularRing_localization_submonoid _
  exact IsRegularRing.of_ringEquiv (RingEquiv.ofRingHom (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelToClosedFiber l) (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberToModel l) (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.modelToClosedFiber_comp_closedFiberToModel l) (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.closedFiberToModel_comp_modelToClosedFiber l))

end

end

end Desingularization.FunctorialResolution.SquareRootCharts.Regularity.ClosedFibre

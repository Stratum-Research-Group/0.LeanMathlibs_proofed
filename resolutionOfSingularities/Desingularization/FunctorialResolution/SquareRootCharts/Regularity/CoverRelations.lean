import Desingularization.FunctorialResolution.SquareRootCharts.Definitions
import Desingularization.FunctorialResolution.SquareRootCharts.Regularity.SquareRootQuotients
namespace Desingularization.FunctorialResolution.SquareRootCharts.Regularity.CoverRelations
universe u

section

open MvPolynomial

section

variable {A L : Type*} [CommRing A] [CommRing L] [Algebra A L] (M : Submonoid A) [IsLocalization M L]
  (I : Ideal A) (I' : Ideal L) (hI : I' = I.map (algebraMap A L))

include hI in
theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.le_comap_algebraMap_of_eq_map : I ≤ I'.comap (algebraMap A L) := hI ▸ Ideal.le_comap_map

noncomputable abbrev _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.quotientAlgebraMap : A ⧸ I →+* L ⧸ I' :=
  Ideal.quotientMap I' (algebraMap A L) (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.le_comap_algebraMap_of_eq_map I I' hI)

include M in
theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.isLocalization_quotientMap :
    letI := (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.quotientAlgebraMap I I' hI).toAlgebra
    IsLocalization (M.map (Ideal.Quotient.mk I)) (L ⧸ I') := by
  letI := (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.quotientAlgebraMap I I' hI).toAlgebra
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, m, hm, rfl⟩
    change IsUnit (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.quotientAlgebraMap I I' hI (Ideal.Quotient.mk I m))
    rw [Ideal.quotientMap_mk]
    exact (IsLocalization.map_units L (⟨m, hm⟩ : M)).map _
  · intro z
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨x, m⟩, hx⟩ := IsLocalization.surj M y
    refine ⟨⟨Ideal.Quotient.mk I x, ⟨_, m, m.2, rfl⟩⟩, ?_⟩
    change _ * _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.quotientAlgebraMap I I' hI (Ideal.Quotient.mk I m) = _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.quotientAlgebraMap I I' hI (Ideal.Quotient.mk I x)
    simp only [Ideal.quotientMap_mk, ← map_mul, hx]
  · intro x y hxy
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
    change _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.quotientAlgebraMap I I' hI (Ideal.Quotient.mk I f) = _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.quotientAlgebraMap I I' hI (Ideal.Quotient.mk I g) at hxy
    simp only [Ideal.quotientMap_mk] at hxy
    rw [Ideal.Quotient.eq, ← map_sub, hI, IsLocalization.mem_map_algebraMap_iff M] at hxy
    obtain ⟨⟨⟨j, hj⟩, s⟩, hs⟩ := hxy
    rw [← map_mul, ← sub_eq_zero, ← map_sub, IsLocalization.map_eq_zero_iff M] at hs
    obtain ⟨c, hc⟩ := hs
    refine ⟨⟨_, c * s, (c * s).2, rfl⟩, ?_⟩
    simp only [← map_mul]
    rw [Ideal.Quotient.eq]
    have : (c : A) * s * f - c * s * g = c * j := by
      linear_combination hc
    rw [this]
    exact I.mul_mem_left _ hj

end

section

variable {B : Type u} [CommRing B] {r : ℕ} (l : Fin r → B)

noncomputable abbrev _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.coverRelation : Fin r → _root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverPolynomials B r :=
  fun D => X (Sum.inl D) ^ 2 - X (Sum.inr D) * C (l D)

noncomputable abbrev _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.coverRelationIdeal : Ideal (_root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverPolynomials B r) := Ideal.span (Set.range (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.coverRelation l))

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.span_coverRelation_eq_map :
    Ideal.span (Set.range fun D : Fin r => algebraMap (_root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverPolynomials B r) (_root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverLocalization B r) (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.coverRelation l D)) =
      (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.coverRelationIdeal l).map (algebraMap _ _) := by
  rw [Ideal.map_span, ← Set.range_comp]
  rfl

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.quotient_coverRelationIdeal_flat : Module.Flat B (_root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverPolynomials B r ⧸ _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.coverRelationIdeal l) := by
  let e := sumAlgEquiv B (Fin r) (Fin r)
  have h : _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootIdeal (MvPolynomial (Fin r) B) (fun D => X D * C (l D)) =
      (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.coverRelationIdeal l).map (e : _root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverPolynomials B r →+* _) := by
    rw [Ideal.map_span, ← Set.range_comp]
    refine congrArg Ideal.span (congrArg Set.range (funext fun D => ?_))
    simp [e, _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.coverRelation, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr, sumAlgEquiv_C_inl]
  haveI : Module.Flat (MvPolynomial (Fin r) B)
      (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.SquareRootQuotient (MvPolynomial (Fin r) B) (fun D => X D * C (l D))) := _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootQuotient_flat _ _
  haveI : Module.Flat B (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.SquareRootQuotient (MvPolynomial (Fin r) B) (fun D => X D * C (l D))) :=
    Module.Flat.trans B (MvPolynomial (Fin r) B) _
  exact Module.Flat.of_linearEquiv (Ideal.quotientEquivAlg (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.coverRelationIdeal l) _ e h).toLinearEquiv

theorem _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.squareRootCover_flat : Module.Flat B (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l) := by
  haveI := _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.quotient_coverRelationIdeal_flat l
  letI := (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.quotientAlgebraMap (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.coverRelationIdeal l) _ (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.span_coverRelation_eq_map l)).toAlgebra
  haveI := _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.isLocalization_quotientMap (L := _root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverLocalization B r)
    (Submonoid.powers (∏ D : Fin r, (X (Sum.inr D) : _root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverPolynomials B r))) (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.coverRelationIdeal l) _ (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.span_coverRelation_eq_map l)
  haveI : Module.Flat (_root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverPolynomials B r ⧸ _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.coverRelationIdeal l) (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l) := IsLocalization.flat _
    (Submonoid.map (Ideal.Quotient.mk (_root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.coverRelationIdeal l))
      (Submonoid.powers (∏ D : Fin r, (X (Sum.inr D) : _root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverPolynomials B r))))
  haveI : IsScalarTower B (_root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverPolynomials B r ⧸ _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.coverRelationIdeal l) (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l) :=
    IsScalarTower.of_algebraMap_eq (fun b => rfl)
  exact Module.Flat.trans B (_root_.Desingularization.FunctorialResolution.SquareRootCharts.RootCoverPolynomials B r ⧸ _root_.Desingularization.FunctorialResolution.SquareRootCharts.Regularity.coverRelationIdeal l) (_root_.Desingularization.FunctorialResolution.SquareRootCharts.SquareRootCover l)

end

end

end Desingularization.FunctorialResolution.SquareRootCharts.Regularity.CoverRelations

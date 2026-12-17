import Foliation.Curves.GaloisCharts.GluingMapPropernessIsoLocus
import Foliation.Curves.GaloisCharts.CompositeValuationCentre

namespace Foliation.Curves.GaloisCharts

open AlgebraicGeometry CategoryTheory Statement CompleteModels GaloisCharts

universe u

def valuationSubringOfValuationRing (R K' : Type u) [CommRing R] [IsDomain R] [ValuationRing R] [Field K'] [Algebra R K']
    [IsFractionRing R K'] : ValuationSubring K' where
  toSubring := (algebraMap R K').range
  mem_or_inv_mem' x := by
    rcases (ValuationRing.iff_isInteger_or_isInteger R K').1 inferInstance x with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact Or.inl ⟨r, hr⟩
    · exact Or.inr ⟨r, hr⟩

theorem mem_valuationSubringOfValuationRing (R K' : Type u) [CommRing R] [IsDomain R] [ValuationRing R] [Field K'] [Algebra R K']
    [IsFractionRing R K'] (x : K') : x ∈ valuationSubringOfValuationRing R K' ↔ ∃ r : R, algebraMap R K' r = x := Iff.rfl

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {s : ℕ} {A : Fin s → Subalgebra k K}
  {W : Scheme.{u}} [AlgebraicGeometry.IsIntegral W] {ι : ∀ j, Spec (.of (A j)) ⟶ W} {pW : W ⟶ Spec (.of k)}
  {φ : W.functionField →+* K}

theorem functionField_comp_stalkMap_eq (j : Fin s)
    (ε : K →+* (letI := specFunctionFieldAlgebra (A j); (Spec (.of (A j))).functionField))
    (hε : ∀ (U : W.Opens) [Nonempty U] [Nonempty (ι j ⁻¹ᵁ U)] (t : Γ(W, U)),
        ε (φ (W.germToFunctionField U t)) = (Spec (.of (A j))).germToFunctionField (ι j ⁻¹ᵁ U) ((ι j).app U t))
    (y : Spec (.of (A j))) (t : W.presheaf.stalk (ι j y)) :
    ε (φ (algebraMap _ W.functionField t)) =
      algebraMap ((Spec (.of (A j))).presheaf.stalk y) (Spec (.of (A j))).functionField ((ι j).stalkMap y t) := by
  obtain ⟨U, hU, t0, rfl⟩ := TopCat.Presheaf.exists_germ_eq W.presheaf t
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  have : Nonempty (ι j ⁻¹ᵁ U) := ⟨⟨y, hU⟩⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField, Scheme.Hom.germ_stalkMap_apply, hε U t0]
  exact (Scheme.algebraMap_germ_eq_germToFunctionField (X := Spec (.of (A j))) (U := ι j ⁻¹ᵁ U) (x := y) hU _).symm

theorem exists_localRing_hom_of_morphism_from_spec_field (hg : IsGluedSchemeOfModel k A W ι pW φ) {L : Type u} [Field L] (i : Spec (.of L) ⟶ W) :
    ∃ (O : Subalgebra k K) (ρ : O →+* L), IsLocalRingOfModel k A O ∧
      (∀ z : O, ρ z = 0 ↔ IsNonunitIn (O : Set K) (z : K)) ∧
      (∀ j (y : Spec (.of (A j))), ι j y = i (IsLocalRing.closedPoint (CommRingCat.of L)) →
        localizationSet k (A j) y.asIdeal = (O : Set K)) ∧
      ∀ j (h : A j →+* L), Spec.map (CommRingCat.ofHom h) ≫ ι j = i →
        ∀ a : A j, ∃ ha : (a : K) ∈ O, ρ ⟨a, ha⟩ = h a := by
  obtain ⟨hoi, hcov, hsame, hk, hlft, hqc, hsep, hpt, hε⟩ := hg
  obtain ⟨j0, y0, hy0⟩ := hcov (i (IsLocalRing.closedPoint (CommRingCat.of L)))
  let O := localizationSubalgebra k (A j0) y0.asIdeal y0.isPrime
  have hptw : stalkImageVia φ (i (IsLocalRing.closedPoint (CommRingCat.of L))) = (O : Set K) := hy0 ▸ hpt j0 y0
  let e0 : W.presheaf.stalk (i (IsLocalRing.closedPoint (CommRingCat.of L))) →+* K :=
    φ.comp (algebraMap _ W.functionField)
  have he0 : ∀ t, e0 t ∈ O := fun t => by
    rw [← SetLike.mem_coe, ← hptw]
    exact ⟨t, rfl⟩
  let e1 := e0.codRestrict O he0
  have hinj : Function.Injective e1 := fun a b hab =>
    (φ.injective.comp (IsFractionRing.injective _ W.functionField)) (congrArg Subtype.val hab)
  have hsurj : Function.Surjective e1 := fun z => by
    have hz : (z : K) ∈ stalkImageVia φ (i (IsLocalRing.closedPoint (CommRingCat.of L))) := by rw [hptw]; exact z.2
    obtain ⟨t, ht⟩ := hz
    exact ⟨t, Subtype.ext ht⟩
  let eO := RingEquiv.ofBijective e1 ⟨hinj, hsurj⟩
  let σ := (Scheme.stalkClosedPointTo i).hom
  have hσ : ∀ t, σ t = 0 ↔ ¬ IsUnit t := fun t =>
    ⟨fun h hu => by
      have := hu.map σ
      rw [h] at this
      exact not_isUnit_zero this,
     fun h => by
      by_contra h0
      exact h (isUnit_of_map_unit σ t (isUnit_iff_ne_zero.2 h0))⟩
  refine ⟨O, σ.comp eO.symm.toRingHom, ⟨j0, _, y0.isPrime, rfl⟩, ?_, ?_, ?_⟩
  · intro z
    rw [isNonunitIn_coe_iff_not_isUnit O z]
    change σ (eO.symm z) = 0 ↔ _
    rw [hσ, isUnit_map_iff eO.symm z]
  · intro j y hy
    have := hpt j y
    rw [hy, hptw] at this
    exact this.symm
  · intro j h hh a
    obtain ⟨ε, hε1, hε2⟩ := hε j
    subst hh
    have := hoi j
    let y' := (Spec.map (CommRingCat.ofHom h)) (IsLocalRing.closedPoint (CommRingCat.of L))
    let ga := (Spec (.of (A j))).presheaf.germ ⊤ y' trivial ((Scheme.ΓSpecIso (.of (A j))).inv a)
    let t := (inv ((ι j).stalkMap y')).hom ga
    have hst : ((ι j).stalkMap y').hom t = ga := by
      simp only [t]
      exact IsIso.inv_hom_id_apply _ _
    have het : e0 t = a := by
      apply ε.injective
      rw [hε1 a]
      change ε (φ (algebraMap _ _ t)) = _
      rw [functionField_comp_stalkMap_eq j ε hε2 y' t, hst]
      have : Nonempty (⊤ : (Spec (.of (A j))).Opens) := ⟨⟨y', trivial⟩⟩
      exact (Scheme.algebraMap_germ_eq_germToFunctionField (X := Spec (.of (A j))) (U := ⊤) (x := y')
        (by trivial) _).trans rfl
    have hmem : (a : K) ∈ O := het ▸ he0 t
    refine ⟨hmem, ?_⟩
    have h1 : eO.symm ⟨a, hmem⟩ = t := eO.symm_apply_eq.2 (Subtype.ext het.symm)
    change σ (eO.symm ⟨a, hmem⟩) = h a
    rw [h1]
    have h2 : (Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom h))).hom ga = h a := by
      have := congrArg (fun F => F.hom ((Scheme.ΓSpecIso (.of (A j))).inv a))
        (Scheme.germ_stalkClosedPointTo_Spec (CommRingCat.ofHom h))
      simpa using this
    simp only [σ, Scheme.stalkClosedPointTo_comp]
    rw [← h2, ← hst]
    rfl

end Foliation.Curves.GaloisCharts

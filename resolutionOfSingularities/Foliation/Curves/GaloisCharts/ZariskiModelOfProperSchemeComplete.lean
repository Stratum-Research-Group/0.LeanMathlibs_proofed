import Foliation.Curves.GaloisCharts.ZariskiModelOfSchemeAffineCover

open AlgebraicGeometry CategoryTheory Foliation.Statement.CompleteModels Desingularization.SemistableReduction.SchemeModels Foliation.Compat.Regularity Foliation.Compat.Torification

namespace Foliation.Curves.GaloisCharts

universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] {K : Type u} [Field K] [Algebra k K]
  (M : FunctionFieldModel X k K)

def baseFieldToValuationSubring (V : ValuationSubring K) (hV : IsValuationRingOver k V) : k →+* V := (algebraMap k K).codRestrict V hV

theorem spec_functionField_square_comm_valuationSubring (V : ValuationSubring K) (hV : IsValuationRingOver k V) :
    (Spec.map (SeparatedModels.functionFieldToFieldHom M) ≫ X.fromSpecStalk (genericPoint X)) ≫ M.s =
    Spec.map (CommRingCat.ofHom (algebraMap V K)) ≫ Spec.map (CommRingCat.ofHom (baseFieldToValuationSubring V hV)) := by
  rw [← cancel_mono (Spec (.of k)).toSpecΓ, Category.assoc, Category.assoc,
    Scheme.toSpecΓ_naturality, Scheme.fromSpecStalk_toSpecΓ_assoc, ← SpecMap_ΓSpecIso_hom]
  simp only [← Spec.map_comp]
  congr 1
  ext c
  obtain ⟨d, rfl⟩ : ∃ d, (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom d = c :=
    ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom c, by simp⟩
  have h := M.kcomp d
  simp only [SeparatedModels.functionFieldToFieldHom, baseFieldToValuationSubring, CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
    Iso.inv_hom_id_apply]
  exact h

theorem isNonunitIn_range_of_injective_iff_not_isUnit {A : Type*} [CommRing A] (g : A →+* K) (hg : Function.Injective g) (t : A) :
    IsNonunitIn (Set.range g) (g t) ↔ ¬ IsUnit t := by
  constructor
  · rintro (h | h) ⟨u, rfl⟩
    · have : g (u * u⁻¹ : Aˣ) = 1 := by simp
      rw [Units.val_mul, map_mul, h, zero_mul] at this
      exact zero_ne_one this
    · apply h
      refine ⟨(u⁻¹ : Aˣ), ?_⟩
      exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
  · intro h
    by_cases h0 : g t = 0
    · exact Or.inl h0
    · right
      rintro ⟨s, hs⟩
      apply h
      have : g (t * s) = g 1 := by rw [map_mul, hs, map_one, mul_inv_cancel₀ h0]
      exact isUnit_iff_exists_inv.2 ⟨s, hg this⟩

theorem exists_stalk_dominated_by_valuationSubring_of_universallyClosed [UniversallyClosed M.s] (V : ValuationSubring K) (hV : IsValuationRingOver k V) :
    ∃ x : X, RingDominates (M.stalkSubalgebra x : Set K) (V : Set K) := by
  have hE : ValuativeCriterion.Existence M.s := by
    have h1 : @UniversallyClosed _ _ M.s := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at h1
    exact h1.1
  let sq : ValuativeCommSq M.s :=
    { R := V, K := K,
      i₁ := Spec.map (SeparatedModels.functionFieldToFieldHom M) ≫ X.fromSpecStalk (genericPoint X),
      i₂ := Spec.map (CommRingCat.ofHom (baseFieldToValuationSubring V hV)),
      commSq := ⟨spec_functionField_square_comm_valuationSubring M V hV⟩ }
  obtain ⟨⟨l, hl, -⟩⟩ := (hE sq).exists_lift
  have hl2 : Spec.map (CommRingCat.ofHom (algebraMap V K)) ≫ l =
      Spec.map (SeparatedModels.functionFieldToFieldHom M) ≫ X.fromSpecStalk (genericPoint X) := hl
  set x := l (IsLocalRing.closedPoint (CommRingCat.of V)) with hx
  let ψ := Scheme.stalkClosedPointTo l
  have hl' : Spec.map ψ ≫ X.fromSpecStalk x = l := Scheme.Spec_stalkClosedPointTo_fromSpecStalk l
  have key : ψ ≫ CommRingCat.ofHom (algebraMap V K) = stalkToFunctionField x ≫ SeparatedModels.functionFieldToFieldHom M := by
    apply Spec.map_injective
    rw [← cancel_mono (X.fromSpecStalk x), Spec.map_comp, Category.assoc, hl', hl2, Spec.map_comp,
      Category.assoc, stalkToFunctionField, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  have hpt : ∀ t, ((ψ.hom t : V) : K) = SeparatedModels.stalkToField M x t := fun t => congrArg (fun h => h.hom t) key
  refine ⟨x, ?_⟩
  rw [SeparatedModels.coe_stalkSubalgebra_eq_range M x]
  have hVr : (V : Set K) = Set.range V.subtype := Subtype.range_coe.symm
  refine ⟨?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    rw [← hpt]
    exact (ψ.hom t).2
  · rintro _ ⟨t, rfl⟩
    rw [isNonunitIn_range_of_injective_iff_not_isUnit _ (SeparatedModels.stalkToField_injective M x), ← hpt, hVr]
    rw [show ((ψ.hom t : V) : K) = V.subtype (ψ.hom t) from rfl,
      isNonunitIn_range_of_injective_iff_not_isUnit _ Subtype.val_injective, isUnit_map_iff]

end Foliation.Curves.GaloisCharts

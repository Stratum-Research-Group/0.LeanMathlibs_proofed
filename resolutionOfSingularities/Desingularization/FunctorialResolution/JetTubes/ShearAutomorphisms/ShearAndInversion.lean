import Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms.GroupFunctionFields
import Desingularization.FunctorialResolution.JetTubes.CoefficientExtension.NearOneExpansions
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

open MvPolynomial Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.Functorial.StableCharts

universe u

namespace Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms

noncomputable section

variable {k : Type u} [Field k] {L1 r : ℕ}

def toGroupFunctionField : GroupCoordinateRing k L1 r →ₐ[k] GroupFunctionField k L1 r := awayToField (evalGroupPolynomial k L1 r) isFractionRing_groupPolynomialRing (determinantPolynomial k L1 r) determinantPolynomial_ne_zero

theorem toGroupFunctionField_algebraMap (p : GroupPolynomialRing k L1 r) : toGroupFunctionField (algebraMap (GroupPolynomialRing k L1 r) (GroupCoordinateRing k L1 r) p) = evalGroupPolynomial k L1 r p :=
  awayToField_algebraMap _ _ _ _ p

theorem toGroupFunctionField_coordVar_inl (x : Coordinate r (L1 + r)) : toGroupFunctionField (coordVar (k := k) (L1 := L1) (Sum.inl x)) = toFractionField k L1 r (X x) := by
  rw [coordVar, toGroupFunctionField_algebraMap, evalGroupPolynomial_X_inl]

theorem toGroupFunctionField_coordVar_inr (w : ExtendedVariables L1 r) : toGroupFunctionField (coordVar (k := k) (L1 := L1) (Sum.inr w)) = constantsToFractionField k L1 r (extendedCoord k w) := by
  rw [coordVar, toGroupFunctionField_algebraMap, evalGroupPolynomial_X_inr]

def genericPointIn {R : Subalgebra k (GroupFunctionField k L1 r)} (hR : coordinateRing r (L1 + r) (WeightComponents.polynomialSubalgebra k L1 r) ≤ R) : GroupPoint r L1 R where
  linearPart := groupElement (WeightComponents.groupCoordinateMap hR) (WeightComponents.isUnit_groupCoordinateMap_det hR)
  firstUnit := unitU (WeightComponents.groupCoordinateMap hR) (WeightComponents.isUnit_groupCoordinateMap_det hR)
  secondUnit := unitV (WeightComponents.groupCoordinateMap hR) (WeightComponents.isUnit_groupCoordinateMap_det hR)
  baseShift := fun i => WeightComponents.translationInRing hR (Fin.castAdd r i)
  fiberShift := fun j => WeightComponents.translationInRing hR (Fin.natAdd L1 j)

theorem map_genericPointIn {R : Subalgebra k (GroupFunctionField k L1 r)} (hR : coordinateRing r (L1 + r) (WeightComponents.polynomialSubalgebra k L1 r) ≤ R) :
    GroupPoint.map R.val (genericPointIn hR) = GroupPoint.map toGroupFunctionField (_root_.Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms.genericPoint k L1 r) := by
  refine GroupPoint.ext_coords (fun x => ?_)
  rw [GroupPoint.coords_map, GroupPoint.coords_map, genericPoint_coords, toGroupFunctionField_coordVar_inl]
  rcases x with ⟨a, b⟩ | _ | _ | l
  · simp [GroupPoint.coords, genericPointIn, WeightComponents.groupCoordinateMap, embedVariables]
  · simp [GroupPoint.coords, genericPointIn, WeightComponents.groupCoordinateMap, embedVariables]
  · simp [GroupPoint.coords, genericPointIn, WeightComponents.groupCoordinateMap, embedVariables]
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) l <;> simp [GroupPoint.coords, genericPointIn, WeightComponents.translationInRing]

variable {ρ1 : Matrix (Fin L1) (Fin L1) (MvPolynomial (GeneralLinearVariables r) k)} (M : ℕ) (hρ : IsRepresentation ρ1)

def shearAut : GroupFunctionField k L1 r ≃ₐ[k] GroupFunctionField k L1 r := fieldAutOfAwayAut (evalGroupPolynomial k L1 r) isFractionRing_groupPolynomialRing (determinantPolynomial k L1 r) determinantPolynomial_ne_zero (shearEquiv M hρ)

def inversionAut : GroupFunctionField k L1 r ≃ₐ[k] GroupFunctionField k L1 r := fieldAutOfAwayAut (evalGroupPolynomial k L1 r) isFractionRing_groupPolynomialRing (determinantPolynomial k L1 r) determinantPolynomial_ne_zero (inversionEquiv M hρ)

theorem shearAut_toGroupFunctionField (a : GroupCoordinateRing k L1 r) : shearAut M hρ (toGroupFunctionField a) = toGroupFunctionField (shearMap ρ1 M a) :=
  fieldAutOfAwayAut_awayToField _ _ _ _ _ a

theorem inversionAut_toGroupFunctionField (a : GroupCoordinateRing k L1 r) : inversionAut M hρ (toGroupFunctionField a) = toGroupFunctionField (inversionMap ρ1 M a) :=
  fieldAutOfAwayAut_awayToField _ _ _ _ _ a

theorem ringHom_ext_toGroupFunctionField {f g : GroupFunctionField k L1 r →+* GroupFunctionField k L1 r} (h : ∀ a : GroupCoordinateRing k L1 r, f (toGroupFunctionField a) = g (toGroupFunctionField a)) : f = g :=
  ringHom_ext_fractionField (evalGroupPolynomial k L1 r) isFractionRing_groupPolynomialRing (fun p => by rw [← toGroupFunctionField_algebraMap]; exact h _)

theorem shearAut_groupVar (x : Coordinate r (L1 + r)) : shearAut M hρ (toFractionField k L1 r (X x)) = toFractionField k L1 r (X x) := by
  rw [← toGroupFunctionField_coordVar_inl, shearAut_toGroupFunctionField, shearMap_coordVar_inl]

set_option maxRecDepth 1800 in
theorem shearAut_inversionAut_sq (z : GroupFunctionField k L1 r) : shearAut M hρ (inversionAut M hρ (shearAut M hρ (inversionAut M hρ z))) = z := by
  set θ : GroupFunctionField k L1 r →+* GroupFunctionField k L1 r :=
    ((shearAut M hρ : GroupFunctionField k L1 r →+* GroupFunctionField k L1 r)).comp (inversionAut M hρ : GroupFunctionField k L1 r →+* GroupFunctionField k L1 r) with hθ
  have hθa : ∀ a, θ (toGroupFunctionField a) = toGroupFunctionField (shearMap ρ1 M (inversionMap ρ1 M a)) := by
    intro a
    rw [hθ, RingHom.comp_apply, RingHom.coe_coe, RingHom.coe_coe, inversionAut_toGroupFunctionField, shearAut_toGroupFunctionField]
  have h : θ.comp θ = RingHom.id _ := by
    refine ringHom_ext_toGroupFunctionField (fun a => ?_)
    rw [RingHom.comp_apply, hθa, hθa, RingHom.id_apply]
    have := DFunLike.congr_fun (shearMap_comp_inversionMap_sq M hρ) a
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at this
    rw [this]
  have := DFunLike.congr_fun h z
  rw [RingHom.comp_apply, hθ] at this
  exact this

theorem shearAut_symm_eq (z : GroupFunctionField k L1 r) : (shearAut M hρ).symm z = inversionAut M hρ (shearAut M hρ (inversionAut M hρ z)) := by
  conv_lhs => rw [← shearAut_inversionAut_sq M hρ z]
  exact (shearAut M hρ).symm_apply_apply _

theorem shearAut_coord (w : ExtendedVariables L1 r) : shearAut M hρ (constantsToFractionField k L1 r (extendedCoord k w)) = extendedCoaction ρ1 hρ M (extendedCoord k w) := by
  have hR : coordinateRing r (L1 + r) (WeightComponents.polynomialSubalgebra k L1 r) ≤ ⊤ := le_top
  have e := WeightComponents.coaction_coordinate_at_point hR ρ1 hρ M (⊤ : Subalgebra k (GroupFunctionField k L1 r)).val w
  have e0 : ((⊤ : Subalgebra k (GroupFunctionField k L1 r)).val
      ⟨extendedCoaction ρ1 hρ M (extendedCoord k w), WeightComponents.coaction_mem hR ρ1 hρ M (X w)⟩) = extendedCoaction ρ1 hρ M (extendedCoord k w) := rfl
  rw [e0] at e
  have hpt : GroupPoint.map toGroupFunctionField (_root_.Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms.genericPoint k L1 r) = ⟨WeightComponents.groupPoint hR (⊤ : Subalgebra k (GroupFunctionField k L1 r)).val, WeightComponents.firstUnitPoint hR (⊤ : Subalgebra k (GroupFunctionField k L1 r)).val,
      WeightComponents.secondUnitPoint hR (⊤ : Subalgebra k (GroupFunctionField k L1 r)).val, WeightComponents.firstTranslationPoint hR (⊤ : Subalgebra k (GroupFunctionField k L1 r)).val,
      WeightComponents.secondTranslationPoint hR (⊤ : Subalgebra k (GroupFunctionField k L1 r)).val⟩ := by
    refine GroupPoint.ext_coords (fun x => ?_)
    rw [GroupPoint.coords_map, genericPoint_coords, toGroupFunctionField_coordVar_inl]
    rcases x with ⟨a, b⟩ | _ | _ | l
    · simp [GroupPoint.coords, WeightComponents.groupPoint_apply]
    · simp [GroupPoint.coords, WeightComponents.firstUnitPoint_val]
    · simp [GroupPoint.coords, WeightComponents.secondUnitPoint_val]
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) l <;> simp [GroupPoint.coords, WeightComponents.firstTranslationPoint, WeightComponents.secondTranslationPoint, WeightComponents.translationInRing]
  have hc : (fun w => toGroupFunctionField (genericCoords k L1 r w)) = WeightComponents.coordinatePoint hR (⊤ : Subalgebra k (GroupFunctionField k L1 r)).val := by
    funext w'; rw [genericCoords, toGroupFunctionField_coordVar_inr]; rfl
  rw [e, ← toGroupFunctionField_coordVar_inr, shearAut_toGroupFunctionField, shearMap_coordVar_inr, GroupPoint.map_act, hc, hpt]; rfl

theorem shearAut_base (f : ExtendedFunctionField k L1 r) : shearAut M hρ (constantsToFractionField k L1 r f) = extendedCoaction ρ1 hρ M f := by
  have h : ((shearAut M hρ : GroupFunctionField k L1 r →+* GroupFunctionField k L1 r)).comp (constantsToFractionField k L1 r) = (extendedCoaction ρ1 hρ M : ExtendedFunctionField k L1 r →+* GroupFunctionField k L1 r) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (ExtendedVariables L1 r) k))
    apply MvPolynomial.ringHom_ext
    · intro c
      have hc : algebraMap (MvPolynomial (ExtendedVariables L1 r) k) (ExtendedFunctionField k L1 r) (C c) = algebraMap k (ExtendedFunctionField k L1 r) c := by
        rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      show shearAut M hρ (constantsToFractionField k L1 r (algebraMap _ (ExtendedFunctionField k L1 r) (C c))) = extendedCoaction ρ1 hρ M (algebraMap _ (ExtendedFunctionField k L1 r) (C c))
      rw [hc, AlgHom.commutes, show constantsToFractionField k L1 r (algebraMap k (ExtendedFunctionField k L1 r) c) = algebraMap k (GroupFunctionField k L1 r) c from
        (IsScalarTower.algebraMap_apply k (ExtendedFunctionField k L1 r) (GroupFunctionField k L1 r) c).symm, AlgEquiv.commutes]
    · intro w
      exact shearAut_coord M hρ w
  exact DFunLike.congr_fun h f

theorem inversionAut_base (f : ExtendedFunctionField k L1 r) : inversionAut M hρ (constantsToFractionField k L1 r f) = constantsToFractionField k L1 r f := by
  have h : ((inversionAut M hρ : GroupFunctionField k L1 r →+* GroupFunctionField k L1 r)).comp (constantsToFractionField k L1 r) = constantsToFractionField k L1 r := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (ExtendedVariables L1 r) k))
    apply MvPolynomial.ringHom_ext
    · intro c
      have hc : algebraMap (MvPolynomial (ExtendedVariables L1 r) k) (ExtendedFunctionField k L1 r) (C c) = algebraMap k (ExtendedFunctionField k L1 r) c := by
        rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      show inversionAut M hρ (constantsToFractionField k L1 r (algebraMap _ (ExtendedFunctionField k L1 r) (C c))) = constantsToFractionField k L1 r (algebraMap _ (ExtendedFunctionField k L1 r) (C c))
      rw [hc, show constantsToFractionField k L1 r (algebraMap k (ExtendedFunctionField k L1 r) c) = algebraMap k (GroupFunctionField k L1 r) c from
        (IsScalarTower.algebraMap_apply k (ExtendedFunctionField k L1 r) (GroupFunctionField k L1 r) c).symm, AlgEquiv.commutes]
    · intro w
      exact (by rw [← toGroupFunctionField_coordVar_inr, inversionAut_toGroupFunctionField, inversionMap_coordVar_inr] : inversionAut M hρ (_root_.Desingularization.FunctorialResolution.JetTubes.constantsToFractionField k L1 r (_root_.Desingularization.FunctorialResolution.JetTubes.extendedCoord k w)) = _root_.Desingularization.FunctorialResolution.JetTubes.constantsToFractionField k L1 r (_root_.Desingularization.FunctorialResolution.JetTubes.extendedCoord k w))
  exact DFunLike.congr_fun h f

theorem shearAut_symm_base (f : ExtendedFunctionField k L1 r) : (shearAut M hρ).symm (constantsToFractionField k L1 r f) = inversionAut M hρ (extendedCoaction ρ1 hρ M f) := by
  rw [shearAut_symm_eq, inversionAut_base, shearAut_base]

theorem shearAut_symm_groupVar (x : Coordinate r (L1 + r)) : (shearAut M hρ).symm (toFractionField k L1 r (X x)) = toFractionField k L1 r (X x) := by
  conv_lhs => rw [← shearAut_groupVar M hρ x]
  exact (shearAut M hρ).symm_apply_apply _

theorem evalGroupPolynomial_rename_inl (p : MvPolynomial (Coordinate r (L1 + r)) k) :
    evalGroupPolynomial k L1 r (rename Sum.inl p) = toFractionField k L1 r (MvPolynomial.map (algebraMap k (ExtendedFunctionField k L1 r)) p) := by
  have h : (evalGroupPolynomial k L1 r : GroupPolynomialRing k L1 r →+* GroupFunctionField k L1 r).comp (rename (R := k) (Sum.inl : _ → Coordinate r (L1 + r) ⊕ ExtendedVariables L1 r)).toRingHom =
      (toFractionField k L1 r).comp (MvPolynomial.map (algebraMap k (ExtendedFunctionField k L1 r))) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, RingHom.coe_coe,
        rename_C, map_C, toFractionField_C]
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
    · intro x
      simp [evalGroupPolynomial]
  exact DFunLike.congr_fun h p

theorem evalGroupPolynomial_determinant : evalGroupPolynomial k L1 r (determinantPolynomial k L1 r) = toFractionField k L1 r (detPolyExtended k L1 r) := by
  rw [determinantPolynomial, evalGroupPolynomial_rename_inl, detPoly_map]

theorem shearMap_algebraMap (p : GroupPolynomialRing k L1 r) : shearMap ρ1 M (algebraMap (GroupPolynomialRing k L1 r) (GroupCoordinateRing k L1 r) p) =
    aeval (Sum.elim (fun x => coordVar (k := k) (L1 := L1) (Sum.inl x)) (GroupPoint.act ρ1 M (_root_.Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms.genericPoint k L1 r) (genericCoords k L1 r))) p := by
  simp [shearMap]

theorem inversionMap_algebraMap (p : GroupPolynomialRing k L1 r) : inversionMap ρ1 M (algebraMap (GroupPolynomialRing k L1 r) (GroupCoordinateRing k L1 r) p) =
    aeval (Sum.elim (GroupPoint.coords (GroupPoint.inv ρ1 M (_root_.Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms.genericPoint k L1 r))) (genericCoords k L1 r)) p := by
  simp [inversionMap]

theorem shearAut_det : shearAut M hρ (toFractionField k L1 r (detPolyExtended k L1 r)) = toFractionField k L1 r (detPolyExtended k L1 r) := by
  rw [← evalGroupPolynomial_determinant, ← toGroupFunctionField_algebraMap, shearAut_toGroupFunctionField, shearMap_algebraMap, ← aeval_coordVar, aeval_determinantPolynomial, aeval_determinantPolynomial]; rfl

theorem shearAut_det_inv : shearAut M hρ (toFractionField k L1 r (detPolyExtended k L1 r))⁻¹ = (toFractionField k L1 r (detPolyExtended k L1 r))⁻¹ := by
  rw [map_inv₀, shearAut_det]

theorem shearAut_symm_det_inv : (shearAut M hρ).symm (toFractionField k L1 r (detPolyExtended k L1 r))⁻¹ = (toFractionField k L1 r (detPolyExtended k L1 r))⁻¹ := by
  conv_lhs => rw [← shearAut_det_inv M hρ]
  exact (shearAut M hρ).symm_apply_apply _

theorem inversionAut_groupVar_mem {R : Subalgebra k (GroupFunctionField k L1 r)} (hR : coordinateRing r (L1 + r) (WeightComponents.polynomialSubalgebra k L1 r) ≤ R) (x : Coordinate r (L1 + r)) :
    inversionAut M hρ (toFractionField k L1 r (X x)) ∈ R := by
  rw [← toGroupFunctionField_coordVar_inl, inversionAut_toGroupFunctionField, inversionMap_coordVar_inl, ← GroupPoint.coords_map, GroupPoint.map_inv, ← map_genericPointIn hR, ← GroupPoint.map_inv, GroupPoint.coords_map]
  exact (GroupPoint.coords (GroupPoint.inv ρ1 M (genericPointIn hR)) x).2

theorem inversionAut_det_inv_mem {R : Subalgebra k (GroupFunctionField k L1 r)} (hR : coordinateRing r (L1 + r) (WeightComponents.polynomialSubalgebra k L1 r) ≤ R) :
    inversionAut M hρ (toFractionField k L1 r (detPolyExtended k L1 r))⁻¹ ∈ R := by
  have hu := GroupPoint.isUnit_det_coords (k := k) (GroupPoint.inv ρ1 M (genericPointIn hR))
  have e : inversionAut M hρ (toFractionField k L1 r (detPolyExtended k L1 r)) =
      ((aeval (GroupPoint.coords (GroupPoint.inv ρ1 M (genericPointIn hR)) ∘ embedVariables r (L1 + r)) (determinant r 0 k) : R) : GroupFunctionField k L1 r) := by
    rw [← evalGroupPolynomial_determinant, ← toGroupFunctionField_algebraMap, inversionAut_toGroupFunctionField, inversionMap_algebraMap, aeval_determinantPolynomial, ← Subalgebra.coe_val, ← AlgHom.comp_apply, ← AlgHom.comp_apply,
      MvPolynomial.comp_aeval, MvPolynomial.comp_aeval]
    congr 2
    funext x
    simp only [Function.comp_apply, Sum.elim_inl, AlgHom.coe_comp]
    rw [← GroupPoint.coords_map, GroupPoint.map_inv, ← GroupPoint.coords_map, GroupPoint.map_inv, map_genericPointIn hR]
  rw [map_inv₀, e]
  obtain ⟨v, hv⟩ := hu
  have h1 : ((v : R) : GroupFunctionField k L1 r) * ((v⁻¹ : Rˣ) : R) = 1 := by
    rw [← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one]
  rw [← hv, inv_eq_of_mul_eq_one_right h1]
  exact ((v⁻¹ : Rˣ) : R).2

theorem map_mem_localizedGroupRing (φ : GroupFunctionField k L1 r →ₐ[k] GroupFunctionField k L1 r) (B : Subalgebra k (ExtendedFunctionField k L1 r)) (h : GroupFunctionField k L1 r)
    (R₂ : Subalgebra k (GroupFunctionField k L1 r)) (hB : ∀ b ∈ B, φ (constantsToFractionField k L1 r b) ∈ R₂) (hX : ∀ x, φ (toFractionField k L1 r (X x)) ∈ R₂)
    (hD : φ (toFractionField k L1 r (detPolyExtended k L1 r))⁻¹ ∈ R₂) (hh : (φ h)⁻¹ ∈ R₂) :
    ∀ z ∈ localizedCoordinateRing r (L1 + r) B h, φ z ∈ R₂ := by
  have h1 : coordinateRing r (L1 + r) B ≤ R₂.comap φ := by
    refine Algebra.adjoin_le ?_
    rintro _ ((⟨b, hb, rfl⟩ | ⟨x, rfl⟩) | hz)
    · exact hB b hb
    · exact hX x
    · rw [Set.mem_singleton_iff] at hz; subst hz; exact hD
  have h2 : localizedCoordinateRing r (L1 + r) B h ≤ R₂.comap φ := by
    refine Algebra.adjoin_le ?_
    rintro y (hy | hy)
    · exact h1 hy
    · rw [Set.mem_singleton_iff] at hy; subst hy
      show φ h⁻¹ ∈ R₂
      rw [map_inv₀]; exact hh
  exact fun z hz => h2 hz

theorem inversionAut_mem_localizedGroupRing (B : Subalgebra k (ExtendedFunctionField k L1 r)) (hB : WeightComponents.polynomialSubalgebra k L1 r ≤ B) (h : GroupFunctionField k L1 r) :
    ∀ z ∈ localizedCoordinateRing r (L1 + r) B h, inversionAut M hρ z ∈ localizedCoordinateRing r (L1 + r) B (inversionAut M hρ h) := by
  have hR : coordinateRing r (L1 + r) (WeightComponents.polynomialSubalgebra k L1 r) ≤ localizedCoordinateRing r (L1 + r) B (inversionAut M hρ h) :=
    CoefficientExtension.extRing_le_extRingAway hB _
  refine map_mem_localizedGroupRing (inversionAut M hρ : GroupFunctionField k L1 r →ₐ[k] GroupFunctionField k L1 r) B h _ (fun b hb => ?_) (fun x => inversionAut_groupVar_mem M hρ hR x)
    (inversionAut_det_inv_mem M hρ hR) (Desingularization.Functorial.StableCharts.inv_mem_away _ _)
  show inversionAut M hρ (constantsToFractionField k L1 r b) ∈ _
  rw [inversionAut_base]
  exact Desingularization.Functorial.StableCharts.mem_away_of_mem _ _ (CoefficientExtension.algebraMap_mem_extRing B hb)

theorem inversionAut_mem_groupRing (B : Subalgebra k (ExtendedFunctionField k L1 r)) (hB : WeightComponents.polynomialSubalgebra k L1 r ≤ B) :
    ∀ z ∈ coordinateRing r (L1 + r) B, inversionAut M hρ z ∈ coordinateRing r (L1 + r) B := by
  intro z hz
  have := inversionAut_mem_localizedGroupRing M hρ B hB 1 z (by rw [CoefficientExtension.localizedExtension_one]; exact hz)
  rwa [map_one, CoefficientExtension.localizedExtension_one] at this

end

end Desingularization.FunctorialResolution.JetTubes.ShearAutomorphisms

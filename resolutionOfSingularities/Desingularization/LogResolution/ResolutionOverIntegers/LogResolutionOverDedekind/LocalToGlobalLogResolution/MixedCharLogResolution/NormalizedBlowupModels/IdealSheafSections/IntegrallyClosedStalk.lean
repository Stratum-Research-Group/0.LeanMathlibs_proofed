import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.NormalizedBlowupConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ChartLocalization
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel.NormalizationModel
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem genericPoint_mem_of_mem {W : S.Opens} {x : S} (hx : x ∈ W) : genericPoint S ∈ W :=
  ((genericPoint_spec S).specializes (Set.mem_univ x)).mem_open W.2 hx

theorem stalkToFunctionField_germ {W : S.Opens} {x : S} (hx : x ∈ W) (b : Γ(S, W)) :
    (stalkToFunctionField x).hom ((S.presheaf.germ W x hx).hom b) = (S.presheaf.germ W (genericPoint S) (genericPoint_mem_of_mem hx)).hom b := by
  simp only [stalkToFunctionField]
  exact TopCat.Presheaf.germ_stalkSpecializes_apply S.presheaf hx _ b

theorem stalkToFunctionField_injective (x : S) : Function.Injective (stalkToFunctionField x).hom := by
  intro a b hab
  obtain ⟨U, hU, a', rfl⟩ := TopCat.Presheaf.exists_germ_eq S.presheaf a
  obtain ⟨V, hV, b', rfl⟩ := TopCat.Presheaf.exists_germ_eq S.presheaf b
  have hUV : x ∈ U ⊓ V := ⟨hU, hV⟩
  have e1 := (S.presheaf.germ_res_apply (homOfLE (inf_le_left : U ⊓ V ≤ U)) x hUV a')
  have e2 := (S.presheaf.germ_res_apply (homOfLE (inf_le_right : U ⊓ V ≤ V)) x hUV b')
  rw [← e1, ← e2] at hab ⊢
  rw [stalkToFunctionField_germ hUV, stalkToFunctionField_germ hUV] at hab
  rw [germ_injective_of_isIntegral S _ _ hab]

noncomputable def stalkToField (x : S) : S.presheaf.stalk x →+* K := M.φ.comp (stalkToFunctionField x).hom

theorem stalkToField_injective (x : S) : Function.Injective (stalkToField M x) :=
  M.bij.1.comp (stalkToFunctionField_injective x)

theorem algebraMap_mem_range_stalkToField (x : S) (c : k) : algebraMap k K c ∈ Set.range (stalkToField M x) := by
  rw [← M.kcomp c]
  refine ⟨(S.presheaf.germ ⊤ x trivial).hom ((M.s.appTop).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)), ?_⟩
  simp only [stalkToField, RingHom.comp_apply]
  exact congrArg M.φ (stalkToFunctionField_germ (show x ∈ (⊤ : S.Opens) from trivial) _)

theorem mem_point_iff {x : S} {y : K} : y ∈ M.point x ↔ ∃ a, stalkToField M x a = y := by
  constructor
  · intro hy
    let T : Subalgebra k K :=
      { (stalkToField M x).range with
        algebraMap_mem' := fun c => by
          obtain ⟨a, ha⟩ := algebraMap_mem_range_stalkToField M x c
          exact ⟨a, ha⟩ }
    have : M.point x ≤ T := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨a, rfl⟩
      exact ⟨a, rfl⟩
    obtain ⟨a, ha⟩ := this hy
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩
    exact Algebra.subset_adjoin ⟨a, rfl⟩

theorem stalkToField_mem_point {x : S} (a : S.presheaf.stalk x) : stalkToField M x a ∈ M.point x := (mem_point_iff M).2 ⟨a, rfl⟩

theorem isUnitIn_stalkToField_iff {x : S} (a : S.presheaf.stalk x) : IsUnitIn (M.point x) (stalkToField M x a) ↔ IsUnit a := by
  constructor
  · rintro ⟨-, h0, hinv⟩
    obtain ⟨b, hb⟩ := (mem_point_iff M).1 hinv
    refine isUnit_iff_exists_inv.mpr ⟨b, stalkToField_injective M x ?_⟩
    rw [map_mul, hb, map_one, mul_inv_cancel₀ h0]
  · intro h
    obtain ⟨b, hb⟩ := h.exists_right_inv
    have hab : stalkToField M x a * stalkToField M x b = 1 := by rw [← map_mul, hb, map_one]
    refine ⟨stalkToField_mem_point M a, left_ne_zero_of_mul_eq_one hab, ?_⟩
    rw [inv_eq_of_mul_eq_one_right hab]
    exact stalkToField_mem_point M b

theorem isLocalSubalgebra_point (x : S) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLocalSubalgebra (M.point x) := by
  intro y hy
  obtain ⟨a, rfl⟩ := (mem_point_iff M).1 hy
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self a with h | h
  · exact Or.inl ((isUnitIn_stalkToField_iff M a).2 h)
  · refine Or.inr ?_
    have := (isUnitIn_stalkToField_iff M (1 - a)).2 h
    rwa [map_sub, map_one] at this

noncomputable def stalkEquivPoint (x : S) : S.presheaf.stalk x ≃+* M.point x :=
  RingEquiv.ofBijective ((stalkToField M x).codRestrict (M.point x).toSubring fun a => stalkToField_mem_point M a)
    ⟨fun a b h => stalkToField_injective M x (congrArg Subtype.val h),
     fun y => by
      obtain ⟨a, ha⟩ := (mem_point_iff M).1 y.2
      exact ⟨a, Subtype.ext ha⟩⟩

theorem isIntegrallyClosed_stalk_iff_point (x : S) : IsIntegrallyClosed (S.presheaf.stalk x) ↔ IsIntegrallyClosed (M.point x) :=
  ⟨fun _ => IsIntegrallyClosed.of_equiv (stalkEquivPoint M x), fun _ => IsIntegrallyClosed.of_equiv (stalkEquivPoint M x).symm⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.FunctionFieldModels.NormalizedBlowupModel.NormalizationModel

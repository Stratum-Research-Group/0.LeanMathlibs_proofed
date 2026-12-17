import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialDegreeIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularLocalRingOfQuasiRegular
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularityOfSncCharts
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RegularStalkImage
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StrictNormalCrossingsRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncCoordinatesStalk.RegularStalk
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

section

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncCoordinatesStalk.isUnitIn_iff_isUnit {R : Subalgebra k K} (x : R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · rintro ⟨-, h0, hi⟩
    refine ⟨⟨x, ⟨_, hi⟩, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
    · simp [mul_inv_cancel₀ h0]
    · simp [inv_mul_cancel₀ h0]
  · rintro ⟨u, rfl⟩
    have h1 : ((u : R) : K) * ((u⁻¹ : Rˣ) : R) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
    refine ⟨(u : R).2, left_ne_zero_of_mul_eq_one h1, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h1]; exact ((u⁻¹ : Rˣ) : R).2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncCoordinatesStalk.span_maximalIdealGenerators_eq_maximalIdeal {R : Subalgebra k K} [IsLocalRing R] {πR : Set K} (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogCoordinates R πR) (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsPositiveOrthant C) :
    Ideal.span (Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.maximalIdealGenerators C (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.boundaryEquation_mem C hS))) = maximalIdeal R := by
  set G : Set K := {f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((∏ i, C.e i ^ a i : Kˣ) : K)} ∪ Set.range C.y with hGdef
  have hG : (Submodule.span R G : Submodule R K) =
      Submodule.span R (Subtype.val '' Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.maximalIdealGenerators C (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.boundaryEquation_mem C hS))) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ (⟨a, ha, ha0, rfl⟩ | ⟨j, rfl⟩)
      · obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
          by_contra h; push Not at h; exact ha0 (funext h)
        have hnn := (hS a).mp ha
        set b : Fin C.r → ℕ := fun j => (a j).toNat with hb
        have hab : a = fun j => ((b j : ℕ) : ℤ) := funext fun j => (Int.toNat_of_nonneg (hnn j)).symm
        have hbi : b i ≠ 0 := by
          have := hnn i; simp only [hb]; omega
        rw [hab, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.coe_prod_chartUnits_zpow, show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial C.boundaryEquation b = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.monomial C.boundaryEquation b from rfl, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.monomial_eq_mul_monomial_sub_single C.boundaryEquation hbi]
        have hm := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.monomial_mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.boundaryEquation_mem C hS) (b - Pi.single i 1)
        have e : C.boundaryEquation i * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.monomial C.boundaryEquation (b - Pi.single i 1) =
            (⟨_, hm⟩ : R) • ((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.maximalIdealGenerators C (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.boundaryEquation_mem C hS) (Sum.inl i) : R) : K) := by
          rw [Subalgebra.smul_def]; simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.maximalIdealGenerators, mul_comm]
        rw [SetLike.mem_coe, e]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨Sum.inl i, rfl⟩, rfl⟩)
      · exact Submodule.subset_span ⟨_, ⟨Sum.inr j, rfl⟩, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨i | j, rfl⟩, rfl⟩
      · refine Submodule.subset_span (Or.inl ⟨Pi.single i 1, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.single_mem_monoid C hS i, ?_, ?_⟩)
        · intro h; simpa using congr_fun h i
        · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.coe_prod_chartUnits_single]; rfl
      · exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  ext z
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncCoordinatesStalk.isUnitIn_iff_isUnit]
  have h1 : (z : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R ↔ ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R z := ⟨fun h => h.2, fun h => ⟨z.2, h⟩⟩
  rw [← h1, C.maxl, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn, hG, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.coe_mem_spanIn_iff]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncCoordinatesStalk.isNoetherianRing_stalk_of_model {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] {S : Scheme.{u}}
    [IsIntegral S] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K) (x : S) : IsNoetherianRing (S.presheaf.stalk x) := by
  have := M.ft
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian M.s
  infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncCoordinatesStalk.regular_stalk_of_snc_coordinates (k : Type u) [CommRing k] [IsNoetherianRing k] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.SncCoordinatesRegularStalk k := by
  intro K _ _ S _ M π x C hS
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossings.isLocalRing_point M x
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncCoordinatesStalk.isNoetherianRing_stalk_of_model M x
  set e := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.stalkEquivPoint M x with he
  have : IsLocalRing (S.presheaf.stalk x) := IsLocalRing.of_surjective' e.symm.toRingHom e.symm.surjective
  let f : Fin C.r ⊕ Fin C.c → S.presheaf.stalk x := fun i => e.symm (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.maximalIdealGenerators C (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.boundaryEquation_mem C hS) i)
  have hspan : Ideal.span (Set.range f) = maximalIdeal (S.presheaf.stalk x) := by
    have h1 : Set.range f = e.symm '' Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.maximalIdealGenerators C (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.boundaryEquation_mem C hS)) := by
      rw [← Set.range_comp]; rfl
    rw [h1, ← Ideal.map_span e.symm, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncCoordinatesStalk.span_maximalIdealGenerators_eq_maximalIdeal C hS]
    exact IsLocalRing.map_ringEquiv_maximalIdeal e.symm
  have hdim : ringKrullDim (S.presheaf.stalk x) = ((C.r + C.c : ℕ) : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_ringEquiv e, C.dim]
  have hf : ∀ i, f i ∈ maximalIdeal (S.presheaf.stalk x) := fun i => by
    rw [← hspan]; exact Ideal.subset_span ⟨i, rfl⟩
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.isRegularLocalRing f hf hspan hdim, C.r + C.c, f ∘ finSumFinEquiv.symm, ?_, ?_, Fin.castAdd C.c,
    Fin.castAdd_injective _ _, ?_⟩
  · rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]; exact hspan
  · rw [hdim]
  · intro i
    simp only [Function.comp_apply, finSumFinEquiv_symm_apply_castAdd, f]
    have h2 : ∀ t, M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x).hom t) = ((e t : M.point x) : K) := fun t => rfl
    rw [h2, RingEquiv.apply_symm_apply]
    rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncCoordinatesStalk.RegularStalk

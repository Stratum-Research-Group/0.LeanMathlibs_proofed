import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.PatchDenominators
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open MvPolynomial Desingularization.SemistableReduction.BallPresentations Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.Functorial.StableCharts Desingularization.FunctorialResolution.JetTubes.CoefficientExtension Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes
open scoped Pointwise

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

namespace PatchAtlas

variable {D : S.PatchAtlas}

private theorem TY_ne' : S.tCoordinate ≠ 0 := by
  first
  | (rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact MvPolynomial.X_ne_zero _)
  | exact fun h => MvPolynomial.X_ne_zero (Sum.inr (Sum.inl ()) : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank)
      ((IsFractionRing.injective (MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) S.AmbientFunctionField) (h.trans (map_zero _).symm))

def productGenerator (D : S.PatchAtlas) (i : D.ChartIndex) : S.AmbientFunctionField := D.fittingGenerator i.1 i.2.1 * D.mixedGenerator i.1 i.2.2

theorem combination_mono {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField)} {T T' : Set S.AmbientFunctionField} {z : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField}
    (h : T ⊆ T') (hc : IsCombinationOf R T z) : IsCombinationOf R T' z := by
  obtain ⟨E, hE, y, d, hy, hd, rfl⟩ := hc
  exact ⟨E, hE, y, d, fun e => h (hy e), hd, rfl⟩

theorem selected_mem_right_factor (a : Fin D.numPatches) (e : Fin (D.numWeightedFittingGenerators a) ⊕ Fin (D.numFittingGenerators a)) : D.mixedGenerator a e ∈ D.mixedSet a := by
  cases e with
  | inl e => exact Or.inl ⟨e, rfl⟩
  | inr j => exact Or.inr (Set.mul_mem_mul (Set.mem_singleton _) ⟨j, rfl⟩)

theorem selected_ne_zero (hD : D.IsAdmissible) (a : Fin D.numPatches) (e : Fin (D.numWeightedFittingGenerators a) ⊕ Fin (D.numFittingGenerators a)) : D.mixedGenerator a e ≠ 0 := by
  cases e with
  | inl e => exact hD.weightedFittingGenerator_ne_zero a e
  | inr j => exact mul_ne_zero (pow_ne_zero _ TY_ne') (hD.fittingGenerator_ne_zero a j)

theorem productGenerator_ne_zero (hD : D.IsAdmissible) (i : D.ChartIndex) : D.productGenerator i ≠ 0 := mul_ne_zero (hD.fittingGenerator_ne_zero _ _) (selected_ne_zero hD _ _)

theorem productGenerator_mem (i : D.ChartIndex) : D.productGenerator i ∈ D.productSet i.1 := Set.mul_mem_mul ⟨_, rfl⟩ (selected_mem_right_factor _ _)

theorem unit_variable_mem (B : Subalgebra k S.AmbientFunctionField) :
    Desingularization.Functorial.StableCharts.ofPolynomial S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField (X Coordinate.firstTorus) ∈ coordinateRing S.jetData.rank (S.L + S.jetData.rank) B := by
  rw [← Desingularization.Functorial.StableCharts.toFunctionField_X B]; exact Desingularization.Functorial.StableCharts.toFunctionField_mem B _

theorem unit_variable_ne_zero : Desingularization.Functorial.StableCharts.ofPolynomial S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField (X Coordinate.firstTorus) ≠ 0 := fun h0 => by
  have := inv_unit_variable_mem (r := S.jetData.rank) (L := S.L + S.jetData.rank) (⊥ : Subalgebra k S.AmbientFunctionField)
  have h1 := Desingularization.Functorial.StableCharts.det_ne_zero (r := S.jetData.rank) (L := S.L + S.jetData.rank) S.AmbientFunctionField
  apply h1
  rw [show determinant S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField = Matrix.det (Matrix.of fun a b : Fin S.jetData.rank =>
    (X (Coordinate.linear a b) : MvPolynomial (Coordinate S.jetData.rank (S.L + S.jetData.rank)) S.AmbientFunctionField)) * X Coordinate.firstTorus * X Coordinate.secondTorus from rfl, map_mul, map_mul, h0]
  ring

theorem action_parameter_pow {α : S.AmbientFunctionField →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField}
    (hT : α S.tCoordinate = algebraMap S.AmbientFunctionField (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) S.tCoordinate *
      algebraMap (MvPolynomial (Coordinate S.jetData.rank (S.L + S.jetData.rank)) S.AmbientFunctionField) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (X Coordinate.firstTorus)) (n : ℕ) :
    α (S.tCoordinate ^ n) = Desingularization.Functorial.StableCharts.ofPolynomial S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField (X Coordinate.firstTorus) ^ n * algebraMap S.AmbientFunctionField _ (S.tCoordinate ^ n) := by
  rw [map_pow, hT, map_pow, mul_pow, mul_comm]

theorem action_right_factor {α : S.AmbientFunctionField →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField}
    (hT : α S.tCoordinate = algebraMap S.AmbientFunctionField (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) S.tCoordinate *
      algebraMap (MvPolynomial (Coordinate S.jetData.rank (S.L + S.jetData.rank)) S.AmbientFunctionField) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (X Coordinate.firstTorus))
    (hG : D.IsActionStable α) (a a' : Fin D.numPatches) :
    ∀ s ∈ D.mixedSet a', IsCombinationOf (localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (α (D.patchDenominator a'))) (D.mixedSet a) (α s) := by
  rintro s (hs | ⟨t, ht, j, hj, rfl⟩)
  · exact _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.combination_mono Set.subset_union_left (hG.right_factor_stable a a' s hs)
  · rw [Set.mem_singleton_iff] at ht
    subst ht
    have := combination_scale (hG.left_factor_stable a a' j hj) (Desingularization.Functorial.StableCharts.mem_away_of_mem _ _ (pow_mem (unit_variable_mem (D.blowupChart a)) S.M)) (S.tCoordinate ^ S.M) (T' := D.mixedSet a)
      (fun y hy => Or.inr (Set.mul_mem_mul (Set.mem_singleton _) hy))
    rw [map_mul, action_parameter_pow hT]
    exact this

theorem action_selected_cover {α : S.AmbientFunctionField →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField}
    (hT : α S.tCoordinate = algebraMap S.AmbientFunctionField (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) S.tCoordinate *
      algebraMap (MvPolynomial (Coordinate S.jetData.rank (S.L + S.jetData.rank)) S.AmbientFunctionField) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (X Coordinate.firstTorus))
    (hG : D.IsActionStable α) (a a' : Fin D.numPatches) (e : Fin (D.numWeightedFittingGenerators a) ⊕ Fin (D.numFittingGenerators a)) :
    ∃ dn : Fin (D.numWeightedFittingGenerators a') ⊕ Fin (D.numFittingGenerators a') → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField,
      (∀ e', dn e' ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (α (D.patchDenominator a'))) ∧
      algebraMap S.AmbientFunctionField _ (D.mixedGenerator a e) = ∑ e', dn e' * α (D.mixedGenerator a' e') := by
  cases e with
  | inl e0 =>
    obtain ⟨d, hd, he⟩ := hG.right_generators_cover a a' e0
    refine ⟨Sum.elim d 0, fun e' => ?_, ?_⟩
    · cases e' with
      | inl e' => exact hd e'
      | inr e' => exact zero_mem _
    · rw [Fintype.sum_sum_type]
      simp only [mixedGenerator, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      exact he
  | inr j0 =>
    obtain ⟨d, hd, he⟩ := hG.left_generators_cover a a' j0
    refine ⟨Sum.elim 0 (fun j => (Desingularization.Functorial.StableCharts.ofPolynomial S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField (X Coordinate.firstTorus))⁻¹ ^ S.M * d j), fun e' => ?_, ?_⟩
    · cases e' with
      | inl e' => exact zero_mem _
      | inr e' => exact mul_mem (Desingularization.Functorial.StableCharts.mem_away_of_mem _ _ (pow_mem (inv_unit_variable_mem _) _)) (hd e')
    · rw [Fintype.sum_sum_type]
      simp only [mixedGenerator, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
        map_mul, action_parameter_pow hT]
      rw [he, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have := unit_variable_ne_zero (S := S)
      rw [inv_pow]
      field_simp

theorem stable_second_level (hD : D.IsAdmissible) {ρ : LinearRepresentationData k S.jetData.rank (S.L + S.jetData.rank)} {α : S.AmbientFunctionField →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField}
    (hact : IsRationalAction ρ α)
    (hT : α S.tCoordinate = algebraMap S.AmbientFunctionField (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) S.tCoordinate *
      algebraMap (MvPolynomial (Coordinate S.jetData.rank (S.L + S.jetData.rank)) S.AmbientFunctionField) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (X Coordinate.firstTorus))
    (hG : D.IsActionStable α) :
    ∃ (Λ2 : Type) (_ : Fintype Λ2) (ci2 cj2 : Λ2 → Fin D.numPatches) (h2 : Λ2 → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField),
      IsNearOneChartSystem α D.blowupChart ci2 cj2 h2 ∧
      ∀ p, localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart (ci2 p)) (α (D.patchDenominator (cj2 p))) ≤ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart (ci2 p)) (h2 p) := by
  obtain ⟨hS1, hinv1⟩ := stable_first_level hD hact hT hG
  exact ⟨Fin D.numPatches × Fin D.numPatches, inferInstance, Prod.fst, Prod.snd, transitionRatio D α, hS1, fun p =>
    extRingAway_le (fun _ hx => Desingularization.Functorial.StableCharts.mem_away_of_mem _ _ hx) (hinv1 p)⟩

theorem stable_third_level (hD : D.IsAdmissible) {ρ : LinearRepresentationData k S.jetData.rank (S.L + S.jetData.rank)} {α : S.AmbientFunctionField →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField}
    (hact : IsRationalAction ρ α)
    (hT : α S.tCoordinate = algebraMap S.AmbientFunctionField (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) S.tCoordinate *
      algebraMap (MvPolynomial (Coordinate S.jetData.rank (S.L + S.jetData.rank)) S.AmbientFunctionField) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (X Coordinate.firstTorus))
    (hG : D.IsActionStable α) {Λ2 : Type} [Fintype Λ2] {ci2 cj2 : Λ2 → Fin D.numPatches}
    {h2 : Λ2 → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField} (hS2 : IsNearOneChartSystem α D.blowupChart ci2 cj2 h2)
    (hloc2 : ∀ p, localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart (ci2 p)) (α (D.patchDenominator (cj2 p))) ≤
      localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart (ci2 p)) (h2 p)) :
    ∃ (Λ3 : Type) (_ : Fintype Λ3) (ci3 cj3 : Λ3 → D.ChartIndex) (h3 : Λ3 → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField),
      IsNearOneChartSystem α D.secondBlowupChart ci3 cj3 h3 ∧
      ∀ q, localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart (ci3 q).1) (α (D.patchDenominator (cj3 q).1)) ≤ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.secondBlowupChart (ci3 q)) (h3 q) ∧
        (α (D.productGenerator (cj3 q)) * (algebraMap S.AmbientFunctionField (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (D.productGenerator (ci3 q)))⁻¹)⁻¹ ∈
          localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.secondBlowupChart (ci3 q)) (h3 q) := by
  obtain ⟨Λ3, hΛ3, ci3, cj3, par, h3, hS3, hpar, hex⟩ := blowup_chart_step hact hS2
    (fun a => fraction_subalgebra_mono (le_blowupChart _ _ _) (isFrac_baseChart a)) Sigma.fst D.productSet D.productGenerator productGenerator_mem (productGenerator_ne_zero hD)
    (by
      rintro p s ⟨j, hj, n, hn, rfl⟩
      rw [map_mul]
      exact _root_.Desingularization.FunctorialResolution.JetTubes.CoefficientExtension.combination_mono (hloc2 p) (combination_mul (hG.left_factor_stable _ _ j hj) (action_right_factor hT hG _ _ n hn)))
    (by
      rintro p ⟨a, j, e⟩ h
      obtain rfl : a = ci2 p := h
      obtain ⟨dj, hdj, hej⟩ := hG.left_generators_cover (ci2 p) (cj2 p) j
      obtain ⟨dn, hdn, hen⟩ := action_selected_cover hT hG (ci2 p) (cj2 p) e
      refine ⟨Fin (D.numFittingGenerators (cj2 p)) × (Fin (D.numWeightedFittingGenerators (cj2 p)) ⊕ Fin (D.numFittingGenerators (cj2 p))), inferInstance,
        fun x => ⟨cj2 p, x⟩, fun x => dj x.1 * dn x.2, fun _ => rfl, fun x => hloc2 p (mul_mem (hdj _) (hdn _)), ?_⟩
      show algebraMap S.AmbientFunctionField _ (D.fittingGenerator (ci2 p) j * D.mixedGenerator (ci2 p) e) =
        ∑ x : Fin (D.numFittingGenerators (cj2 p)) × (Fin (D.numWeightedFittingGenerators (cj2 p)) ⊕ Fin (D.numFittingGenerators (cj2 p))),
          dj x.1 * dn x.2 * α (D.fittingGenerator (cj2 p) x.1 * D.mixedGenerator (cj2 p) x.2)
      rw [map_mul, hej, hen, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
      rw [map_mul]; ring)
  refine ⟨Λ3, hΛ3, ci3, cj3, h3, hS3, fun q => ⟨?_, (hex q).2⟩⟩
  rw [(hpar q).1, (hpar q).2]
  exact (hloc2 (par q)).trans (hex q).1

end PatchAtlas

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes

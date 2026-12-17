import Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.HullsOfMonomials
import Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.IntersectionCentre
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers Desingularization.WeakFactorization.MonomialTowers.InvariantRounds Desingularization.SemistableReduction.BirationalAlgebra
open scoped Classical

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem presentation_snc {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R) : Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord P.coordinates := by
  exact P.snc

noncomputable def centerIndices {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R) (i : Fin P.coordinates.r) :
    Finset (Fin (P.coordinates.r + P.coordinates.c)) :=
  insert (Fin.castAdd P.coordinates.c i) ((Finset.univ.filter (fun j => j ∈ hullIndices P)).image (fun j => Fin.natAdd P.coordinates.r (P.unit j)))

theorem card_centerIndices {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R) (i : Fin P.coordinates.r) :
    (centerIndices P i).card = (Finset.univ.filter (fun j => j ∈ hullIndices P)).card + 1 := by
  unfold centerIndices
  rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective]
  · intro a b h
    apply P.unit_injective
    have := congrArg Fin.val h
    simp only [Fin.val_natAdd] at this
    exact Fin.ext (by omega)
  · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
    intro j _ h
    have := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    have := i.isLt
    omega

theorem image_centerIndices {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R) (i : Fin P.coordinates.r) :
    ((↑) : R → K) '' (Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.parameterCoords P.coordinates (presentation_snc P) '' (centerIndices P i : Set _)) =
      insert ((P.coordinates.e i : Kˣ) : K) ((fun j => P.coordinates.y (P.unit j)) '' hullIndices P) := by
  have hl : ∀ i, ((Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.parameterCoords P.coordinates (presentation_snc P) (Fin.castAdd P.coordinates.c i) : R) : K) = ((P.coordinates.e i : Kˣ) : K) := by
    intro i
    simp [Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.parameterCoords, Fin.append_left]
  have hr : ∀ l, ((Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.parameterCoords P.coordinates (presentation_snc P) (Fin.natAdd P.coordinates.r l) : R) : K) = P.coordinates.y l := by
    intro l
    simp [Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.parameterCoords, Fin.append_right]
  ext x
  simp only [centerIndices, Finset.coe_insert, Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and,
    Set.image_insert_eq, Set.image_image, Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred_eq, hl, hr]

end

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (F : Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.BirationalAlgebraFacts k)
variable {K : Type u} [Field K] [Algebra k K]
include F

theorem mul_mem_spanIn_image {R : Subalgebra k K} {S : Set K} {x : K} (y : K) (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn R S) :
    x * y ∈ _root_.Desingularization.LogRegularModels.spanIn R ((fun a => a * y) '' S) := by
  have h : LinearMap.mulRight R y x ∈ Submodule.map (LinearMap.mulRight R y) (Submodule.span R S) :=
    Submodule.mem_map_of_mem hx
  rw [← Submodule.span_image] at h
  have hf : (⇑(LinearMap.mulRight R y) : K → K) = fun a => a * y := by
    funext a
    simp
  rw [hf] at h
  exact h

theorem generic_point_krullDim_le (hGC : GenericPointCharacterization k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ} (h3 : ResidualPrincipalInput X π II ρ₀)
    {z : Subalgebra k K} (hz : z ∈ nonMonomialLocusGenericPoints X π II ρ₀) :
    ∃ Pz : LogMonomialPresentation π II z, Pz.coordinates.r = 1 ∧ ∀ [IsLocalRing z], ringKrullDim z ≤ ((1 + ρ₀ : ℕ) : WithBot ℕ∞) := by
  have hzX : z ∈ X := hz.1
  have hord : ¬ OrderAtLeast π II z (ρ₀ + 1) := hz.2.1.2
  unfold OrderAtLeast at hord
  push Not at hord
  obtain ⟨P, hP⟩ := hord
  have hG := (hGC K X π II ρ₀ h3).1 z hz P
  refine ⟨P, hG.1, ?_⟩
  intro _
  have hpt : IsPoint z := by
    obtain ⟨⟨hS, -⟩, -⟩ := h3
    obtain ⟨s, -, -, hs, hX⟩ := hS.is_variety.1
    rw [hX, Set.mem_iUnion₂] at hzX
    obtain ⟨A, hA, hzA⟩ := hzX
    exact ⟨A, hs A hA, hzA⟩
  rw [Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties.ringKrullDim_eq_latticeRank_add_numFreeParams
    F.dimension_formula P.coordinates hpt, hG.1]
  have hc : P.coordinates.c ≤ ρ₀ := by
    have hinj := Fintype.card_le_of_injective
      (fun t : Fin P.coordinates.c => (⟨(hG.2 t).choose, (hG.2 t).choose_spec.1⟩ :
        { j // _root_.Desingularization.LogRegularModels.spanIn z (monomial P.coordinates '' P.size j) = monomialHull π II z }))
      (by
        intro a b hab
        have h1 := (hG.2 a).choose_spec.2
        have h2 := (hG.2 b).choose_spec.2
        have h3 := congrArg Subtype.val hab
        simp only at h3
        rw [← h1, ← h2, h3])
    simp only [Fintype.card_fin] at hinj
    omega
  exact_mod_cast (by omega : 1 + P.coordinates.c ≤ 1 + ρ₀)

theorem generic_point_boundary_subset_nonUnits (hGC : GenericPointCharacterization k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ρ₀ : ℕ} (h3 : ResidualPrincipalInput X π II ρ₀)
    {z : Subalgebra k K} (hz : z ∈ nonMonomialLocusGenericPoints X π II ρ₀) : π z ⊆ _root_.Desingularization.LogRegularModels.nonUnits z := by
  have hzX : z ∈ X := hz.1
  obtain ⟨P⟩ : Nonempty (LogMonomialPresentation π II z) := h3.1.2.2.1 z hzX
  have hG := (hGC K X π II ρ₀ h3).1 z hz P
  obtain ⟨⟨hS, -⟩, -⟩ := h3
  obtain ⟨a₀, ha₀, hall, hrad⟩ := P.coordinates.bdry
  have hr1 : P.coordinates.r = 1 := hG.1
  have ha₀ne : a₀ ≠ 0 := by
    rintro rfl
    obtain ⟨n, hn⟩ := hall (fun _ => 1) ((P.snc _).2 (fun _ => zero_le_one))
    have h0 := ((P.snc _).1 hn) ⟨0, by omega⟩
    simp at h0
  set f0 : K := ((∏ i, P.coordinates.e i ^ a₀ i : Kˣ) : K) with hf0def
  have hf0 : f0 ∈ _root_.Desingularization.LogRegularModels.nonUnits z := by
    rw [P.coordinates.maxl]
    exact Submodule.subset_span (Or.inl ⟨a₀, ha₀, ha₀ne, rfl⟩)
  intro x hx
  have hxz : x ∈ z := by
    obtain ⟨s, -, -, hs, hX⟩ := hS.is_variety.1
    have hzX' := hzX
    rw [hX, Set.mem_iUnion₂] at hzX'
    obtain ⟨A, hA, hzA⟩ := hzX'
    have hspec : _root_.Desingularization.LogRegularModels.spec A ⊆ X := by
      rw [hX]
      exact Set.subset_iUnion₂ (s := fun A (_ : A ∈ s) => _root_.Desingularization.LogRegularModels.spec A) A hA
    obtain ⟨S, -, hSA, -, hJ⟩ := hS.is_ideal A (hs A hA) hspec
    have hAz : A ≤ z := by
      obtain ⟨p, -, hp⟩ := hzA
      rw [hp]
      exact Desingularization.SemistableReduction.BallFamilies.ZeroLocusPoints.le_localizationAt A p
    rw [hJ z hzA] at hx
    have hSz : S ⊆ z := fun t ht => hAz (hSA ht)
    change x ∈ (Submodule.span z S : Set K) at hx
    rw [SetLike.mem_coe] at hx
    induction hx using Submodule.span_induction with
    | mem t ht => exact hSz ht
    | zero => exact z.zero_mem
    | add a b _ _ ha hb => exact z.add_mem ha hb
    | smul a b _ hb =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      exact z.mul_mem a.2 hb
  refine ⟨hxz, ?_⟩
  rintro ⟨-, hx0, hxinv⟩
  have hxr : x ∈ _root_.Desingularization.LogRegularModels.radical z (π z) := ⟨hxz, 1, by rw [pow_one]; exact Submodule.subset_span hx⟩
  rw [hrad] at hxr
  obtain ⟨-, n, hn⟩ := hxr
  change x ^ n ∈ (Submodule.span z {f0} : Set K) at hn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hn
  obtain ⟨c, hc⟩ := hn
  have hxn : (c : K) * f0 = x ^ n := by
    rw [← hc, Subalgebra.smul_def, smul_eq_mul]
  have hf0ne : f0 ≠ 0 := Units.ne_zero _
  have hc0 : (c : K) ≠ 0 := left_ne_zero_of_mul (hxn ▸ pow_ne_zero n hx0)
  apply hf0.2
  refine ⟨hf0.1, hf0ne, ?_⟩
  have hinv : f0⁻¹ = (c : K) * (x⁻¹) ^ n := by
    rw [inv_pow, ← hxn, mul_inv, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
  rw [hinv]
  exact z.mul_mem c.2 (z.pow_mem hxinv n)

end Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup

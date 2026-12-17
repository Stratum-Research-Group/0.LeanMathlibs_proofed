import Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup.LocalMonomialChart.UnimodularityUnderEquivalence
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.WeakFactorization Desingularization.WeakFactorization

universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]
  {X : _root_.Desingularization.LogRegularModels.Model k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {m : ℕ} {ξ : Fin m → Subalgebra k K} {KK : _root_.Desingularization.LogRegularModels.IdealSheaf k K}

noncomputable def componentWeight (ξ : Fin m → Subalgebra k K) (w : Fin m → ℤ) (ζ : Subalgebra k K) : ℚ := by
  classical exact ∑ i, if ξ i = ζ then (w i : ℚ) else 0

theorem componentWeight_apply (hinj : Function.Injective ξ) (w : Fin m → ℤ) (i : Fin m) : componentWeight ξ w (ξ i) = w i := by
  classical
  simp only [componentWeight]
  rw [Finset.sum_eq_single i (fun j _ hj => if_neg (hinj.ne hj)) (fun h => absurd (Finset.mem_univ i) h)]
  exact if_pos rfl

private lemma mem_components_pullback_iff (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {η ζ : Subalgebra k K} :
    ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components X (_root_.Desingularization.LogRegularModels.pullback X D) η ↔
      ζ ∈ X ∧ η ≤ ζ ∧ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent D ζ := by
  show (ζ ∈ X ∧ η ≤ ζ ∧ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsBoundaryComponent (_root_.Desingularization.LogRegularModels.pullback X D) ζ) ↔ _
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (isComponent_congr (pullback_eq_of_snc hX h1)).1 h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (isComponent_congr (pullback_eq_of_snc hX h1)).2 h3⟩

theorem mem_components_iff (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {η : Subalgebra k K} (i : Fin m) :
    ξ i ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components X (_root_.Desingularization.LogRegularModels.pullback X D) η ↔ i ∈ componentIndices ξ η := by
  obtain ⟨-, hmem, -⟩ := hX.components
  rw [mem_components_pullback_iff hX, mem_componentIndices]
  exact ⟨fun h => h.2.1, fun h => ⟨(hmem i).1, h, (hmem i).2⟩⟩

theorem exists_index_of_mem_components (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {η : Subalgebra k K} :
    ∀ ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components X (_root_.Desingularization.LogRegularModels.pullback X D) η, ∃ i, ξ i = ζ := by
  intro ζ hζ
  obtain ⟨-, -, hall⟩ := hX.components
  obtain ⟨h1, -, h3⟩ := (mem_components_pullback_iff hX).1 hζ
  exact hall ζ h1 h3

theorem components_eq_image (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {η : Subalgebra k K} :
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components X (_root_.Desingularization.LogRegularModels.pullback X D) η = ξ '' (componentIndices ξ η : Set (Fin m)) := by
  ext ζ
  constructor
  · intro hζ
    obtain ⟨i, rfl⟩ := exists_index_of_mem_components hX ζ hζ
    exact ⟨i, Finset.mem_coe.2 ((mem_components_iff hX i).1 hζ), rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact (mem_components_iff hX i).2 (Finset.mem_coe.1 hi)

theorem weightedOrder_eq_intPairing (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {η : Subalgebra k K} (w : Fin m → ℤ) (x : K) :
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.weightedOrderSum X (_root_.Desingularization.LogRegularModels.pullback X D) η (fun ζ => componentWeight ξ w ζ.1) x = ((intPairing (exponentVector D ξ (componentIndices ξ η) x) w : ℤ) : ℚ) := by
  obtain ⟨hinj, hmem, -⟩ := hX.components
  have h1 : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.weightedOrderSum X (_root_.Desingularization.LogRegularModels.pullback X D) η (fun ζ => componentWeight ξ w ζ.1) x
      = ∑ᶠ (ζ) (_ : ζ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components X (_root_.Desingularization.LogRegularModels.pullback X D) η),
          componentWeight ξ w ζ * (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ x : ℚ) := by
    unfold Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.weightedOrderSum
    exact finsum_set_coe_eq_finsum_mem (f := fun ζ => componentWeight ξ w ζ * (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord (_root_.Desingularization.LogRegularModels.pullback X D) ζ x : ℚ)) _
  have hsub : ∑ l ∈ componentIndices ξ η, ((exponentVector D ξ (componentIndices ξ η) x l * w l : ℤ) : ℚ)
      = ∑ l, ((exponentVector D ξ (componentIndices ξ η) x l * w l : ℤ) : ℚ) :=
    Finset.sum_subset (Finset.subset_univ _) (fun l _ hl => by
      rw [(exponentVector_supportedIn : SupportedIn (componentIndices ξ η) (exponentVector D ξ (componentIndices ξ η) x)) l hl]
      simp)
  rw [h1, components_eq_image hX, finsum_mem_image (fun a _ b _ h => hinj h), finsum_mem_coe_finset, intPairing, Int.cast_sum, ← hsub]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [componentWeight_apply hinj, order_congr (pullback_eq_of_snc hX (hmem i).1), exponentVector_of_mem hi]
  push_cast
  ring

private lemma mem_vertexMonoid_of_nonneg (S : Finset (Fin m)) (Γ : Finset (Fin m → ℤ)) (g : Fin m → ℤ) (c : Fin m → ℤ)
    (hc : SupportedIn S c) (hnn : ∀ i ∈ S, 0 ≤ c i) : c ∈ vertexMonoid S Γ g := by
  unfold vertexMonoid
  simp only [Set.mem_ofPred_eq]
  refine ⟨1, one_pos, ?_⟩
  rw [one_smul, eq_sum_single_of_supportedIn S c hc]
  refine AddSubmonoid.sum_mem _ fun i hi => ?_
  have h : c i • (Pi.single i 1 : Fin m → ℤ) = (c i).toNat • (Pi.single i 1 : Fin m → ℤ) := by
    conv_lhs => rw [← Int.toNat_of_nonneg (hnn i hi)]
    exact natCast_zsmul _ _
  rw [h]
  have hmem : (Pi.single i 1 : Fin m → ℤ) ∈ AddSubmonoid.closure ((unitVectors S : Set (Fin m → ℤ)) ∪ (fun γ => γ - g) '' (Γ : Set (Fin m → ℤ))) :=
    AddSubmonoid.subset_closure (Or.inl (Finset.mem_coe.2 (Finset.mem_image_of_mem (fun j => (Pi.single j 1 : Fin m → ℤ)) hi)))
  exact nsmul_mem hmem _

theorem exists_isUnimodularVertex_of_card_le_one (hX : _root_.Desingularization.WeakFactorization.ToroidalFans.SncSimplicial X D ξ) {R : Subalgebra k K} (hR : R ∈ X) {g : Fin m → ℤ}
    (hg : g ∈ newtonExponents X D ξ KK (componentIndices ξ R)) (hp : IsPointedAt (componentIndices ξ R) (newtonExponents X D ξ KK (componentIndices ξ R)) g)
    (hcard : (componentIndices ξ R).card ≤ 1) :
    ∃ r u : Fin m → Fin m → ℤ, IsUnimodularVertex (componentIndices ξ R) (newtonExponents X D ξ KK (componentIndices ξ R)) g r u := by
  refine ⟨fun i => Pi.single i 1, fun i => Pi.single i 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    exact Pi.single_eq_of_ne (by rintro rfl; exact hj hi) 1
  · intro i hi j hj
    exact Pi.single_eq_of_ne (by rintro rfl; exact hj hi) 1
  · intro i hi j hj
    obtain rfl := Finset.card_le_one.1 hcard i hi j hj
    simp [intPairing_single]
  · intro y hy
    simp only [intPairing_single]
    exact eq_sum_single_of_supportedIn _ y hy
  · intro c hc
    simp only [intPairing_single]
    constructor
    · intro hmem i hi
      by_contra hneg
      push Not at hneg
      have hsupp : SupportedIn (componentIndices ξ R) (-c) := fun j hj => by simp [hc j hj]
      have hnn : ∀ j ∈ componentIndices ξ R, 0 ≤ (-c) j := by
        intro j hj
        obtain rfl := Finset.card_le_one.1 hcard i hi j hj
        simp only [Pi.neg_apply]
        omega
      have h0 := congrFun (hp c hmem (mem_vertexMonoid_of_nonneg _ _ _ _ hsupp hnn)) i
      simp only [Pi.zero_apply] at h0
      omega
    · exact fun hnn => mem_vertexMonoid_of_nonneg _ _ _ c hc hnn

end
end Desingularization.WeakFactorization.MonomialFans.NormalizedBlowup

import Desingularization.FunctorialResolution.JetTubes.CoefficientExtension.CombinationSteps
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.Defs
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

namespace CoefficientExtension

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r L : ℕ}

private theorem ofPolynomial_det_mem (A : Subalgebra k K) {n : Type} [Fintype n] [DecidableEq n] (e : n → n → Coordinate r L) :
    algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)
      (Matrix.of fun a b => (X (e a b) : MvPolynomial (Coordinate r L) K)).det ∈ coordinateRing r L A := by
  rw [RingHom.map_det, Matrix.det_apply]
  refine Subalgebra.sum_mem _ fun σ _ => ?_
  rw [Units.smul_def]
  refine Subalgebra.zsmul_mem _ (Subalgebra.prod_mem _ fun i _ => ?_) _
  unfold coordinateRing
  exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨e (σ i) i, rfl⟩))

private theorem inv_mem_of_mul_mem {F : Type u} [Field F] [Algebra k F] {R : Subalgebra k F} {a b c : F}
    (h0 : a * b * c ≠ 0) (hinv : (a * b * c)⁻¹ ∈ R) (ha : a ∈ R) (hc : c ∈ R) : b⁻¹ ∈ R := by
  have ha0 : a ≠ 0 := fun h => h0 (by rw [h, zero_mul, zero_mul])
  have hc0 : c ≠ 0 := fun h => h0 (by rw [h, mul_zero])
  have e : b⁻¹ = (a * b * c)⁻¹ * (a * c) := by
    rw [mul_inv, mul_inv]
    field_simp
  rw [e]
  exact Subalgebra.mul_mem _ hinv (Subalgebra.mul_mem _ ha hc)

theorem inv_unit_variable_mem (A : Subalgebra k K) : (Desingularization.Functorial.StableCharts.ofPolynomial r L K (X Coordinate.firstTorus))⁻¹ ∈ coordinateRing r L A := by
  have hD := Desingularization.Functorial.StableCharts.det_ne_zero (r := r) (L := L) K
  have hDinv : ((algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)) (determinant r L K))⁻¹ ∈ coordinateRing r L A := by
    unfold coordinateRing
    exact Algebra.subset_adjoin (Or.inr rfl)
  have hS : algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (X Coordinate.secondTorus) ∈ coordinateRing r L A := by
    unfold coordinateRing
    exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨_, rfl⟩))
  unfold Desingularization.Functorial.StableCharts.ofPolynomial at hD ⊢
  unfold determinant at hD hDinv
  rw [map_mul, map_mul] at hD hDinv
  exact inv_mem_of_mul_mem hD hDinv (ofPolynomial_det_mem A _) hS

theorem combination_mul {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)} {T₁ T₂ : Set K} {z₁ z₂ : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (h₁ : IsCombinationOf R T₁ z₁)
    (h₂ : IsCombinationOf R T₂ z₂) : IsCombinationOf R (T₁ * T₂) (z₁ * z₂) := by
  obtain ⟨E₁, _, y₁, d₁, hy₁, hd₁, rfl⟩ := h₁
  obtain ⟨E₂, _, y₂, d₂, hy₂, hd₂, rfl⟩ := h₂
  refine ⟨E₁ × E₂, inferInstance, fun p => y₁ p.1 * y₂ p.2, fun p => d₁ p.1 * d₂ p.2,
    fun p => Set.mul_mem_mul (hy₁ _) (hy₂ _), fun p => Subalgebra.mul_mem _ (hd₁ _) (hd₂ _), ?_⟩
  rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => ?_
  rw [map_mul]
  ring

theorem combination_scale {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)} {T T' : Set K} {z c : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K} (h : IsCombinationOf R T z) (hc : c ∈ R)
    (t : K) (hT : ∀ y ∈ T, t * y ∈ T') : IsCombinationOf R T' (c * algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) t * z) := by
  obtain ⟨E, _, y, d, hy, hd, rfl⟩ := h
  refine ⟨E, inferInstance, fun e => t * y e, fun e => c * d e, fun e => hT _ (hy e),
    fun e => Subalgebra.mul_mem _ hc (hd e), ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_mul]
  ring

theorem exists_pow_mul_mem_of_mem_away (B : Subalgebra k K) {f x : K} (hf : f ∈ B) (hx : x ∈ Desingularization.SemistableReduction.BirationalAlgebra.away B f) :
    ∃ n, ∀ m, n ≤ m → f ^ m * x ∈ B := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.away at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with hy | hy
    · exact ⟨0, fun m _ => Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hf m) hy⟩
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      refine ⟨1, fun m hm => ?_⟩
      by_cases h0 : f = 0
      · rw [h0, inv_zero, mul_zero]
        exact Subalgebra.zero_mem _
      · have e := pow_sub₀ f h0 hm
        rw [pow_one] at e
        rw [← e]
        exact Subalgebra.pow_mem _ hf _
  | algebraMap c =>
    exact ⟨0, fun m _ => Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hf m) (Subalgebra.algebraMap_mem _ c)⟩
  | add y z _ _ hy hz =>
    obtain ⟨n₁, h₁⟩ := hy
    obtain ⟨n₂, h₂⟩ := hz
    refine ⟨max n₁ n₂, fun m hm => ?_⟩
    rw [mul_add]
    exact Subalgebra.add_mem _ (h₁ m (le_of_max_le_left hm)) (h₂ m (le_of_max_le_right hm))
  | mul y z _ _ hy hz =>
    obtain ⟨n₁, h₁⟩ := hy
    obtain ⟨n₂, h₂⟩ := hz
    refine ⟨n₁ + n₂, fun m hm => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    have e : f ^ (n₁ + n₂ + j) * (y * z) = (f ^ (n₁ + j) * y) * (f ^ n₂ * z) := by ring
    rw [e]
    exact Subalgebra.mul_mem _ (h₁ _ (Nat.le_add_right _ _)) (h₂ _ le_rfl)

end CoefficientExtension

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

private theorem algebraMap_mem_baseAlgebra (p : MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) :
    algebraMap (MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) S.AmbientFunctionField p ∈ S.baseAlgebra := by
  have h : (Algebra.adjoin k (Set.range (MvPolynomial.X : _ → MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k))).map
      (IsScalarTower.toAlgHom k (MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) S.AmbientFunctionField) ≤ S.baseAlgebra := by
    rw [AlgHom.map_adjoin]
    unfold JetSetup.baseAlgebra
    apply Algebra.adjoin_mono
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact Or.inl ⟨i, rfl⟩
  apply h
  rw [MvPolynomial.adjoin_range_X]
  exact ⟨p, Algebra.mem_top, rfl⟩

private theorem subalgebra_le_away {F : Type u} [Field F] [Algebra k F] (B : Subalgebra k F) (f : F) :
    B ≤ Desingularization.SemistableReduction.BirationalAlgebra.away B f := fun x hx => by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.away
  exact Algebra.subset_adjoin (Or.inl hx)

private theorem inv_mem_away_self {F : Type u} [Field F] [Algebra k F] (B : Subalgebra k F) (f : F) :
    f⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away B f := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.away
  exact Algebra.subset_adjoin (Or.inr rfl)

theorem isFrac_ambient : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField S.baseAlgebra := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField
  intro x
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) x
  exact ⟨_, algebraMap_mem_baseAlgebra p, _, algebraMap_mem_baseAlgebra q,
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq, rfl⟩

namespace PatchAtlas

variable (D : S.PatchAtlas)

open Classical in
def denominatorExponent (a : Fin D.numPatches) : ℕ := if h : ∃ N, D.firstDenominator a ^ N * D.secondDenominator a ∈ S.normalizedBaseAlgebra then h.choose else 0

def patchDenominator (a : Fin D.numPatches) : S.AmbientFunctionField := D.firstDenominator a ^ (D.denominatorExponent a + 1) * D.secondDenominator a

structure IsActionStable (α : S.AmbientFunctionField →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) : Prop where
  ambient_stable : ∀ f ∈ S.baseAlgebra, α f ∈ coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.baseAlgebra
  partition_of_unity : ∀ a, ∃ c : Fin D.numPatches → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField, (∀ a', c a' ∈ coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a)) ∧
    ∑ a', c a' * α (D.patchDenominator a') = 1
  center_stable : ∀ a a', ∀ s ∈ D.centerSet a', IsCombinationOf (localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.patchRing a) (α (D.patchDenominator a'))) (D.centerSet a) (α s)
  left_factor_stable : ∀ a a', ∀ s ∈ D.fittingSet a', IsCombinationOf (localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (α (D.patchDenominator a'))) (D.fittingSet a) (α s)
  left_generators_cover : ∀ a a' (j : Fin (D.numFittingGenerators a)), ∃ d : Fin (D.numFittingGenerators a') → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField,
    (∀ j', d j' ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (α (D.patchDenominator a'))) ∧
    algebraMap S.AmbientFunctionField (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (D.fittingGenerator a j) = ∑ j', d j' * α (D.fittingGenerator a' j')
  right_factor_stable : ∀ a a', ∀ s ∈ D.weightedFittingSet a', IsCombinationOf (localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (α (D.patchDenominator a'))) (D.weightedFittingSet a) (α s)
  right_generators_cover : ∀ a a' (e : Fin (D.numWeightedFittingGenerators a)), ∃ d : Fin (D.numWeightedFittingGenerators a') → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField,
    (∀ e', d e' ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (α (D.patchDenominator a'))) ∧
    algebraMap S.AmbientFunctionField (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (D.weightedFittingGenerator a e) = ∑ e', d e' * α (D.weightedFittingGenerator a' e')

variable {D}

theorem base_le_baseChart (a : Fin D.numPatches) : S.normalizedBaseAlgebra ≤ D.patchRing a := by
  unfold JetSetup.PatchAtlas.patchRing
  exact (subalgebra_le_away _ _).trans (subalgebra_le_away _ _)

theorem denominatorExponent_spec (hD : D.IsAdmissible) (a : Fin D.numPatches) : D.firstDenominator a ^ D.denominatorExponent a * D.secondDenominator a ∈ S.normalizedBaseAlgebra := by
  have hex : ∃ N, D.firstDenominator a ^ N * D.secondDenominator a ∈ S.normalizedBaseAlgebra := by
    obtain ⟨n, hn⟩ := CoefficientExtension.exists_pow_mul_mem_of_mem_away _ (hD.firstDenominator_mem a)
      (hD.secondDenominator_mem a)
    exact ⟨n, hn n le_rfl⟩
  unfold JetSetup.PatchAtlas.denominatorExponent
  rw [dif_pos hex]
  exact hex.choose_spec

theorem patchDenominator_mem_base (hD : D.IsAdmissible) (a : Fin D.numPatches) : D.patchDenominator a ∈ S.normalizedBaseAlgebra := by
  unfold JetSetup.PatchAtlas.patchDenominator
  rw [pow_succ', mul_assoc]
  exact Subalgebra.mul_mem _ (hD.firstDenominator_mem a) (denominatorExponent_spec hD a)

theorem patchDenominator_ne_zero (hD : D.IsAdmissible) (a : Fin D.numPatches) : D.patchDenominator a ≠ 0 := by
  unfold JetSetup.PatchAtlas.patchDenominator
  exact mul_ne_zero (pow_ne_zero _ (hD.firstDenominator_ne_zero a)) (hD.secondDenominator_ne_zero a)

theorem patchDenominator_inv_mem_baseChart (a : Fin D.numPatches) : (D.patchDenominator a)⁻¹ ∈ D.patchRing a := by
  unfold JetSetup.PatchAtlas.patchDenominator JetSetup.PatchAtlas.patchRing
  rw [mul_inv, ← inv_pow]
  exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (subalgebra_le_away _ _ (inv_mem_away_self _ _)) _)
    (inv_mem_away_self _ _)

theorem map_baseChart_le (hD : D.IsAdmissible) (α : S.AmbientFunctionField →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField))
    (hN : ∀ x ∈ S.normalizedBaseAlgebra, α x ∈ R) (a : Fin D.numPatches) (hp : (α (D.patchDenominator a))⁻¹ ∈ R) : ∀ x ∈ D.patchRing a, α x ∈ R := by
  have h1 : α (D.firstDenominator a)⁻¹ ∈ R := by
    have e : (D.firstDenominator a)⁻¹ = (D.patchDenominator a)⁻¹ *
        (D.firstDenominator a ^ D.denominatorExponent a * D.secondDenominator a) := by
      unfold JetSetup.PatchAtlas.patchDenominator
      have h1 := hD.firstDenominator_ne_zero a
      have h2 := hD.secondDenominator_ne_zero a
      rw [mul_inv, pow_succ, mul_inv]
      field_simp
    rw [e, map_mul, map_inv₀]
    exact Subalgebra.mul_mem _ hp (hN _ (denominatorExponent_spec hD a))
  have h2 : α (D.secondDenominator a)⁻¹ ∈ R := by
    have e : (D.secondDenominator a)⁻¹ = (D.patchDenominator a)⁻¹ * D.firstDenominator a ^ (D.denominatorExponent a + 1) := by
      unfold JetSetup.PatchAtlas.patchDenominator
      have h1 := hD.firstDenominator_ne_zero a
      have h2 := hD.secondDenominator_ne_zero a
      rw [mul_inv]
      field_simp
    rw [e, map_mul, map_inv₀, map_pow]
    exact Subalgebra.mul_mem _ hp (Subalgebra.pow_mem _ (hN _ (hD.firstDenominator_mem a)) _)
  have hle : D.patchRing a ≤ R.comap α := by
    unfold JetSetup.PatchAtlas.patchRing Desingularization.SemistableReduction.BirationalAlgebra.away
    refine Algebra.adjoin_le (Set.union_subset (Algebra.adjoin_le (Set.union_subset (fun x hx => hN x hx) ?_)) ?_)
    · rintro _ rfl
      exact h1
    · rintro _ rfl
      exact h2
  exact fun x hx => hle hx

theorem isFrac_baseChart (a : Fin D.numPatches) : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField (D.patchRing a) := by
  exact CoefficientExtension.fraction_subalgebra_mono
    ((CoefficientExtension.le_normalize _).trans (base_le_baseChart a)) isFrac_ambient

theorem action_base {α : S.AmbientFunctionField →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField} (hG : D.IsActionStable α) :
    ∀ f ∈ S.normalizedBaseAlgebra, α f ∈ coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.normalizedBaseAlgebra := by
  have hF : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField S.normalizedBaseAlgebra :=
    CoefficientExtension.fraction_subalgebra_mono (CoefficientExtension.le_normalize _) isFrac_ambient
  have hN : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal S.normalizedBaseAlgebra :=
    CoefficientExtension.normal_normalize _
  have hR : ∀ z, IsIntegral (coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.normalizedBaseAlgebra) z →
      z ∈ coordinateRing S.jetData.rank (S.L + S.jetData.rank) S.normalizedBaseAlgebra := by
    intro z hz
    rw [← CoefficientExtension.localizedExtension_one] at hz ⊢
    exact CoefficientExtension.mem_localizedExtension_of_isIntegral _ hN hF (Subalgebra.one_mem _) hz
  exact CoefficientExtension.map_normalize_mem α S.baseAlgebra _ hR
    (fun x hx => CoefficientExtension.extRing_mono (CoefficientExtension.le_normalize _) (hG.ambient_stable x hx))

def transitionRatio (D : S.PatchAtlas) (α : S.AmbientFunctionField →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (w : Fin D.numPatches × Fin D.numPatches) :
    _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField :=
  α (D.patchDenominator w.2) * (algebraMap S.AmbientFunctionField (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (D.patchDenominator w.1))⁻¹

private theorem patchRing_le_blowupChart (a : Fin D.numPatches) : D.patchRing a ≤ D.blowupChart a := by
  unfold JetSetup.PatchAtlas.blowupChart
  exact CoefficientExtension.le_blowupChart _ _ _

theorem action_blowupChart (hD : D.IsAdmissible) {α : S.AmbientFunctionField →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField}
    (hT : α S.tCoordinate = algebraMap S.AmbientFunctionField (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) S.tCoordinate *
      algebraMap (MvPolynomial (Coordinate S.jetData.rank (S.L + S.jetData.rank)) S.AmbientFunctionField) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (X Coordinate.firstTorus))
    (hG : D.IsActionStable α) (a a' : Fin D.numPatches) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField))
    (hR : ∀ z, IsIntegral R z → z ∈ R) (hDR : coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) ≤ R) (hp : (α (D.patchDenominator a'))⁻¹ ∈ R) :
    ∀ f ∈ D.blowupChart a', α f ∈ R := by
  have hNR : ∀ x ∈ S.normalizedBaseAlgebra, α x ∈ R := fun x hx =>
    hDR (CoefficientExtension.extRing_mono ((base_le_baseChart a).trans (patchRing_le_blowupChart a)) (action_base hG x hx))
  have hP := map_baseChart_le hD α R hNR a' hp
  have hlcr : localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.patchRing a) (α (D.patchDenominator a')) ≤ R := by
    unfold localizedCoordinateRing
    refine Algebra.adjoin_le (Set.union_subset (fun x hx => hDR (CoefficientExtension.extRing_mono (patchRing_le_blowupChart a) hx)) ?_)
    rintro _ rfl
    exact hp
  have hX : (algebraMap (MvPolynomial (Coordinate S.jetData.rank (S.L + S.jetData.rank)) S.AmbientFunctionField) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (X Coordinate.firstTorus))⁻¹ ∈ R :=
    hDR (CoefficientExtension.inv_unit_variable_mem _)
  unfold JetSetup.PatchAtlas.blowupChart Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart
  refine CoefficientExtension.map_normalize_mem α _ R hR ?_
  intro x hx
  refine (Algebra.adjoin_le ?_ : _ ≤ R.comap α) hx
  refine Set.union_subset (fun y hy => hP y hy) ?_
  rintro _ ⟨s, hs, rfl⟩
  show α (s / S.tCoordinate ^ S.innerBound) ∈ R
  have hm := CoefficientExtension.combination_mul_inv_mem hlcr (hG.center_stable a a' s hs) (g := S.tCoordinate ^ S.innerBound)
    (fun y hy => hDR (CoefficientExtension.algebraMap_mem_extRing _ (CoefficientExtension.div_mem_blowupChart _ _ _ hy)))
  have e : α (s / S.tCoordinate ^ S.innerBound) = α s * (algebraMap S.AmbientFunctionField (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (S.tCoordinate ^ S.innerBound))⁻¹ *
      ((algebraMap (MvPolynomial (Coordinate S.jetData.rank (S.L + S.jetData.rank)) S.AmbientFunctionField) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (X Coordinate.firstTorus))⁻¹) ^ S.innerBound := by
    rw [map_div₀, map_pow, hT, map_pow]
    ring
  rw [e]
  exact Subalgebra.mul_mem _ hm (Subalgebra.pow_mem _ hX _)

theorem stable_first_level (hD : D.IsAdmissible) {ρ : LinearRepresentationData k S.jetData.rank (S.L + S.jetData.rank)} {α : S.AmbientFunctionField →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField}
    (hact : IsRationalAction ρ α)
    (hT : α S.tCoordinate = algebraMap S.AmbientFunctionField (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) S.tCoordinate *
      algebraMap (MvPolynomial (Coordinate S.jetData.rank (S.L + S.jetData.rank)) S.AmbientFunctionField) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (X Coordinate.firstTorus))
    (hG : D.IsActionStable α) :
    IsNearOneChartSystem α D.blowupChart Prod.fst Prod.snd (transitionRatio D α) ∧
      ∀ w, (α (D.patchDenominator w.2))⁻¹ ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart w.1) (transitionRatio D α w) := by
  have hpd0 : ∀ a, D.patchDenominator a ≠ 0 := fun a => patchDenominator_ne_zero hD a
  have hmap0 : ∀ a, algebraMap S.AmbientFunctionField (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (D.patchDenominator a) ≠ 0 :=
    fun a => (map_ne_zero _).mpr (hpd0 a)
  have hbase : ∀ a, S.normalizedBaseAlgebra ≤ D.blowupChart a := fun a => (base_le_baseChart a).trans (patchRing_le_blowupChart a)
  have hinvB : ∀ a, (algebraMap S.AmbientFunctionField (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (D.patchDenominator a))⁻¹ ∈
      coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) := fun a => by
    rw [← map_inv₀]
    exact CoefficientExtension.algebraMap_mem_extRing _ (patchRing_le_blowupChart a (patchDenominator_inv_mem_baseChart a))
  have htr : ∀ w, transitionRatio D α w ∈ coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart w.1) := fun w => by
    unfold transitionRatio
    exact Subalgebra.mul_mem _ (CoefficientExtension.extRing_mono (hbase w.1)
      (action_base hG _ (patchDenominator_mem_base hD w.2))) (hinvB w.1)
  have hinv : ∀ w, (α (D.patchDenominator w.2))⁻¹ ∈
      localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart w.1) (transitionRatio D α w) := fun w => by
    have e : (α (D.patchDenominator w.2))⁻¹ = (transitionRatio D α w)⁻¹ *
        (algebraMap S.AmbientFunctionField (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (D.patchDenominator w.1))⁻¹ := by
      unfold transitionRatio
      rw [mul_inv, inv_inv, mul_assoc, mul_inv_cancel₀ (hmap0 w.1), mul_one]
    rw [e]
    unfold localizedCoordinateRing
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inr rfl)) (Algebra.subset_adjoin (Or.inl (hinvB w.1)))
  have hFbc : ∀ a, Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField (D.blowupChart a) :=
    fun a => CoefficientExtension.fraction_subalgebra_mono (patchRing_le_blowupChart a) (isFrac_baseChart a)
  have hNbc : ∀ a, Desingularization.SemistableReduction.BirationalAlgebra.IsNormal (D.blowupChart a) := fun a => by
    unfold JetSetup.PatchAtlas.blowupChart Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart
    exact CoefficientExtension.normal_normalize _
  refine ⟨⟨⟨htr, ?_, ?_⟩, ?_, ?_⟩, hinv⟩
  · intro i
    obtain ⟨c, hc, hsum⟩ := hG.partition_of_unity i
    refine ⟨fun w => c w.2 * algebraMap S.AmbientFunctionField (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (D.patchDenominator i),
      fun w => Subalgebra.mul_mem _ (hc _) (CoefficientExtension.algebraMap_mem_extRing _ (hbase i (patchDenominator_mem_base hD i))), ?_⟩
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · rw [← hsum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [if_pos rfl]
      unfold transitionRatio
      have hB := hmap0 i
      field_simp
    · intro b _ hb
      exact Finset.sum_eq_zero fun y _ => if_neg hb
    · intro h
      exact absurd (Finset.mem_univ i) h
  · intro w f hf
    exact action_blowupChart hD hT hG w.1 w.2 _
      (fun z hz => CoefficientExtension.mem_localizedExtension_of_isIntegral _ (hNbc _) (hFbc _) (htr w) hz)
      (CoefficientExtension.extRing_le_extRingAway le_rfl _) (hinv w) f hf
  · intro i
    refine ⟨(i, i), rfl, rfl, ?_⟩
    have h := CoefficientExtension.hasGenericValue_mul (CoefficientExtension.hasGenericValue_action hact (D.patchDenominator i))
      (CoefficientExtension.hasGenericValue_inv (CoefficientExtension.hasGenericValue_algebraMap (D.patchDenominator i)) (hpd0 i))
    rw [mul_inv_cancel₀ (hpd0 i)] at h
    exact h
  · intro w
    unfold transitionRatio
    exact mul_ne_zero (CoefficientExtension.action_map_ne_zero (hpd0 _)) (inv_ne_zero (hmap0 _))

end PatchAtlas

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes

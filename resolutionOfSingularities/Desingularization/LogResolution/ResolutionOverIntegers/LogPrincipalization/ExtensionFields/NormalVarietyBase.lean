import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TowerBaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.BlowupFrameLogPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CoherentIdealSpan
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Mathlib.RingTheory.Valuation.LocalSubring
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness
open scoped Pointwise
universe u

namespace BaseDomination

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spec_nonempty (A : Subalgebra k K) : (spec A).Nonempty := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal A
  exact ⟨localizationAt A M, M, hM.isPrime, rfl⟩

theorem nonempty_of_isNormalVariety {W : PointSpace k K} (hW : IsNormalVariety W) : W.Nonempty := by
  obtain ⟨s, -, ⟨A, hA⟩, -, hWs⟩ := hW.1
  obtain ⟨R, hR⟩ := spec_nonempty A
  rw [hWs]
  exact ⟨R, Set.mem_biUnion hA hR⟩

theorem isLocalRing_of_isNormalVariety [FaithfulSMul k K] {W : PointSpace k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    IsLocalRing R := by
  obtain ⟨s, -, -, -, hWs⟩ := hW.1
  rw [hWs] at hR
  obtain ⟨A, -, hRA⟩ := Set.mem_iUnion₂.1 hR
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_iff.1 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_spec_iff.1 hRA).1

theorem exists_valuationSubalgebra_dominates (O : Subalgebra k K) [IsLocalRing O] :
    ∃ V : Subalgebra k K, (∀ z : K, z ∈ V ∨ z⁻¹ ∈ V) ∧ Dominates V O := by
  let L : LocalSubring K := @LocalSubring.mk K _ O.toSubring (inferInstanceAs (IsLocalRing O))
  obtain ⟨B, hB⟩ := L.exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.mp hB
  have hle' : ∀ z : K, z ∈ O → z ∈ B := fun z hz => hle hz
  let V : Subalgebra k K := { B.toSubring with algebraMap_mem' := fun c => hle' _ (O.algebraMap_mem c) }
  refine ⟨V, fun z => B.mem_or_inv_mem z, fun z hz => hle' z hz, ?_⟩
  rintro f ⟨hfO, hfn⟩
  refine ⟨hle' f hfO, ?_⟩
  rintro ⟨-, hf0, hfi⟩
  apply hfn
  refine ⟨hfO, hf0, ?_⟩
  have hu : IsUnit (Subring.inclusion hle ⟨f, hfO⟩) := by
    exact IsUnit.of_mul_eq_one (⟨f⁻¹, hfi⟩ : B.toSubring) (Subtype.ext (mul_inv_cancel₀ hf0))
  obtain ⟨w, hw⟩ := hloc.map_nonunit _ hu
  have h1 : f * ((↑w⁻¹ : L.toSubring) : K) = 1 := by
    have := congrArg Subtype.val w.mul_inv
    rw [hw] at this
    simpa using this
  rw [inv_eq_of_mul_eq_one_right h1]
  exact (↑w⁻¹ : L.toSubring).2

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem dominates_unique_of_isNormalVariety [FaithfulSMul k K] {W X : PointSpace k K} (hW : IsNormalVariety W) (hX : IsNormalVariety X)
    {R : Subalgebra k K} (hR : R ∈ W) {R0 R0' : Subalgebra k K} (h0 : R0 ∈ X) (h0' : R0' ∈ X)
    (hd : Dominates R R0) (hd' : Dominates R R0') : R0 = R0' := by
  have := isLocalRing_of_isNormalVariety hW hR
  exact eq_of_dominates_of_exists_valuationSubring hX (exists_valuationSubalgebra_dominates R) h0 h0' hd hd'

theorem idealPow_pullback_subset_pullback [FaithfulSMul k K] {X W : PointSpace k K} (hX : IsNormalVariety X) (hW : IsNormalVariety W)
    (hWX : ∀ R ∈ W, ∃ R0 ∈ X, Dominates R R0) {π a : IdealSheaf k K} (n : ℕ)
    (h : ∀ R0 ∈ X, (idealPow π n R0 : Set K) ⊆ a R0) {R : Subalgebra k K} (hR : R ∈ W) :
    (idealPow (pullback X π) n R : Set K) ⊆ pullback X a R := by
  obtain ⟨R0, h0, hd⟩ := hWX R hR
  have h1 : pullback X π R ⊆ spanIn R (π R0) := by
    unfold pullback
    apply spanIn_subset_spanIn_of_subset
    rintro f ⟨R0', h0', hd', hf⟩
    have := dominates_unique_of_isNormalVariety hW hX hR h0 h0' hd hd'
    subst this
    exact subset_spanIn hf
  have h2 : Submodule.span R (pullback X π R) ≤ Submodule.span R (π R0) := by
    rw [Submodule.span_le]; exact h1
  have h3 : (π R0 : Set K) ^ n ⊆ a R0 := by
    refine le_trans (Set.pow_subset_pow_left (subset_spanIn (R := R0))) (le_trans ?_ (h R0 h0))
    exact Submodule.pow_subset_pow (M := Submodule.span R0 (π R0))
  have h4 : Submodule.span R (pullback X π R) ^ n ≤ Submodule.span R ((π R0 : Set K) ^ n) := by
    rw [← Submodule.span_pow]; exact pow_le_pow_left' h2 n
  intro f hf
  have hf' := h4 hf
  unfold pullback
  refine (Submodule.span_le.2 ?_) hf'
  intro g hg
  exact subset_spanIn ⟨R0, h0, hd, h3 hg⟩

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem comapBase_mapToExtensionField (hinj : Function.Injective (algebraMap K K')) (A : Subalgebra k K) :
    comapBase (K' := K') (mapToExtensionField (K' := K') A) = A := by
  ext x
  simp only [comapBase, mapToExtensionField, Subalgebra.mem_comap, Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, e⟩
    have : y = x := hinj (by simpa [IsScalarTower.coe_toAlgHom'] using e)
    exact this ▸ hy
  · intro hx; exact ⟨x, hx, rfl⟩

theorem image_spanIn_subset_spanIn_mapToExtensionField (R : Subalgebra k K) (S : Set K) :
    (algebraMap K K') '' spanIn R S ⊆ spanIn (mapToExtensionField (K' := K') R) ((algebraMap K K') '' S) := by
  rintro _ ⟨x, hx, rfl⟩
  change x ∈ Submodule.span R S at hx
  change algebraMap K K' x ∈ Submodule.span (mapToExtensionField (K' := K') R) ((algebraMap K K') '' S)
  induction hx using Submodule.span_induction with
  | mem x h => exact Submodule.subset_span ⟨x, h, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have hr : algebraMap K K' (r : K) ∈ mapToExtensionField (K' := K') R := Subalgebra.mem_map.2 ⟨r, r.2, rfl⟩
    have e : algebraMap K K' (r • x) = (⟨_, hr⟩ : mapToExtensionField (K' := K') R) • algebraMap K K' x := by
      simp only [Subalgebra.smul_def, smul_eq_mul, map_mul]
    rw [e]; exact Submodule.smul_mem _ _ hx

theorem pullToExtension_pullback_mapToExtensionField [FaithfulSMul k K] {X B : PointSpace k K} (hB : IsNormalVariety B) (hinj : Function.Injective (algebraMap K K'))
    {a : IdealSheaf k K} {R₁ : Subalgebra k K} (hR₁ : R₁ ∈ B) :
    pullToExtension (K' := K') B (pullback X a) (mapToExtensionField (K' := K') R₁) = pullToExtension (K' := K') X a (mapToExtensionField (K' := K') R₁) := by
  unfold pullToExtension
  rw [comapBase_mapToExtensionField hinj]
  apply Set.Subset.antisymm
  · apply spanIn_subset_spanIn_of_subset
    rintro _ ⟨f, ⟨R, hR, hd, hf⟩, rfl⟩
    have : R = R₁ := dominates_unique_of_isNormalVariety hB hB hR₁ hR hR₁ hd (dominates_refl R₁)
    subst this
    exact image_spanIn_subset_spanIn_mapToExtensionField R _ ⟨f, hf, rfl⟩
  · apply spanIn_mono
    rintro _ ⟨f, ⟨R0, h0, hd, hf⟩, rfl⟩
    exact ⟨f, ⟨R₁, hR₁, dominates_refl R₁, subset_spanIn ⟨R0, h0, hd, hf⟩⟩, rfl⟩

end

end BaseDomination

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase

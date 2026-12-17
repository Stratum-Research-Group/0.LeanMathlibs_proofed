import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionDomination
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuativePointCenter
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionTube
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by simp⟩

theorem exists_isUnitIn_of_one_mem_spanIn [FaithfulSMul k K] (hB : ChartAxioms k) {R : Subalgebra k K} (hl : IsLocalSubalgebra R) {T : Set K} (hT : T ⊆ R)
    (h1 : (1 : K) ∈ spanIn R T) : ∃ t ∈ T, IsUnitIn R t := by
  by_contra hn
  push Not at hn
  have hsub : T ⊆ nonUnitsIn R := fun t ht => ⟨hT ht, hn t ht⟩
  have h1' : (1 : K) ∈ nonUnitsIn R := by
    rw [← hB.nonU_add hl]
    exact Submodule.span_mono hsub h1
  exact h1'.2 (isUnitIn_one R)

theorem idealSheaf_subset [FaithfulSMul k K] (hV : VarietyProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J)
    {R : Subalgebra k K} (hR : R ∈ X) : J R ⊆ R := by
  obtain ⟨A, hA, hRA, hAX⟩ := hV.pt hX hR
  obtain ⟨S, _, hSA, _, hS⟩ := hJ A hA hAX
  rw [hS R hRA]
  intro x hx
  have hx' : x ∈ Submodule.span R S := hx
  have hle : S ⊆ (R : Set K) := fun s hs => le_of_mem_spec hRA (hSA hs)
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact hle hy
  | zero => exact R.zero_mem
  | add a b _ _ ha hb => exact R.add_mem ha hb
  | smul r a _ ha => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem r.2 ha

theorem one_mem_of_isUnitIn [FaithfulSMul k K] (hV : VarietyProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) {J : IdealSheaf k K}
    (hJ : IsCoherentIdeal X J) {R : Subalgebra k K} (hR : R ∈ X) {f : K} (hf : f ∈ J R) (hu : IsUnitIn R f) : (1 : K) ∈ J R := by
  obtain ⟨A, hA, hRA, hAX⟩ := hV.pt hX hR
  obtain ⟨S, _, _, _, hS⟩ := hJ A hA hAX
  rw [hS R hRA] at hf ⊢
  have h2 : (⟨f⁻¹, hu.2.2⟩ : R) • f ∈ Submodule.span R S := Submodule.smul_mem _ _ hf
  rw [Subalgebra.smul_def] at h2
  have e : ((⟨f⁻¹, hu.2.2⟩ : R) : K) • f = 1 := by
    rw [smul_eq_mul]; exact inv_mul_cancel₀ hu.2.1
  show (1 : K) ∈ Submodule.span R S
  rw [← e]; exact h2

theorem isIntegral_mono [FaithfulSMul k K] (hB : ChartAxioms k) {D E : Subalgebra k K} (h : D ≤ E) {x : K} (hx : IsIntegral D x) :
    IsIntegral E x :=
  hB.normal_val.2 fun O hO hEO => hB.normal_val.1 hx O hO (h.trans hEO)

theorem normalization_le [FaithfulSMul k K] (hB : ChartAxioms k) {D E : Subalgebra k K} (h : D ≤ E)
    (hE : ∀ x : K, IsIntegral E x → x ∈ E) : normalization D ≤ E :=
  Algebra.adjoin_le fun x hx => hE x (isIntegral_mono hB h hx)

theorem toFun_le_one_of_isIntegral [FaithfulSMul k K] (hB : ChartAxioms k) (w : LocalSeminorm k K) {x : K} (hx : x ∈ w.R)
    (hi : IsIntegral (integers w) x) : w.v x ≤ 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨B, hBle⟩ := (LocalSubring.mk (integers w).toSubring).exists_le_valuationSubring
  obtain ⟨h, hl⟩ := hBle
  let O : Subalgebra k K :=
    { B.toSubring with algebraMap_mem' := fun c => h ((integers w).algebraMap_mem c) }
  have hOv : IsValuationSubalgebra O := fun y => B.mem_or_inv_mem y
  have hxO : x ∈ O := hB.normal_val.1 hi O hOv (fun y hy => h hy)
  have hx0 : w.v x ≠ 0 := by linarith
  have hu : IsUnitIn w.R x := isUnitIn_of_toFun_ne_zero hx hx0
  have hinv := toFun_mul_toFun_inv hu
  have hvi : w.v x⁻¹ < 1 := by
    by_contra hc; push Not at hc; nlinarith [w.nonneg x⁻¹]
  have hxi : x⁻¹ ∈ integers w := ⟨hu.2.2, hvi.le⟩
  have hU : IsUnit (Subring.inclusion h ⟨x⁻¹, hxi⟩) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨x, hxO⟩, Subtype.ext ?_⟩
    show x⁻¹ * x = 1
    exact inv_mul_cancel₀ hu.2.1
  have h3 := toFun_eq_one_of_isUnit hxi (hl.map_nonunit _ hU)
  linarith

theorem normalization_le_integers [FaithfulSMul k K] (hB : ChartAxioms k) (w : LocalSeminorm k K) (hN : ∀ x : K, IsIntegral w.R x → x ∈ w.R)
    {D : Subalgebra k K} (hD : D ≤ integers w) : normalization D ≤ integers w := by
  refine Algebra.adjoin_le fun x hx => ?_
  have hi : IsIntegral D x := hx
  have hxR : x ∈ w.R := hN x (isIntegral_mono hB (hD.trans fun y hy => hy.1) hi)
  exact ⟨hxR, toFun_le_one_of_isIntegral hB w hxR (isIntegral_mono hB hD hi)⟩
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem isUnitIn_comapBase_iff {R' : Subalgebra k K'} {x : K} : IsUnitIn (comapBase R') x ↔ IsUnitIn R' (algebraMap K K' x) := by
  refine ⟨fun h => ⟨h.1, fun h0 => h.2.1 ((map_eq_zero_iff _ (algebraMap K K').injective).1 h0), ?_⟩, isUnitIn_comapBase⟩
  rw [← map_inv₀]; exact h.2.2

def restrict (w' : LocalSeminorm k K') : LocalSeminorm k K where
  R := comapBase w'.R
  v f := w'.v (algebraMap K K' f)
  junk x hx := w'.junk _ hx
  nonneg x := w'.nonneg _
  one := by rw [map_one]; exact w'.one
  mul x hx y hy := by rw [map_mul]; exact w'.mul _ hx _ hy
  add x hx y hy := by rw [map_add]; exact w'.add _ hx _ hy
  triv c := by rw [← IsScalarTower.algebraMap_apply]; exact w'.triv c
  supp x hx := (w'.supp (algebraMap K K' x) hx).trans (not_congr isUnitIn_comapBase_iff.symm)

theorem restrictsTo_restrict (w' : LocalSeminorm k K') : w'.RestrictsTo (restrict (K := K) w') := ⟨rfl, fun _ => rfl⟩
end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionTube

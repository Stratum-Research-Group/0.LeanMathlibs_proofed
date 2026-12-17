import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, _, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem le_normalization (A : Subalgebra k K) : A ≤ normalization A := by
  intro x hx
  apply Algebra.subset_adjoin
  show IsIntegral A x
  have : x = algebraMap A K ⟨x, hx⟩ := rfl
  rw [this]
  exact isIntegral_algebraMap

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem dominates_trans {R₁ R₂ R₃ : Subalgebra k K} (h₁ : Dominates R₁ R₂) (h₂ : Dominates R₂ R₃) : Dominates R₁ R₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

theorem spanIn_mono {R R' : Subalgebra k K} (h : R ≤ R') {S S' : Set K} (hS : S ⊆ S') :
    spanIn R S ⊆ spanIn R' S' := by
  intro x hx
  have hx' : x ∈ Submodule.span R S := hx
  show x ∈ Submodule.span R' S'
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span (hS hy)
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
      have : r • a = (⟨(r : K), h r.2⟩ : R') • a := rfl
      rw [this]
      exact Submodule.smul_mem _ _ ha

theorem pullback_subset_pullback_of_dominates {X : PointSpace k K} {J : IdealSheaf k K} {R₁ R₂ : Subalgebra k K} (h : Dominates R₂ R₁) :
    pullback X J R₁ ⊆ pullback X J R₂ :=
  spanIn_mono h.1 (fun _ ⟨R₀, hR₀, hd, hf⟩ => ⟨R₀, hR₀, dominates_trans h hd, hf⟩)

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  have hx' : x ∈ Submodule.span R S := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact R.zero_mem
  | add a b _ _ ha hb => exact R.add_mem ha hb
  | smul r a _ ha => exact R.mul_mem r.2 ha

theorem pullback_subset_of_forall {X : PointSpace k K} {J : IdealSheaf k K} (hJ : ∀ R ∈ X, J R ⊆ R) (R : Subalgebra k K) :
    pullback X J R ⊆ R :=
  spanIn_subset (fun _ ⟨R₀, hR₀, hd, hf⟩ => hd.1 (hJ R₀ hR₀ hf))

theorem isUnitIn_of_one_mem_spanIn {R : Subalgebra k K} {m : K} (hm : m ∈ R) (h : (1 : K) ∈ spanIn R {m}) :
    IsUnitIn R m := by
  unfold spanIn at h
  rw [SetLike.mem_coe, Submodule.mem_span_singleton] at h
  obtain ⟨a, ha⟩ := h
  have ha' : (a : K) * m = 1 := ha
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at ha'
  refine ⟨hm, hm0, ?_⟩
  have : m⁻¹ = (a : K) := inv_eq_of_mul_eq_one_left ha'
  rw [this]
  exact a.2

theorem isUnitIn_of_mem_boundaryMonoid_of_one_mem {π : IdealSheaf k K} {R : Subalgebra k K} {m : K} (hm : m ∈ boundaryMonoid π R) (h1 : (1 : K) ∈ π R) :
    IsUnitIn R m := by
  obtain ⟨hmR, _, hrad⟩ := hm
  obtain ⟨_, n, hn⟩ := hrad h1
  rw [one_pow] at hn
  exact isUnitIn_of_one_mem_spanIn hmR hn
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem faithfulSMul_of_faithfulSMul [h : FaithfulSMul k K] : FaithfulSMul k K' := by
  rw [faithfulSMul_iff_algebraMap_injective] at h ⊢
  rw [IsScalarTower.algebraMap_eq k K K']
  exact (algebraMap K K').injective.comp h

theorem mem_comapBase {R' : Subalgebra k K'} {a : K} : a ∈ comapBase R' ↔ algebraMap K K' a ∈ R' := Iff.rfl

theorem comapBase_mono {R₁ R₂ : Subalgebra k K'} (h : R₁ ≤ R₂) : comapBase (K := K) R₁ ≤ comapBase R₂ :=
  fun _ hx => h hx

theorem isUnitIn_comapBase_iff {R' : Subalgebra k K'} {x : K} : IsUnitIn (comapBase R') x ↔ IsUnitIn R' (algebraMap K K' x) := by
  unfold IsUnitIn
  rw [mem_comapBase, mem_comapBase, map_inv₀, ne_eq, ne_eq, map_eq_zero]

def restrict (w' : LocalSeminorm k K') : LocalSeminorm k K where
  R := comapBase w'.R
  v := fun f => w'.v (algebraMap K K' f)
  junk := fun x hx => w'.junk _ hx
  nonneg := fun x => w'.nonneg _
  one := by simp only [map_one]; exact w'.one
  mul := fun x hx y hy => by simp only [map_mul]; exact w'.mul _ hx _ hy
  add := fun x hx y hy => by simp only [map_add]; exact w'.add _ hx _ hy
  triv := fun c => by rw [← IsScalarTower.algebraMap_apply]; exact w'.triv c
  supp := fun x hx => by rw [w'.supp (algebraMap K K' x) hx, isUnitIn_comapBase_iff]

theorem restrictsTo_restrict (w' : LocalSeminorm k K') : w'.RestrictsTo (restrict (K := K) w') := ⟨rfl, fun _ => rfl⟩

theorem ne_zero_of_transcendental {T : K'} (hT : Transcendental K T) : T ≠ 0 := by
  rintro rfl
  exact hT isAlgebraic_zero

theorem radiusTorsorUnit_ne_zero {m₁ m₂ : K} {r : ℕ} {T : K'} (h₁ : m₁ ≠ 0) (h₂ : m₂ ≠ 0) (hT : T ≠ 0) :
    radiusTorsorUnit m₁ m₂ r T ≠ 0 := by
  unfold radiusTorsorUnit
  exact mul_ne_zero ((map_ne_zero _).2 (div_ne_zero h₂ h₁)) (pow_ne_zero _ hT)

theorem radiusTorsorUnit_mem_and_inv_mem_chart (A : Subalgebra k K) (m₁ m₂ : K) (r : ℕ) (T : K') :
    radiusTorsorUnit m₁ m₂ r T ∈ radiusTorsorChart A m₁ m₂ r T ∧ (radiusTorsorUnit m₁ m₂ r T)⁻¹ ∈ radiusTorsorChart A m₁ m₂ r T :=
  ⟨le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inl rfl))),
   le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inr rfl)))⟩

theorem mapToExtensionField_le_radiusTorsorChart (A : Subalgebra k K) (m₁ m₂ : K) (r : ℕ) (T : K') :
    mapToExtensionField A ≤ radiusTorsorChart A m₁ m₂ r T :=
  fun _ hx => le_normalization _ (Algebra.subset_adjoin (Or.inl hx))

theorem mapToExtensionField_le_of_le_comapBase {A : Subalgebra k K} {R' : Subalgebra k K'} (h : A ≤ comapBase R') : mapToExtensionField A ≤ R' := by
  rintro _ ⟨a, ha, rfl⟩
  exact h ha
end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor

import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogSettingStrata
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalVarieties
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.StarShape
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

def idealOfSpanSingleton (R : Subalgebra k K) (m : K) : Ideal R := (Submodule.span R {m}).comap (Algebra.linearMap R K)

theorem mem_idealOfSpanSingleton_iff {R : Subalgebra k K} {m : K} (x : R) : x ∈ idealOfSpanSingleton R m ↔ (x : K) ∈ spanIn R {m} := Iff.rfl

theorem mem_radicalIn_singleton_iff {R : Subalgebra k K} {m f : K} : f ∈ radicalIn R {m} ↔ ∃ h : f ∈ R, (⟨f, h⟩ : R) ∈ (idealOfSpanSingleton R m).radical := by
  constructor
  · rintro ⟨hf, n, hn⟩; exact ⟨hf, n, by rw [mem_idealOfSpanSingleton_iff]; simpa using hn⟩
  · rintro ⟨hf, n, hn⟩; exact ⟨hf, n, by rw [mem_idealOfSpanSingleton_iff] at hn; simpa using hn⟩

theorem spanIn_radicalIn_subset (R : Subalgebra k K) (m : K) : spanIn R (radicalIn R {m}) ⊆ radicalIn R {m} := by
  intro f hf
  change f ∈ Submodule.span R (radicalIn R {m}) at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact mem_radicalIn_singleton_iff.2 ⟨R.zero_mem, by
      have : ((⟨0, R.zero_mem⟩ : R)) = 0 := rfl
      rw [this]; exact Ideal.zero_mem _⟩
  | add x y _ _ hx hy =>
      obtain ⟨hx', hx''⟩ := mem_radicalIn_singleton_iff.1 hx
      obtain ⟨hy', hy''⟩ := mem_radicalIn_singleton_iff.1 hy
      exact mem_radicalIn_singleton_iff.2 ⟨R.add_mem hx' hy', by
        have : (⟨x + y, R.add_mem hx' hy'⟩ : R) = ⟨x, hx'⟩ + ⟨y, hy'⟩ := rfl
        rw [this]; exact Ideal.add_mem _ hx'' hy''⟩
  | smul a x _ hx =>
      obtain ⟨hx', hx''⟩ := mem_radicalIn_singleton_iff.1 hx
      have hm : a • x ∈ R := by rw [Subalgebra.smul_def]; exact R.mul_mem a.2 hx'
      exact mem_radicalIn_singleton_iff.2 ⟨hm, by
        have : (⟨a • x, hm⟩ : R) = a * ⟨x, hx'⟩ := by ext; simp [Subalgebra.smul_def]
        rw [this]; exact Ideal.mul_mem_left _ _ hx''⟩

theorem mem_radicalIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') {m f : K} (hf : f ∈ radicalIn R {m}) : f ∈ radicalIn R' {m} := by
  obtain ⟨hf, n, hn⟩ := hf
  refine ⟨h hf, n, ?_⟩
  change f ^ n ∈ Submodule.span R' {m}
  change f ^ n ∈ Submodule.span R {m} at hn
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hn
  exact Submodule.mem_span_singleton.2 ⟨⟨a, h a.2⟩, by rw [← ha, Subalgebra.smul_def, Subalgebra.smul_def]⟩

theorem boundaryMonoid_subset_of_eq_spanIn {π : IdealSheaf k K} {R R' : Subalgebra k K} (h : R ≤ R') (hπ : π R' = spanIn R' (π R)) :
    boundaryMonoid π R ⊆ boundaryMonoid π R' := by
  rintro m ⟨hm, hm0, hrad⟩
  refine ⟨h hm, hm0, ?_⟩
  rw [hπ]
  intro x hx
  apply spanIn_radicalIn_subset R' m
  exact Submodule.span_mono (fun y hy => mem_radicalIn_of_le h (hrad hy)) hx

theorem isOpenSubspace_self {W : PointSpace k K} (hW : IsNormalVariety W) : IsOpenSubspace W W :=
  ⟨subset_rfl, fun _ hR => VarietyProperties.exists_chart_mem_spec_subset hW hR⟩

theorem isCoherentIdeal_pullback (hI : IdealSheafProperties k) {X V : PointSpace k K} {π₀ : IdealSheaf k K} (hX : IsNormalVariety X) (hV : IsNormalVariety V)
    (hO : LiesOver V X) (hπ : IsCoherentIdeal X π₀) : IsCoherentIdeal V (pullback X π₀) :=
  (hI.pull_idl hX (isOpenSubspace_self hV) hO hπ).1

theorem boundaryMonoid_subset_of_le (hI : IdealSheafProperties k) {V : PointSpace k K} {π : IdealSheaf k K} (hV : IsNormalVariety V) (hπ : IsCoherentIdeal V π)
    {R R' : Subalgebra k K} (hR : R ∈ V) (hR' : R' ∈ V) (h : R ≤ R') : boundaryMonoid π R ⊆ boundaryMonoid π R' :=
  boundaryMonoid_subset_of_eq_spanIn h (hI.gen hV hπ hR hR' h)

theorem boundaryMonoid_subset_of_dominates (hI : IdealSheafProperties k) {X V : PointSpace k K} {π₀ : IdealSheaf k K} (hX : IsNormalVariety X) (hV : IsNormalVariety V)
    (hO : LiesOver V X) {R S : Subalgebra k K} (hR : R ∈ V) (hS : IsLocalSubalgebra S) (hd : Dominates S R) :
    boundaryMonoid (pullback X π₀) R ⊆ boundaryMonoid (pullback X π₀) S := by
  apply boundaryMonoid_subset_of_eq_spanIn hd.1
  rw [← hI.pull_pull hX hV hO hS ⟨R, hR, hd⟩, hI.pull_at hV hR hS hd]

theorem apply_subset_of_isCoherentIdeal (hI : IdealSheafProperties k) {V : PointSpace k K} {π : IdealSheaf k K} (hV : IsNormalVariety V) (hπ : IsCoherentIdeal V π)
    {R : Subalgebra k K} (hR : R ∈ V) : π R ⊆ R :=
  (hI.at_pt (isOpenSubspace_self hV) hπ hR).1

theorem one_mem_boundaryMonoid_of_subset {π : IdealSheaf k K} {R : Subalgebra k K} (h : π R ⊆ R) : (1 : K) ∈ boundaryMonoid π R :=
  ⟨R.one_mem, one_ne_zero, fun f hf => ⟨h hf, 1, Submodule.mem_span_singleton.2
    ⟨⟨f, h hf⟩, by rw [Subalgebra.smul_def]; simp⟩⟩⟩

theorem spanIn_eq_spanIn_one_of_one_mem {R : Subalgebra k K} {S : Set K} (h1 : (1 : K) ∈ S) (hS : S ⊆ R) :
    spanIn R S = spanIn R {1} := by
  show (Submodule.span R S : Set K) = (Submodule.span R ({1} : Set K) : Set K)
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro s hs
    exact Submodule.mem_span_singleton.2 ⟨⟨s, hS hs⟩, by rw [Subalgebra.smul_def]; simp⟩
  · exact Submodule.span_mono (Set.singleton_subset_iff.2 h1)

theorem starIdeal_eq_spanIn_one_of_not_le {V : PointSpace k K} {π : IdealSheaf k K} {η R : Subalgebra k K} {w : components V π η → ℚ} {N : ℕ}
    (hR : ¬ R ≤ η) (h : π R ⊆ R) : starIdeal V π η w N R = spanIn R {1} := by
  unfold starIdeal
  apply spanIn_eq_spanIn_one_of_one_mem
  · exact ⟨one_mem_boundaryMonoid_of_subset h, fun h' => absurd h' hR⟩
  · intro m hm; exact hm.1.1

theorem one_mem_starIdeal_of_not_le {V : PointSpace k K} {π : IdealSheaf k K} {η R : Subalgebra k K} {w : components V π η → ℚ} {N : ℕ}
    (hR : ¬ R ≤ η) (h : π R ⊆ R) : (1 : K) ∈ starIdeal V π η w N R := by
  rw [starIdeal_eq_spanIn_one_of_not_le hR h]; exact Submodule.subset_span rfl

theorem mem_of_le_of_mem_inter (hVr : VarietyProperties k) {V W : PointSpace k K} (hV : IsNormalVariety V) (hW : IsNormalVariety W) {R ξ : Subalgebra k K}
    (hRV : R ∈ V) (hRW : R ∈ W) (hξ : ξ ∈ W) (h : R ≤ ξ) : ξ ∈ V :=
  ((hVr.gen hV hRV).1 ((hVr.gen hW hRW).2 ⟨hξ, h⟩)).1

theorem components_eq_of_not_le (hVr : VarietyProperties k) {V W : PointSpace k K} {π : IdealSheaf k K} {η R : Subalgebra k K} (hV : IsNormalVariety V)
    (hW : IsNormalVariety W) (hoff : ∀ R ∈ V, ¬ R ≤ η → R ∈ W) (hRV : R ∈ V) (hRW : R ∈ W) (hR : ¬ R ≤ η) :
    components W π R = components V π R := by
  ext ξ; constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨mem_of_le_of_mem_inter hVr hV hW hRV hRW h1 h2, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨hoff ξ h1 (fun h => hR (h2.trans h)), h2, h3⟩

theorem isSimplicial_congr {V W : PointSpace k K} {π : IdealSheaf k K} {R : Subalgebra k K} (h : components W π R = components V π R) :
    IsSimplicial W π R ↔ IsSimplicial V π R := by
  unfold IsSimplicial monomialLattice tropicalization
  rw [h]

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.StarShape

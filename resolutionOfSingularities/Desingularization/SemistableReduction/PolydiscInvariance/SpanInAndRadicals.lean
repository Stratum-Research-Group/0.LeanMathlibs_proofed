import Desingularization.SemistableReduction.PolydiscInvariance.CubeDecompositionDefs
import Desingularization.SemistableReduction.LocalDominatingModels.NormCalculus
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.CubeTranslations.StableIdealHomogeneousComponents
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Submodule
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem mem_spanIn_singleton_iff_exists_coe_mul {R : Subalgebra k K} {m z : K} : z ∈ Desingularization.LogRegularModels.spanIn R {m} ↔ ∃ r : R, (r : K) * m = z := by
  unfold Desingularization.LogRegularModels.spanIn
  simp only [SetLike.mem_coe, Submodule.mem_span_singleton]
  rfl

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {f g : K} : g ∈ Desingularization.LogRegularModels.spanIn R {f} ↔ ∃ r ∈ R, g = r * f := by
  rw [mem_spanIn_singleton_iff_exists_coe_mul]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem mem_spanIn_of_mem {R : Subalgebra k K} {G : Set K} {x : K} (hx : x ∈ G) : x ∈ Desingularization.LogRegularModels.spanIn R G :=
  subset_span hx

theorem mem_spanIn_singleton_self (R : Subalgebra k K) (x : K) : x ∈ Desingularization.LogRegularModels.spanIn R {x} := mem_spanIn_of_mem rfl

theorem spanIn_subset_spanIn_of_subset {S : Subalgebra k K} {G T : Set K} (h : G ⊆ Desingularization.LogRegularModels.spanIn S T) : Desingularization.LogRegularModels.spanIn S G ⊆ Desingularization.LogRegularModels.spanIn S T := by
  unfold Desingularization.LogRegularModels.spanIn at *
  exact SetLike.coe_subset_coe.2 (span_le.2 h)

theorem spanIn_mono {S : Subalgebra k K} {G T : Set K} (h : G ⊆ T) : Desingularization.LogRegularModels.spanIn S G ⊆ Desingularization.LogRegularModels.spanIn S T :=
  spanIn_subset_spanIn_of_subset (fun _ hx => mem_spanIn_of_mem (h hx))

theorem spanIn_subset_spanIn_of_le {R ξ : Subalgebra k K} (h : R ≤ ξ) {S : Set K} : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn ξ S := by
  intro x hx
  unfold Desingularization.LogRegularModels.spanIn at *
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    have : (r • a : K) = ((⟨r, h r.2⟩ : ξ) • a) := rfl
    rw [this]
    exact Submodule.smul_mem _ _ ha

theorem spanIn_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (G : Set K) : Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.spanIn R G) = Desingularization.LogRegularModels.spanIn S G :=
  Set.Subset.antisymm (spanIn_subset_spanIn_of_subset (spanIn_subset_spanIn_of_le h)) (spanIn_mono (fun _ hx => mem_spanIn_of_mem hx))

theorem spanIn_subset_of_subset {R : Subalgebra k K} {T : Set K} (hT : T ⊆ R) : Desingularization.LogRegularModels.spanIn R T ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R T at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hT hy
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx =>
    have : a • x = (a : K) * x := by simp [Algebra.smul_def]
    rw [this]
    exact R.mul_mem a.2 hx

theorem spanIn_singleton_one {R : Subalgebra k K} : Desingularization.LogRegularModels.spanIn R {1} = (R : Set K) := by
  apply Set.Subset.antisymm (spanIn_subset_of_subset (by simpa using R.one_mem))
  intro x hx
  exact mem_spanIn_singleton_iff.2 ⟨x, hx, (mul_one x).symm⟩

theorem spanIn_coe_subalgebra_of_le {R S : Subalgebra k K} (h : R ≤ S) : Desingularization.LogRegularModels.spanIn S (R : Set K) = (S : Set K) := by
  apply Set.Subset.antisymm (spanIn_subset_of_subset (fun x hx => h hx))
  rw [← spanIn_singleton_one]
  exact spanIn_mono (by simpa using R.one_mem)

theorem radical_subset_radical_of_le {R ξ : Subalgebra k K} (h : R ≤ ξ) {S : Set K} : Desingularization.LogRegularModels.radical R S ⊆ Desingularization.LogRegularModels.radical ξ S := by
  rintro f ⟨hf, n, hn⟩
  exact ⟨h hf, n, spanIn_subset_spanIn_of_le h hn⟩

theorem add_mem_radical_singleton {R : Subalgebra k K} {m x y : K} (hm : m ∈ R) (hx : x ∈ Desingularization.LogRegularModels.radical R {m}) (hy : y ∈ Desingularization.LogRegularModels.radical R {m}) :
    x + y ∈ Desingularization.LogRegularModels.radical R {m} := by
  obtain ⟨hxR, a, ha⟩ := hx
  obtain ⟨hyR, b, hb⟩ := hy
  set I : Ideal R := Ideal.span {(⟨m, hm⟩ : R)}
  have key : ∀ (z : K) (hz : z ∈ R) (n : ℕ), z ^ n ∈ Desingularization.LogRegularModels.spanIn R {m} → (⟨z, hz⟩ : R) ^ n ∈ I := by
    intro z hz n hn
    obtain ⟨r, hr⟩ := mem_spanIn_singleton_iff_exists_coe_mul.1 hn
    refine Ideal.mem_span_singleton'.2 ⟨r, Subtype.ext ?_⟩
    simp [hr]
  have h1 : (⟨x, hxR⟩ : R) ∈ I.radical := ⟨a, key x hxR a ha⟩
  have h2 : (⟨y, hyR⟩ : R) ∈ I.radical := ⟨b, key y hyR b hb⟩
  obtain ⟨n, hn⟩ := I.radical.add_mem h1 h2
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hn
  refine ⟨R.add_mem hxR hyR, n, mem_spanIn_singleton_iff_exists_coe_mul.2 ⟨r, ?_⟩⟩
  have := congrArg Subtype.val hr
  simpa using this

theorem mul_mem_radical_singleton {R : Subalgebra k K} {m x : K} (r : R) (hx : x ∈ Desingularization.LogRegularModels.radical R {m}) : (r : K) * x ∈ Desingularization.LogRegularModels.radical R {m} := by
  obtain ⟨hxR, a, ha⟩ := hx
  refine ⟨R.mul_mem r.2 hxR, a, ?_⟩
  obtain ⟨s, hs⟩ := mem_spanIn_singleton_iff_exists_coe_mul.1 ha
  refine mem_spanIn_singleton_iff_exists_coe_mul.2 ⟨r ^ a * s, ?_⟩
  rw [mul_pow, ← hs]
  push_cast
  ring

theorem spanIn_subset_radical_singleton {R : Subalgebra k K} {m : K} (hm : m ∈ R) {S : Set K} (hS : S ⊆ Desingularization.LogRegularModels.radical R {m}) :
    Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.radical R {m} := by
  intro x hx
  unfold Desingularization.LogRegularModels.spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact ⟨R.zero_mem, 1, by simp [Desingularization.LogRegularModels.spanIn]⟩
  | add a b _ _ ha hb => exact add_mem_radical_singleton hm ha hb
  | smul r a _ ha => exact mul_mem_radical_singleton r ha

theorem mul_mem_monomials {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {m m' : K} (hm : m ∈ Desingularization.LogRegularModels.monomials π R) (hm' : m' ∈ Desingularization.LogRegularModels.monomials π R) :
    m * m' ∈ Desingularization.LogRegularModels.monomials π R := by
  refine ⟨R.mul_mem hm.1 hm'.1, mul_ne_zero hm.2.1 hm'.2.1, fun f hf => ?_⟩
  obtain ⟨hfR, a, ha⟩ := hm.2.2 hf
  obtain ⟨-, b, hb⟩ := hm'.2.2 hf
  obtain ⟨r, hr⟩ := mem_spanIn_singleton_iff_exists_coe_mul.1 ha
  obtain ⟨s, hs⟩ := mem_spanIn_singleton_iff_exists_coe_mul.1 hb
  exact ⟨hfR, a + b, mem_spanIn_singleton_iff_exists_coe_mul.2 ⟨r * s, by rw [pow_add, ← hr, ← hs]; push_cast; ring⟩⟩

theorem pow_mem_monomials {π : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} {m : K} (hm : m ∈ Desingularization.LogRegularModels.monomials π R) (h1 : (1 : K) ∈ Desingularization.LogRegularModels.monomials π R)
    (n : ℕ) : m ^ n ∈ Desingularization.LogRegularModels.monomials π R := by
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ]
    exact mul_mem_monomials ih hm

theorem mulIdeal_apply_eq_spanIn_mul {I J : Desingularization.LogRegularModels.IdealSheaf k K} {z : Subalgebra k K} {G H : Set K} (hI : I z = Desingularization.LogRegularModels.spanIn z G) (hJ : J z = Desingularization.LogRegularModels.spanIn z H) :
    mulIdeal I J z = Desingularization.LogRegularModels.spanIn z (G * H) := by
  unfold mulIdeal
  apply Set.Subset.antisymm
  · apply spanIn_subset_spanIn_of_subset
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [hI] at ha
    rw [hJ] at hb
    unfold Desingularization.LogRegularModels.spanIn at *
    rw [← span_mul_span]
    exact mul_mem_mul ha hb
  · apply spanIn_subset_spanIn_of_subset
    rintro _ ⟨a, ha, b, hb, rfl⟩
    apply mem_spanIn_of_mem
    exact ⟨a, by rw [hI]; exact mem_spanIn_of_mem ha, b, by rw [hJ]; exact mem_spanIn_of_mem hb, rfl⟩

theorem addIdeal_apply_eq_spanIn_union {I J : Desingularization.LogRegularModels.IdealSheaf k K} {z : Subalgebra k K} {G H : Set K} (hI : I z = Desingularization.LogRegularModels.spanIn z G) (hJ : J z = Desingularization.LogRegularModels.spanIn z H) :
    addIdeal I J z = Desingularization.LogRegularModels.spanIn z (G ∪ H) := by
  unfold addIdeal
  rw [hI, hJ]
  apply Set.Subset.antisymm
  · apply spanIn_subset_spanIn_of_subset
    rintro x (hx | hx)
    · exact spanIn_mono Set.subset_union_left hx
    · exact spanIn_mono Set.subset_union_right hx
  · apply spanIn_mono
    rintro x (hx | hx)
    · exact Or.inl (mem_spanIn_of_mem hx)
    · exact Or.inr (mem_spanIn_of_mem hx)
end
end Desingularization.SemistableReduction.CubeTranslations.StableIdealHomogeneousComponents

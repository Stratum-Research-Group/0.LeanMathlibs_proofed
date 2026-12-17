import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussPointLocalStructure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogTaylorCalculus
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.StableIdealHomogeneousComponents
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem mem_span_singleton_iff_exists_mul_eq {R : Subalgebra vk.integer K} {m z : K} : z ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {m} ↔ ∃ r : R, (r : K) * m = z := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span
  simp only [SetLike.mem_coe, Submodule.mem_span_singleton]
  rfl

theorem mem_span_singleton_iff_exists_eq_mul {R : Subalgebra vk.integer K} {f g : K} : g ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {f} ↔ ∃ r ∈ R, g = r * f := by
  rw [mem_span_singleton_iff_exists_mul_eq]
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

theorem mem_span_of_mem {R : Subalgebra vk.integer K} {G : Set K} {x : K} (hx : x ∈ G) : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R G :=
  subset_span hx

theorem mem_span_singleton_self (R : Subalgebra vk.integer K) (x : K) : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {x} := mem_span_of_mem rfl

theorem span_subset_span_of_subset {S : Subalgebra vk.integer K} {G T : Set K} (h : G ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S T) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S G ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S T := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span at *
  exact SetLike.coe_subset_coe.2 (span_le.2 h)

theorem span_mono {S : Subalgebra vk.integer K} {G T : Set K} (h : G ⊆ T) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S G ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S T :=
  span_subset_span_of_subset (fun _ hx => mem_span_of_mem (h hx))

theorem span_subset_span_of_le {R ξ : Subalgebra vk.integer K} (h : R ≤ ξ) {S : Set K} : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span ξ S := by
  intro x hx
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span at *
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    have e : (r • a : K) = ((⟨r, h r.2⟩ : ξ) • a) := rfl
    rw [e]
    exact Submodule.smul_mem _ _ ha

theorem span_span_of_le {R S : Subalgebra vk.integer K} (h : R ≤ S) (G : Set K) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R G) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S G :=
  Set.Subset.antisymm (span_subset_span_of_subset (span_subset_span_of_le h)) (span_mono (fun _ hx => mem_span_of_mem hx))

theorem span_subset_of_subset {R : Subalgebra vk.integer K} {T : Set K} (hT : T ⊆ R) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R T ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R T at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hT hy
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx =>
    have e : a • x = (a : K) * x := by simp [Algebra.smul_def]
    rw [e]
    exact R.mul_mem a.2 hx

theorem span_singleton_one {R : Subalgebra vk.integer K} : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {1} = (R : Set K) := by
  apply Set.Subset.antisymm (span_subset_of_subset (by simpa using R.one_mem))
  intro x hx
  exact mem_span_singleton_iff_exists_eq_mul.2 ⟨x, hx, (mul_one x).symm⟩

theorem span_coe_eq_of_le {R S : Subalgebra vk.integer K} (h : R ≤ S) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span S (R : Set K) = (S : Set K) := by
  apply Set.Subset.antisymm (span_subset_of_subset (fun x hx => h hx))
  rw [← span_singleton_one]
  exact span_mono (by simpa using R.one_mem)

theorem radical_subset_radical_of_le {R ξ : Subalgebra vk.integer K} (h : R ≤ ξ) {S : Set K} : radical R S ⊆ radical ξ S := by
  rintro f ⟨hf, n, hn⟩
  exact ⟨h hf, n, span_subset_span_of_le h hn⟩

theorem add_mem_radical_singleton {R : Subalgebra vk.integer K} {m x y : K} (hm : m ∈ R) (hx : x ∈ radical R {m}) (hy : y ∈ radical R {m}) :
    x + y ∈ radical R {m} := by
  obtain ⟨hxR, a, ha⟩ := hx
  obtain ⟨hyR, b, hb⟩ := hy
  set I : Ideal R := Ideal.span {(⟨m, hm⟩ : R)}
  have key : ∀ (z : K) (hz : z ∈ R) (n : ℕ), z ^ n ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {m} → (⟨z, hz⟩ : R) ^ n ∈ I := by
    intro z hz n hn
    obtain ⟨r, hr⟩ := mem_span_singleton_iff_exists_mul_eq.1 hn
    refine Ideal.mem_span_singleton'.2 ⟨r, Subtype.ext ?_⟩
    simp [hr]
  have h1 : (⟨x, hxR⟩ : R) ∈ I.radical := ⟨a, key x hxR a ha⟩
  have h2 : (⟨y, hyR⟩ : R) ∈ I.radical := ⟨b, key y hyR b hb⟩
  obtain ⟨n, hn⟩ := I.radical.add_mem h1 h2
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hn
  refine ⟨R.add_mem hxR hyR, n, mem_span_singleton_iff_exists_mul_eq.2 ⟨r, ?_⟩⟩
  have hv := congrArg Subtype.val hr
  simpa using hv

theorem mul_mem_radical_singleton {R : Subalgebra vk.integer K} {m x : K} (r : R) (hx : x ∈ radical R {m}) : (r : K) * x ∈ radical R {m} := by
  obtain ⟨hxR, a, ha⟩ := hx
  refine ⟨R.mul_mem r.2 hxR, a, ?_⟩
  obtain ⟨s, hs⟩ := mem_span_singleton_iff_exists_mul_eq.1 ha
  refine mem_span_singleton_iff_exists_mul_eq.2 ⟨r ^ a * s, ?_⟩
  rw [mul_pow, ← hs]
  push_cast
  ring

theorem span_subset_radical_singleton {R : Subalgebra vk.integer K} {m : K} (hm : m ∈ R) {S : Set K} (hS : S ⊆ radical R {m}) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S ⊆ radical R {m} := by
  intro x hx
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact ⟨R.zero_mem, 1, by simp [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span]⟩
  | add a b _ _ ha hb => exact add_mem_radical_singleton hm ha hb
  | smul r a _ ha => exact mul_mem_radical_singleton r ha

theorem mul_mem_monomials {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} {m m' : K} (hm : m ∈ monomials π R) (hm' : m' ∈ monomials π R) :
    m * m' ∈ monomials π R := by
  refine ⟨R.mul_mem hm.1 hm'.1, mul_ne_zero hm.2.1 hm'.2.1, fun f hf => ?_⟩
  obtain ⟨hfR, a, ha⟩ := hm.2.2 hf
  obtain ⟨-, b, hb⟩ := hm'.2.2 hf
  obtain ⟨r, hr⟩ := mem_span_singleton_iff_exists_mul_eq.1 ha
  obtain ⟨s, hs⟩ := mem_span_singleton_iff_exists_mul_eq.1 hb
  exact ⟨hfR, a + b, mem_span_singleton_iff_exists_mul_eq.2 ⟨r * s, by rw [pow_add, ← hr, ← hs]; push_cast; ring⟩⟩

theorem pow_mem_monomials {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} {m : K} (hm : m ∈ monomials π R) (h1 : (1 : K) ∈ monomials π R)
    (n : ℕ) : m ^ n ∈ monomials π R := by
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ]
    exact mul_mem_monomials ih hm

theorem idealMul_apply_of_eq_span {I J : IdealSheaf vk K} {z : Subalgebra vk.integer K} {G H : Set K} (hI : I z = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span z G) (hJ : J z = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span z H) :
    idealMul I J z = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span z (G * H) := by
  unfold idealMul
  apply Set.Subset.antisymm
  · apply span_subset_span_of_subset
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rw [hI] at ha
    rw [hJ] at hb
    unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span at *
    rw [← span_mul_span]
    exact mul_mem_mul ha hb
  · apply span_subset_span_of_subset
    rintro _ ⟨a, ha, b, hb, rfl⟩
    apply mem_span_of_mem
    exact ⟨a, by rw [hI]; exact mem_span_of_mem ha, b, by rw [hJ]; exact mem_span_of_mem hb, rfl⟩

theorem idealAdd_apply_of_eq_span {I J : IdealSheaf vk K} {z : Subalgebra vk.integer K} {G H : Set K} (hI : I z = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span z G) (hJ : J z = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span z H) :
    idealAdd I J z = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span z (G ∪ H) := by
  unfold idealAdd
  rw [hI, hJ]
  apply Set.Subset.antisymm
  · apply span_subset_span_of_subset
    rintro x (hx | hx)
    · exact span_mono Set.subset_union_left hx
    · exact span_mono Set.subset_union_right hx
  · apply span_mono
    rintro x (hx | hx)
    · exact Or.inl (mem_span_of_mem hx)
    · exact Or.inr (mem_span_of_mem hx)
end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.StableIdealHomogeneousComponents

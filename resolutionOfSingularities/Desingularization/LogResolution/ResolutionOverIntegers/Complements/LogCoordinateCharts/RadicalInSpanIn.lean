import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.SncAtOfUnitIdeal
open scoped BigOperators
open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

lemma withBot_eq_of_add_one_eq_succ {a : WithBot ℕ∞} {n : ℕ} (h : a + 1 = ((n + 1 : ℕ) : WithBot ℕ∞)) :
    a = ((n : ℕ) : WithBot ℕ∞) := by
  induction a using WithBot.recBotCoe with
  | bot => rw [WithBot.bot_add] at h; exact absurd h WithBot.bot_ne_coe
  | coe b =>
    induction b using ENat.recTopCoe with
    | top =>
      exfalso
      rw [← WithBot.coe_one, ← WithBot.coe_add, top_add, ← WithBot.coe_natCast] at h
      have h2 := WithBot.coe_injective h
      exact ENat.top_ne_natCast (n + 1) (by exact_mod_cast h2)
    | coe m =>
      have h' : ((m + 1 : ℕ) : WithBot ℕ∞) = ((n + 1 : ℕ) : WithBot ℕ∞) := by
        rw [← h]; push_cast; rfl
      have : m + 1 = n + 1 := by exact_mod_cast h'
      have hm : m = n := by omega
      subst hm; rfl

def indicesExcept {c : ℕ} (i₀ : Fin c) : Fin (c - 1) → Fin c := fun j =>
  Fin.cast (by have := i₀.2; omega) (Fin.succAbove (Fin.cast (by have := i₀.2; omega) i₀ : Fin (c - 1 + 1)) j)

lemma exists_indicesExcept_eq_of_ne {c : ℕ} (i₀ : Fin c) (j : Fin c) (hj : j ≠ i₀) : ∃ j', indicesExcept i₀ j' = j := by
  have hne : (Fin.cast (by have := i₀.2; omega) j : Fin (c - 1 + 1)) ≠
      Fin.cast (by have := i₀.2; omega) i₀ := by
    intro h; apply hj; apply Fin.ext; have := congrArg Fin.val h; simpa using this
  obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hne
  refine ⟨j', Fin.ext ?_⟩
  have := congrArg Fin.val hj'
  simpa [indicesExcept] using this

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

lemma mem_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') {S : Set K} {z : K} (hz : z ∈ spanIn R S) :
    z ∈ spanIn R' S := by
  unfold spanIn at hz ⊢
  induction hz using Submodule.span_induction with
  | mem s hs => exact Submodule.subset_span hs
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul r a _ ha =>
    have := Submodule.smul_mem _ (⟨r, h r.2⟩ : R') ha
    rwa [Subalgebra.smul_def] at this ⊢

lemma spanIn_spanIn {R : Subalgebra k K} {S : Set K} : spanIn R (spanIn R S) = spanIn R S := by
  unfold spanIn; rw [Submodule.span_eq]

lemma mem_spanIn_singleton_iff {R : Subalgebra k K} {a z : K} : z ∈ spanIn R {a} ↔ ∃ r ∈ R, z = r * a := by
  unfold spanIn; rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r, r.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩

lemma radicalIn_spanIn {R : Subalgebra k K} {S : Set K} : radicalIn R (spanIn R S) = radicalIn R S := by
  unfold radicalIn; rw [spanIn_spanIn]

lemma radicalIn_singleton_eq_of_pow_mem {R : Subalgebra k K} {a b : K} (na nb : ℕ) (ha : a ^ na ∈ spanIn R {b})
    (hb : b ^ nb ∈ spanIn R {a}) : radicalIn R {a} = radicalIn R {b} := by
  have key : ∀ {a b : K} (n : ℕ), a ^ n ∈ spanIn R {b} → radicalIn R {a} ⊆ radicalIn R {b} := by
    intro a b n hab f ⟨hf, m, hm⟩
    obtain ⟨r, hr, hre⟩ := mem_spanIn_singleton_iff.1 hm
    obtain ⟨s, hs, hse⟩ := mem_spanIn_singleton_iff.1 hab
    refine ⟨hf, m * n, mem_spanIn_singleton_iff.2 ⟨r ^ n * s, mul_mem (pow_mem hr n) hs, ?_⟩⟩
    rw [pow_mul, hre, mul_pow, hse, mul_assoc]
  exact le_antisymm (key na ha) (key nb hb)

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing

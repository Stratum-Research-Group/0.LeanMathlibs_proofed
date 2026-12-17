import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GluedSumIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SeenLocusAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GluedSumIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Set
open scoped Pointwise
universe u
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]

abbrev stalkSpan (I : IdealSheaf Λ K) (R : Subalgebra Λ K) : Submodule R K := Submodule.span R (I R)

theorem idealMul_apply (I J : IdealSheaf Λ K) (R : Subalgebra Λ K) :
    idealMul I J R = ((stalkSpan I R * stalkSpan J R : Submodule R K) : Set K) := by
  unfold idealMul spanIn stalkSpan
  rw [NormSphereGermAxioms.setOf_exists_mul_eq_mul, Submodule.span_mul_span]

theorem idealAdd_apply (I J : IdealSheaf Λ K) (R : Subalgebra Λ K) :
    idealAdd I J R = ((stalkSpan I R ⊔ stalkSpan J R : Submodule R K) : Set K) := by
  unfold idealAdd spanIn stalkSpan
  rw [Submodule.span_union]

theorem idealPow_apply (I : IdealSheaf Λ K) (n : ℕ) (R : Subalgebra Λ K) :
    idealPow I n R = ((stalkSpan I R ^ n : Submodule R K) : Set K) := rfl

theorem span_coe_submodule {R : Subalgebra Λ K} (N : Submodule R K) : Submodule.span R (N : Set K) = N :=
  Submodule.span_eq N

theorem stalkSpan_idealMul (I J : IdealSheaf Λ K) (R : Subalgebra Λ K) : stalkSpan (idealMul I J) R = stalkSpan I R * stalkSpan J R := by
  unfold stalkSpan
  rw [idealMul_apply, span_coe_submodule]

theorem stalkSpan_idealAdd (I J : IdealSheaf Λ K) (R : Subalgebra Λ K) : stalkSpan (idealAdd I J) R = stalkSpan I R ⊔ stalkSpan J R := by
  unfold stalkSpan
  rw [idealAdd_apply, span_coe_submodule]

theorem stalkSpan_idealPow (I : IdealSheaf Λ K) (n : ℕ) (R : Subalgebra Λ K) : stalkSpan (idealPow I n) R = stalkSpan I R ^ n := by
  unfold stalkSpan
  rw [idealPow_apply, span_coe_submodule]

theorem coe_stalkSpan_pullback (X : PointSpace Λ K) (J : IdealSheaf Λ K) (R : Subalgebra Λ K) :
    ((stalkSpan (pullback X J) R : Submodule R K) : Set K) = pullback X J R := by
  unfold stalkSpan pullback spanIn
  rw [Submodule.span_eq]

theorem spanIn_eq_span (R : Subalgebra Λ K) (S : Set K) :
    spanIn R S = ((Submodule.span R S : Submodule R K) : Set K) := rfl

theorem mem_spanIn_singleton {R : Subalgebra Λ K} {g x : K} : x ∈ spanIn R {g} ↔ ∃ c ∈ R, x = c * g := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, c.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩

theorem span_singleton_mul_span_singleton {R : Subalgebra Λ K} (a b : K) :
    (Submodule.span R {a} * Submodule.span R {b} : Submodule R K) = Submodule.span R {a * b} := by
  rw [Submodule.span_mul_span, Set.singleton_mul_singleton]

theorem span_singleton_pow {R : Subalgebra Λ K} (a : K) (n : ℕ) :
    (Submodule.span R {a} ^ n : Submodule R K) = Submodule.span R {a ^ n} := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Submodule.one_eq_span]
  | succ n ih => rw [pow_succ, ih, span_singleton_mul_span_singleton, pow_succ]

theorem eq_span_singleton_of_dominates {S R : Subalgebra Λ K} (hd : Dominates R S) {N : Submodule S K} {g f : K}
    (hN : N = Submodule.span S {g}) (hg : g ≠ 0) (hf : f ∈ N) (hsub : ∀ x ∈ N, x ∈ spanIn R {f}) :
    N = Submodule.span S {f} := by
  have hgN : g ∈ N := by
    rw [hN]
    exact Submodule.subset_span rfl
  obtain ⟨u, hu, hgu⟩ := mem_spanIn_singleton.1 (hsub g hgN)
  have hf' : f ∈ spanIn S {g} := by
    rw [spanIn_eq_span, ← hN]
    exact hf
  obtain ⟨t, ht, hft⟩ := mem_spanIn_singleton.1 hf'
  have hut : u * t = 1 := by
    have h1 : g = (u * t) * g := by rw [mul_assoc, ← hft, ← hgu]
    have h2 : (u * t - 1) * g = 0 := by rw [sub_mul, ← h1, one_mul, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hg)
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp at hut
  have htinv : t⁻¹ = u := by
    rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ ht0]
    exact hut
  have hUS : IsUnitIn S t := by
    by_contra hn
    have h3 := hd.2 ⟨ht, hn⟩
    exact h3.2 ⟨hd.1 ht, ht0, by rw [htinv]; exact hu⟩
  have hg' : g = t⁻¹ * f := by rw [hft, ← mul_assoc, inv_mul_cancel₀ ht0, one_mul]
  apply le_antisymm
  · rw [hN, Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, hg']
    have h4 := Submodule.smul_mem (Submodule.span S ({f} : Set K)) (⟨t⁻¹, hUS.2.2⟩ : S)
      (Submodule.subset_span rfl)
    rwa [Subalgebra.smul_def, smul_eq_mul] at h4
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact hf

theorem eq_span_singleton_of_mul_mem {S : Subalgebra Λ K} {N : Submodule S K} {b c : K} (hb : b ∈ N) (hc : c ≠ 0)
    (h : ∀ x ∈ N, x * c ∈ spanIn S {b * c}) : N = Submodule.span S {b} := by
  apply le_antisymm
  · intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_spanIn_singleton.1 (h x hx)
    have hx' : x = s * b := by
      have h2 : (x - s * b) * c = 0 := by rw [sub_mul, hxs, mul_assoc, sub_self]
      exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hc)
    exact mem_spanIn_singleton.2 ⟨s, hs, hx'⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact hb

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GluedSumIdeal

import Mathlib
namespace Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite
universe u
open MvPolynomial
open scoped Pointwise

theorem exists_eq_pow_of_mem_adjoin_X_pow {k : Type u} [Field k] (s q n : ℕ) [ExpChar k q] [PerfectRing k q]
    (r : MvPolynomial (Fin s) k)
    (hr : r ∈ Algebra.adjoin k (Set.range fun i : Fin s => (X i : MvPolynomial (Fin s) k) ^ q ^ n)) :
    ∃ a : MvPolynomial (Fin s) k, r = a ^ q ^ n := by
  have : ExpChar (MvPolynomial (Fin s) k) q :=
    expChar_of_injective_algebraMap (MvPolynomial.C_injective _ _) q
  induction hr using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨X i, rfl⟩
  | algebraMap c =>
    obtain ⟨d, rfl⟩ := (bijective_iterateFrobenius k q n).2 c
    exact ⟨C d, by rw [iterateFrobenius_def, map_pow, MvPolynomial.algebraMap_eq]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, (add_pow_expChar_pow a b q n).symm⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a * b, (mul_pow a b _).symm⟩

theorem finite_over_adjoin_X_pow {k : Type u} [Field k] (s Q : ℕ) (hQ : 0 < Q) :
    Module.Finite (Algebra.adjoin k (Set.range fun i : Fin s => (X i : MvPolynomial (Fin s) k) ^ Q))
      (MvPolynomial (Fin s) k) := by
  set R0 := Algebra.adjoin k (Set.range fun i : Fin s => (X i : MvPolynomial (Fin s) k) ^ Q)
  have hint : ∀ x ∈ Set.range (X : Fin s → MvPolynomial (Fin s) k), IsIntegral R0 x := by
    rintro _ ⟨i, rfl⟩
    refine ⟨Polynomial.X ^ Q - Polynomial.C ⟨X i ^ Q, Algebra.subset_adjoin ⟨i, rfl⟩⟩,
      Polynomial.monic_X_pow_sub_C _ hQ.ne', ?_⟩
    simp
  have htop : Algebra.adjoin R0 (Set.range (X : Fin s → MvPolynomial (Fin s) k)) = ⊤ := by
    rw [eq_top_iff]
    intro p _
    have hp : p ∈ Algebra.adjoin k (Set.range (X : Fin s → MvPolynomial (Fin s) k)) := by
      rw [MvPolynomial.adjoin_range_X]; trivial
    have hle : Algebra.adjoin k (Set.range (X : Fin s → MvPolynomial (Fin s) k)) ≤
        (Algebra.adjoin R0 (Set.range (X : Fin s → MvPolynomial (Fin s) k))).restrictScalars k :=
      Algebra.adjoin_le Algebra.subset_adjoin
    exact hle hp
  refine ⟨?_⟩
  rw [← Algebra.top_toSubmodule, ← htop]
  exact fg_adjoin_of_finite (Set.finite_range _) hint

theorem exists_finset_span_of_pow_mem_span {k K : Type u} [Field k] [Field K] [Algebra k K] [PerfectField k] (s : ℕ)
    [Algebra (MvPolynomial (Fin s) k) K] [IsScalarTower k (MvPolynomial (Fin s) k) K]
    (q n : ℕ) [ExpChar k q] (G : Finset K) (N : Submodule (MvPolynomial (Fin s) k) K)
    (hN : ∀ x ∈ N, x ^ q ^ n ∈ Submodule.span (MvPolynomial (Fin s) k) (G : Set K)) :
    ∃ Y : Finset K, (Y : Set K) ⊆ N ∧ N ≤ Submodule.span (MvPolynomial (Fin s) k) (Y : Set K) := by
  classical
  have hQ : 0 < q ^ n := pow_pos (expChar_pos k q) n
  have : ExpChar K q := expChar_of_injective_algebraMap (algebraMap k K).injective q
  let R0 := Algebra.adjoin k (Set.range fun i : Fin s => (X i : MvPolynomial (Fin s) k) ^ q ^ n)
  have : Module.Finite R0 (MvPolynomial (Fin s) k) := finite_over_adjoin_X_pow s _ hQ
  have : IsNoetherianRing R0 := by
    have : Algebra.FiniteType k R0 :=
      (Subalgebra.fg_iff_finiteType R0).1 (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)
    exact Algebra.FiniteType.isNoetherianRing k R0
  obtain ⟨B, hB⟩ := Module.Finite.fg_top (R := R0) (M := MvPolynomial (Fin s) k)
  have hM : (Submodule.span (MvPolynomial (Fin s) k) (G : Set K)).restrictScalars R0 =
      Submodule.span R0 ((B : Set (MvPolynomial (Fin s) k)) • (G : Set K)) :=
    (Submodule.span_smul_of_span_eq_top hB _).symm
  have hfin : ((B : Set (MvPolynomial (Fin s) k)) • (G : Set K)).Finite :=
    B.finite_toSet.smul G.finite_toSet
  have hpow : ∀ r : R0, ∃ a : MvPolynomial (Fin s) k,
      algebraMap R0 K r = algebraMap (MvPolynomial (Fin s) k) K a ^ q ^ n := fun r => by
    obtain ⟨a, ha⟩ := exists_eq_pow_of_mem_adjoin_X_pow s q n (r : MvPolynomial (Fin s) k) r.2
    refine ⟨a, ?_⟩
    rw [IsScalarTower.algebraMap_apply R0 (MvPolynomial (Fin s) k) K,
      show algebraMap R0 (MvPolynomial (Fin s) k) r = (r : MvPolynomial (Fin s) k) from rfl, ha,
      map_pow]
  let W : Submodule R0 K :=
    { carrier := {y | ∃ x ∈ N, y = x ^ q ^ n}
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, N.add_mem hx hy, (add_pow_expChar_pow x y q n).symm⟩
      zero_mem' := ⟨0, N.zero_mem, (zero_pow hQ.ne').symm⟩
      smul_mem' := by
        rintro r _ ⟨x, hx, rfl⟩
        obtain ⟨a, ha⟩ := hpow r
        refine ⟨a • x, N.smul_mem a hx, ?_⟩
        rw [Algebra.smul_def, Algebra.smul_def, ha, mul_pow] }
  have hWle : W ≤ Submodule.span R0 ((B : Set (MvPolynomial (Fin s) k)) • (G : Set K)) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← hM]
    exact hN x hx
  have hWfg : W.FG := by
    have := isNoetherian_of_fg_of_noetherian
      (Submodule.span R0 ((B : Set (MvPolynomial (Fin s) k)) • (G : Set K)))
      (Submodule.fg_span hfin)
    exact isNoetherian_submodule.1 this W hWle
  obtain ⟨T0, hT0⟩ := hWfg
  have hT : ∀ t : (T0 : Set K), ∃ x ∈ N, (t : K) = x ^ q ^ n := fun t => by
    have : (t : K) ∈ W := hT0 ▸ Submodule.subset_span t.2
    exact this
  choose f hfN hf using hT
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · intro y hy
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hy
    obtain ⟨t, rfl⟩ := hy
    exact hfN t
  · intro x hx
    have hxW : x ^ q ^ n ∈ W := ⟨x, hx, rfl⟩
    rw [← hT0] at hxW
    have key : ∀ z ∈ Submodule.span R0 (T0 : Set K), ∃ w ∈ Submodule.span (MvPolynomial (Fin s) k)
        ((Finset.univ.image f : Finset K) : Set K), z = w ^ q ^ n := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz => exact ⟨f ⟨z, hz⟩, Submodule.subset_span (by simp), hf ⟨z, hz⟩⟩
      | zero => exact ⟨0, Submodule.zero_mem _, (zero_pow hQ.ne').symm⟩
      | add z z' _ _ h h' =>
        obtain ⟨w, hw, rfl⟩ := h
        obtain ⟨w', hw', rfl⟩ := h'
        exact ⟨w + w', Submodule.add_mem _ hw hw', (add_pow_expChar_pow w w' q n).symm⟩
      | smul r z _ h =>
        obtain ⟨w, hw, rfl⟩ := h
        obtain ⟨a, ha⟩ := hpow r
        exact ⟨a • w, Submodule.smul_mem _ a hw,
          by rw [Algebra.smul_def, Algebra.smul_def, ha, mul_pow]⟩
    obtain ⟨w, hw, hxw⟩ := key _ hxW
    have : x = w := iterateFrobenius_inj K q n (by simpa [iterateFrobenius_def] using hxw)
    exact this ▸ hw

end Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite

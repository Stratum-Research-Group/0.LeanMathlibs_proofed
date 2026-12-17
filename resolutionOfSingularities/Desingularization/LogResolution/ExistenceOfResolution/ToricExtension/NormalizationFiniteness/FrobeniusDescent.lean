import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFiniteness.FrobeniusDescent
section
universe u
open MvPolynomial
open scoped Pointwise

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFiniteness.exists_eq_pow_of_mem_adjoin_X_pow {k : Type u} [Field k] (s q n : ℕ) [ExpChar k q] [PerfectRing k q]
    (r : MvPolynomial (Fin s) k)
    (hr : r ∈ Algebra.adjoin k (Set.range fun i : Fin s => (X i : MvPolynomial (Fin s) k) ^ q ^ n)) :
    ∃ a : MvPolynomial (Fin s) k, r = a ^ q ^ n := by
  classical
  have : ExpChar (MvPolynomial (Fin s) k) q :=
    expChar_of_injective_algebraMap (algebraMap k (MvPolynomial (Fin s) k)).injective q
  induction hr using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨X i, rfl⟩
  | algebraMap c =>
    refine ⟨C ((iterateFrobeniusEquiv k q n).symm c), ?_⟩
    rw [MvPolynomial.algebraMap_eq, ← map_pow, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply,
      RingEquiv.apply_symm_apply]
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, (add_pow_expChar_pow a b q n).symm⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a * b, (mul_pow a b _).symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFiniteness.finite_over_adjoin_X_pow {k : Type u} [Field k] (s Q : ℕ) (hQ : 0 < Q) :
    Module.Finite (Algebra.adjoin k (Set.range fun i : Fin s => (X i : MvPolynomial (Fin s) k) ^ Q))
      (MvPolynomial (Fin s) k) := by
  classical
  have hint : ∀ x ∈ Set.range (X : Fin s → MvPolynomial (Fin s) k),
      IsIntegral (Algebra.adjoin k (Set.range fun i : Fin s => (X i : MvPolynomial (Fin s) k) ^ Q)) x := by
    rintro _ ⟨i, rfl⟩
    refine IsIntegral.of_pow hQ ?_
    have hmem : (X i : MvPolynomial (Fin s) k) ^ Q ∈
        Algebra.adjoin k (Set.range fun i : Fin s => (X i : MvPolynomial (Fin s) k) ^ Q) :=
      Algebra.subset_adjoin ⟨i, rfl⟩
    exact isIntegral_algebraMap (x := (⟨_, hmem⟩ :
      Algebra.adjoin k (Set.range fun i : Fin s => (X i : MvPolynomial (Fin s) k) ^ Q)))
  have hfg := fg_adjoin_of_finite (Set.finite_range _) hint
  have htop : Algebra.adjoin (Algebra.adjoin k (Set.range fun i : Fin s => (X i : MvPolynomial (Fin s) k) ^ Q))
      (Set.range (X : Fin s → MvPolynomial (Fin s) k)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Algebra.adjoin k (Set.range (X : Fin s → MvPolynomial (Fin s) k)) := by
      rw [MvPolynomial.adjoin_range_X]; trivial
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | algebraMap c =>
      rw [IsScalarTower.algebraMap_apply k (Algebra.adjoin k (Set.range fun i : Fin s => (X i : MvPolynomial (Fin s) k) ^ Q))]
      exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => exact add_mem (hx trivial) (hy trivial)
    | mul x y _ _ hx hy => exact mul_mem (hx trivial) (hy trivial)
  rw [htop, Algebra.top_toSubmodule] at hfg
  exact Module.finite_def.mpr hfg

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFiniteness.frobenius_descent {k K : Type u} [Field k] [Field K] [Algebra k K] [PerfectField k] (s : ℕ)
    [Algebra (MvPolynomial (Fin s) k) K] [IsScalarTower k (MvPolynomial (Fin s) k) K]
    (q n : ℕ) [ExpChar k q] (G : Finset K) (N : Submodule (MvPolynomial (Fin s) k) K)
    (hN : ∀ x ∈ N, x ^ q ^ n ∈ Submodule.span (MvPolynomial (Fin s) k) (G : Set K)) :
    ∃ Y : Finset K, (Y : Set K) ⊆ N ∧ N ≤ Submodule.span (MvPolynomial (Fin s) k) (Y : Set K) := by
  classical
  have : ExpChar K q := expChar_of_injective_algebraMap (algebraMap k K).injective q
  have : PerfectRing k q := PerfectField.toPerfectRing q
  have hpos : 0 < q ^ n := pow_pos (expChar_pos k q) n
  set A := Algebra.adjoin k (Set.range fun i : Fin s => (X i : MvPolynomial (Fin s) k) ^ q ^ n)
  have : Module.Finite A (MvPolynomial (Fin s) k) := finite_over_adjoin_X_pow s (q ^ n) hpos
  have : IsNoetherianRing A := isNoetherianRing_of_fg (Subalgebra.fg_def.mpr ⟨_, Set.finite_range _, rfl⟩)
  set M : Submodule A K := (Submodule.span (MvPolynomial (Fin s) k) (G : Set K)).restrictScalars A
  have hMfg : M.FG := (Submodule.fg_span G.finite_toSet).restrictScalars
  have : IsNoetherian A M := isNoetherian_of_fg_of_noetherian M hMfg
  let P : Submodule A K :=
    { carrier := (fun x => x ^ q ^ n) '' (N : Set K)
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, N.add_mem hx hy, add_pow_expChar_pow x y q n⟩
      zero_mem' := ⟨0, N.zero_mem, zero_pow hpos.ne'⟩
      smul_mem' := by
        rintro a _ ⟨x, hx, rfl⟩
        obtain ⟨r, hr⟩ := exists_eq_pow_of_mem_adjoin_X_pow s q n (a : MvPolynomial (Fin s) k) a.2
        refine ⟨r • x, N.smul_mem r hx, ?_⟩
        show (r • x) ^ q ^ n = (a : MvPolynomial (Fin s) k) • x ^ q ^ n
        rw [hr, Algebra.smul_def, Algebra.smul_def, mul_pow, map_pow] }
  have hPM : P ≤ M := by
    rintro _ ⟨x, hx, rfl⟩
    exact hN x hx
  obtain ⟨T, hT⟩ := isNoetherian_submodule.mp ‹IsNoetherian A M› P hPM
  have hTP : ∀ t ∈ T, ∃ x ∈ N, x ^ q ^ n = t := by
    intro t ht
    have h : t ∈ P := by rw [← hT]; exact Submodule.subset_span ht
    obtain ⟨x, hx, hx'⟩ := h
    exact ⟨x, hx, hx'⟩
  choose y hyN hy using hTP
  refine ⟨T.attach.image fun t => y t.1 t.2, ?_, ?_⟩
  · rw [Finset.coe_image]
    rintro _ ⟨t, -, rfl⟩
    exact hyN t.1 t.2
  · intro x hx
    have hxP : x ^ q ^ n ∈ Submodule.span A (T : Set K) := by rw [hT]; exact ⟨x, hx, rfl⟩
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.mp hxP
    have hroot : ∀ t, ∃ r : MvPolynomial (Fin s) k, ((f t : A) : MvPolynomial (Fin s) k) = r ^ q ^ n :=
      fun t => exists_eq_pow_of_mem_adjoin_X_pow s q n _ (f t).2
    choose r hr using hroot
    have key : iterateFrobenius K q n (∑ t ∈ T.attach, r t.1 • y t.1 t.2) = iterateFrobenius K q n x := by
      rw [iterateFrobenius_def q n x, ← hf, map_sum, ← Finset.sum_attach T]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [iterateFrobenius_def, Algebra.smul_def, mul_pow, ← map_pow, ← hr, hy, ← Algebra.smul_def]
      rfl
    rw [← (iterateFrobenius K q n).injective key]
    refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    rw [Finset.coe_image]
    exact ⟨t, Finset.mem_coe.mpr (Finset.mem_attach _ _), rfl⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFiniteness.FrobeniusDescent

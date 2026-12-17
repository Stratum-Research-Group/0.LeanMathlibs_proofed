import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CohenRingEmbeddedResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.FrobeniusFiniteIntegralClosure
universe u
open MvPolynomial
open scoped Pointwise

theorem iterateFrobenius_finite_of_frobenius_finite {k : Type u} [CommRing k] (q : ℕ) [ExpChar k q]
    (hF : (frobenius k q).Finite) : ∀ n, (iterateFrobenius k q n).Finite
  | 0 => by
    have e : iterateFrobenius k q 0 = RingHom.id k := by ext x; simp
    rw [e]; exact RingHom.Finite.id k
  | n + 1 => by
    have e : iterateFrobenius k q (n + 1) = (frobenius k q).comp (iterateFrobenius k q n) := by
      ext x; simp only [iterateFrobenius_def, RingHom.comp_apply, frobenius_def, pow_succ, pow_mul]
    rw [e]; exact hF.comp (iterateFrobenius_finite_of_frobenius_finite q hF n)

theorem isFrobeniusFinite_of_isPBasis (p : ℕ) [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {e : ℕ} {s : Fin e → κ}
    (hs : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasis p s) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsFrobeniusFinite p κ := by
  have h1 : frobenius κ p = (frobenius κ p).fieldRange.subtype.comp (frobenius κ p).rangeRestrictField := by
    ext x; rfl
  have h2 : Module.Finite (frobenius κ p).fieldRange κ :=
    Module.Finite.of_fg_top ⟨(Set.finite_range _).toFinset, by simpa using hs.2⟩
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsFrobeniusFinite
  rw [h1]
  exact ((RingHom.finite_algebraMap (A := (frobenius κ p).fieldRange) (B := κ)).2 h2).comp
    (RingHom.Finite.of_surjective _ (RingHom.rangeRestrictField_bijective _).2)

theorem finite_mvPolynomial_over_range_iterateFrobenius {k : Type u} [Field k] (s q n : ℕ) [ExpChar k q]
    [ExpChar (MvPolynomial (Fin s) k) q] (hF : (iterateFrobenius k q n).Finite) :
    Module.Finite (iterateFrobenius (MvPolynomial (Fin s) k) q n).range (MvPolynomial (Fin s) k) := by
  classical
  set R0 := (iterateFrobenius (MvPolynomial (Fin s) k) q n).range with hR0
  have hQ : 0 < q ^ n := pow_pos (expChar_pos k q) n
  have hmem : ∀ a : MvPolynomial (Fin s) k, a ^ q ^ n ∈ R0 := fun a => ⟨a, iterateFrobenius_def q n a⟩
  have : Algebra.IsIntegral R0 (MvPolynomial (Fin s) k) := ⟨fun a =>
    ⟨Polynomial.X ^ (q ^ n) - Polynomial.C ⟨a ^ q ^ n, hmem a⟩, Polynomial.monic_X_pow_sub_C _ hQ.ne', by simp; exact sub_self _⟩⟩
  set R1 := (iterateFrobenius k q n).fieldRange with hR1
  have h1 : iterateFrobenius k q n = R1.subtype.comp (iterateFrobenius k q n).rangeRestrictField := by
    ext x; rfl
  have hF2 : (R1.subtype.comp (iterateFrobenius k q n).rangeRestrictField).Finite := by rw [← h1]; exact hF
  have : Module.Finite R1 k :=
    (RingHom.finite_algebraMap (A := R1) (B := k)).1 (RingHom.Finite.of_comp_finite hF2)
  obtain ⟨b, hb⟩ := Module.Finite.fg_top (R := R1) (M := k)
  set S : Set (MvPolynomial (Fin s) k) := Set.range (fun x : b => C (x : k)) ∪ Set.range X with hS
  have hC : ∀ c : k, C c ∈ Algebra.adjoin R0 S := by
    intro c
    have hc : c ∈ Submodule.span R1 (b : Set k) := hb ▸ Submodule.mem_top
    obtain ⟨g, -, rfl⟩ := Submodule.mem_span_finset.1 hc
    rw [map_sum]
    refine Subalgebra.sum_mem _ (fun i hi => ?_)
    obtain ⟨a, ha⟩ := (g i).2
    have e : g i • i = a ^ q ^ n * i := by
      show (g i : k) * i = _
      rw [← ha, iterateFrobenius_def]
    rw [e, map_mul, map_pow]
    refine Subalgebra.mul_mem _ ?_ (Algebra.subset_adjoin (Or.inl ⟨⟨i, hi⟩, rfl⟩))
    exact Subalgebra.algebraMap_mem (Algebra.adjoin R0 S) (⟨C a ^ q ^ n, hmem _⟩ : R0)
  have htop : Algebra.adjoin R0 S = ⊤ := by
    rw [eq_top_iff]; intro f _
    exact MvPolynomial.induction_on f hC (fun f g hf hg => add_mem hf hg)
      (fun f i hf => mul_mem hf (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)))
  have : Algebra.FiniteType R0 (MvPolynomial (Fin s) k) := by
    refine ⟨⟨Finset.univ.image (fun x : b => C (x : k)) ∪ Finset.univ.image X, ?_⟩⟩
    simp only [Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact htop
  exact Algebra.IsIntegral.finite

theorem exists_finset_le_span_of_pow_mem_span {k K : Type u} [Field k] [Field K] [Algebra k K] (s : ℕ)
    [Algebra (MvPolynomial (Fin s) k) K] [IsScalarTower k (MvPolynomial (Fin s) k) K]
    (q n : ℕ) [ExpChar k q] (hF : (iterateFrobenius k q n).Finite) (G : Finset K)
    (N : Submodule (MvPolynomial (Fin s) k) K)
    (hN : ∀ x ∈ N, x ^ q ^ n ∈ Submodule.span (MvPolynomial (Fin s) k) (G : Set K)) :
    ∃ Y : Finset K, (Y : Set K) ⊆ N ∧ N ≤ Submodule.span (MvPolynomial (Fin s) k) (Y : Set K) := by
  classical
  have hQ : 0 < q ^ n := pow_pos (expChar_pos k q) n
  have : ExpChar K q := expChar_of_injective_algebraMap (algebraMap k K).injective q
  have : ExpChar (MvPolynomial (Fin s) k) q :=
    expChar_of_injective_algebraMap (MvPolynomial.C_injective _ _) q
  let R0 := (iterateFrobenius (MvPolynomial (Fin s) k) q n).range
  have : Module.Finite R0 (MvPolynomial (Fin s) k) := finite_mvPolynomial_over_range_iterateFrobenius s q n hF
  have : IsNoetherianRing R0 :=
    isNoetherianRing_of_surjective (MvPolynomial (Fin s) k) R0
      (iterateFrobenius (MvPolynomial (Fin s) k) q n).rangeRestrict
      (iterateFrobenius (MvPolynomial (Fin s) k) q n).rangeRestrict_surjective
  obtain ⟨B, hB⟩ := Module.Finite.fg_top (R := R0) (M := MvPolynomial (Fin s) k)
  have hM : (Submodule.span (MvPolynomial (Fin s) k) (G : Set K)).restrictScalars R0 =
      Submodule.span R0 ((B : Set (MvPolynomial (Fin s) k)) • (G : Set K)) :=
    (Submodule.span_smul_of_span_eq_top hB _).symm
  have hfin : ((B : Set (MvPolynomial (Fin s) k)) • (G : Set K)).Finite :=
    B.finite_toSet.smul G.finite_toSet
  have hpow : ∀ r : R0, ∃ a : MvPolynomial (Fin s) k,
      algebraMap R0 K r = algebraMap (MvPolynomial (Fin s) k) K a ^ q ^ n := fun r => by
    obtain ⟨x, a, ha⟩ := r
    refine ⟨a, ?_⟩
    rw [IsScalarTower.algebraMap_apply R0 (MvPolynomial (Fin s) k) K,
      show algebraMap R0 (MvPolynomial (Fin s) k) ⟨x, a, ha⟩ = x from rfl, ← ha, iterateFrobenius_def, map_pow]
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
    rw [← hM]; exact hN x hx
  have hWfg : W.FG := by
    have := isNoetherian_of_fg_of_noetherian
      (Submodule.span R0 ((B : Set (MvPolynomial (Fin s) k)) • (G : Set K))) (Submodule.fg_span hfin)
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
        obtain ⟨w, hw, rfl⟩ := h; obtain ⟨w', hw', rfl⟩ := h'
        exact ⟨w + w', Submodule.add_mem _ hw hw', (add_pow_expChar_pow w w' q n).symm⟩
      | smul r z _ h =>
        obtain ⟨w, hw, rfl⟩ := h; obtain ⟨a, ha⟩ := hpow r
        exact ⟨a • w, Submodule.smul_mem _ a hw, by rw [Algebra.smul_def, Algebra.smul_def, ha, mul_pow]⟩
    obtain ⟨w, hw, hxw⟩ := key _ hxW
    have : x = w := iterateFrobenius_inj K q n (by simpa [iterateFrobenius_def] using hxw)
    exact this ▸ hw

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.FrobeniusFiniteIntegralClosure

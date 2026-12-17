import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.ExponentSubmonoid
open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PowMulMonomialDecomposition Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.LogCoordinates

universe u

namespace LaurentMonomialStratum

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  simp [laurentMonomial, zpow_add, Finset.prod_mul_distrib]

theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_mem_nonUnits {R : Subalgebra k K} {πR : Set K} (C : LogCoordinatesFFinite R πR) {a : Fin C.r → ℤ} (ha : a ∈ C.Q)
    (h0 : a ≠ 0) : laurentMonomial C.e a ∈ Desingularization.LogRegularModels.nonUnits R := by
  rw [C.maxl]
  exact Submodule.subset_span (Or.inl ⟨a, ha, h0, rfl⟩)

theorem laurentMonomial_mem {R : Subalgebra k K} {πR : Set K} (C : LogCoordinatesFFinite R πR) {a : Fin C.r → ℤ} (ha : a ∈ C.Q) :
    laurentMonomial C.e a ∈ R := by
  by_cases h0 : a = 0
  · rw [h0, laurentMonomial_zero]
    exact R.one_mem
  · exact (laurentMonomial_mem_nonUnits C ha h0).1

theorem add_ne_zero_of_mem_monoid {R : Subalgebra k K} {πR : Set K} (C : LogCoordinatesFFinite R πR) {a b : Fin C.r → ℤ} (ha : a ∈ C.Q)
    (hb : b ∈ C.Q) (hb0 : b ≠ 0) : a + b ≠ 0 := by
  intro hab
  have hU : Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial C.e b) := by
    refine ⟨laurentMonomial_mem C hb, Units.ne_zero _, ?_⟩
    have : (laurentMonomial C.e b)⁻¹ = laurentMonomial C.e a := by
      rw [inv_eq_iff_eq_inv, eq_comm, inv_eq_of_mul_eq_one_left]
      rw [← laurentMonomial_add, add_comm, hab, laurentMonomial_zero]
    rw [this]
    exact laurentMonomial_mem C ha
  exact (laurentMonomial_mem_nonUnits C hb hb0).2 hU

end LaurentMonomialStratum

open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.LaurentMonomialStratum in
theorem freeCoordinatesEmptyOfMonomialRadical_of_monomialIsUnitMulLogMonomial (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hA : LogCoordPBasisTaylorIntegral k) (hMonomialIsUnitMulLogMonomial : MonomialIsUnitMulLogMonomial k) :
    FreeCoordinatesEmptyOfMonomialRadical k := by
  intro K _ _ π R hR C hsub
  by_contra hc
  obtain ⟨hprime, hchar⟩ := ringExpChar_prime_and_charP_of_fFiniteCharPos k K
  have : Fact (ringExpChar K).Prime := ⟨hprime⟩
  obtain ⟨hgen, hpb, -⟩ := hA K π R hR C
  have ht0 := ne_zero_of_isPBasis hpb
  set p := ringExpChar K with hp
  let j0 : Fin C.c := ⟨0, Nat.pos_of_ne_zero hc⟩
  have hyN : ∀ j, C.y j ∈ Desingularization.LogRegularModels.nonUnits R := fun j => by
    rw [C.maxl]
    exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  obtain ⟨-, m, hm⟩ := hsub (hyN j0)
  set q := p ^ m with hq
  have hqm : m < q := Nat.lt_pow_self hprime.one_lt
  have hq0 : 0 < q := by omega
  let X0 : Set K := {f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = laurentMonomial C.e a}
  have hsp : Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.nonUnits R ∩ Desingularization.LogRegularModels.monomials π R) ⊆ (Submodule.span R X0 : Set K) := by
    unfold Desingularization.LogRegularModels.spanIn
    refine Submodule.span_le.2 fun x hx => ?_
    obtain ⟨a, ha, hU⟩ := hMonomialIsUnitMulLogMonomial K π R hR C x hx.2
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [laurentMonomial_zero, div_one] at hU
      exact hx.1.2 hU
    have : x = (⟨x / laurentMonomial C.e a, hU.1⟩ : R) • laurentMonomial C.e a := by
      rw [Subalgebra.smul_def]
      exact (div_mul_cancel₀ x (Units.ne_zero _)).symm
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, ha0, rfl⟩)
  have hrepR := isSumOfPowMulMonomials_of_mem_closure ht0 R.toSubring (exponentSubmonoid C.Q C.c C.d) _
    (fun x hx => (eq_pow_or_eq_intMonomial_of_mem_generators (R : Set K) C.e C.Q C.y C.W p x hx).imp_left fun ⟨b, hb, h⟩ => ⟨b, hb, h⟩)
    (fun x hx => hgen (Subalgebra.mem_toSubring.1 hx)) m
  have hP0 : ∀ x ∈ Submodule.span R X0, ∃ s : Multiset (K × (Fin C.r ⊕ Fin C.c ⊕ Fin C.d → ℤ)),
      (∀ z ∈ s, z.1 ∈ R ∧ z.2 ∈ exponentSubmonoid C.Q C.c C.d ∧ (fun i => z.2 (Sum.inl i)) ≠ 0) ∧
      x = (s.map (powMulMonomial (logCoordinates C.e C.y C.W) q)).sum := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, ha0, rfl⟩ := hx
      refine ⟨{(1, Sum.elim a 0)}, fun z hz => ?_, ?_⟩
      · rw [Multiset.mem_singleton] at hz
        subst hz
        exact ⟨R.one_mem, ⟨ha, fun j => by simp⟩, ha0⟩
      · simp [powMulMonomial, intMonomial_logCoordinates_sumElim_zero]
    | zero => exact ⟨0, by simp, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨s, hs, rfl⟩ := hx
      obtain ⟨s', hs', rfl⟩ := hy
      refine ⟨s + s', fun z hz => ?_, by simp⟩
      rcases Multiset.mem_add.1 hz with h | h
      exacts [hs z h, hs' z h]
    | smul a x _ hx =>
      obtain ⟨s', hs', rfl⟩ := hx
      obtain ⟨s, hs, hsa⟩ := hrepR a a.2
      rw [← hq] at hsa
      refine ⟨s.bind fun z => s'.map fun z' => (z.1 * z'.1, z.2 + z'.2), ?_, ?_⟩
      · intro w hw
        obtain ⟨z, hz, hw⟩ := Multiset.mem_bind.1 hw
        obtain ⟨z', hz', rfl⟩ := Multiset.mem_map.1 hw
        obtain ⟨h1, h2⟩ := hs z hz
        obtain ⟨h1', h2', h3'⟩ := hs' z' hz'
        refine ⟨R.mul_mem h1 h1', (exponentSubmonoid C.Q C.c C.d).add_mem h2 h2', ?_⟩
        exact add_ne_zero_of_mem_monoid C h2.1 h2'.1 h3'
      · rw [Subalgebra.smul_def, smul_eq_mul, hsa, Multiset.map_bind, Multiset.sum_bind,
          ← Multiset.sum_map_mul_right]
        congr 1
        refine Multiset.map_congr rfl fun z _ => ?_
        rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
        congr 1
        refine Multiset.map_congr rfl fun z' _ => ?_
        simp only [Function.comp, powMulMonomial]
        rw [intMonomial_add _ ht0, mul_pow]
        ring
  obtain ⟨s, hs, hsum⟩ := hP0 _ (hsp hm)
  let γy : Fin C.r ⊕ Fin C.c ⊕ Fin C.d → ℤ := m • Pi.single (Sum.inr (Sum.inl j0)) 1
  have hγy : ∀ i, 0 ≤ γy i ∧ γy i ≤ m := by
    intro i
    simp only [γy]
    rw [Pi.smul_apply]
    by_cases h : i = Sum.inr (Sum.inl j0)
    · subst h
      simp
    · rw [Pi.single_eq_of_ne h]
      simp
  have hTy : intMonomial (logCoordinates C.e C.y C.W) γy = C.y j0 ^ m := by
    simp only [γy]
    rw [intMonomial_nsmul, intMonomial_single]
    rfl
  have hcl := intMonomial_eq_sum_filter_exponentsModEq hpb m s γy (by rw [hTy]; exact hsum)
  set s1 := s.filter (fun z => ExponentsModEq q z.2 γy) with hs1
  let δ : (Fin C.r ⊕ Fin C.c ⊕ Fin C.d → ℤ) → Fin C.r ⊕ Fin C.c ⊕ Fin C.d → ℤ :=
    fun γ i => (γ i - γy i) / q
  have hδ : ∀ z ∈ s1, ∀ i, z.2 i = γy i + q * δ z.2 i := by
    intro z hz i
    have := (Multiset.mem_filter.1 hz).2 i
    simp only [δ]
    rw [Int.mul_ediv_cancel' this]
    ring
  let w : K := (s1.map fun z => z.1 * intMonomial (logCoordinates C.e C.y C.W) (δ z.2)).sum
  have hw1 : intMonomial (logCoordinates C.e C.y C.W) γy = intMonomial (logCoordinates C.e C.y C.W) γy * w ^ q := by
    conv_lhs => rw [hcl]
    rw [hq, sum_map_pow_char_pow, ← Multiset.sum_map_mul_left]
    congr 1
    refine Multiset.map_congr rfl fun z hz => ?_
    simp only [powMulMonomial]
    rw [intMonomial_eq_mul_pow_of_eq_add_mul _ ht0 q (hδ z hz), mul_pow, ← hq]
    ring
  have hwq : w ^ q = 1 := by
    have hne := intMonomial_ne_zero _ ht0 γy
    exact (mul_right_eq_self₀.1 hw1.symm).resolve_right hne
  have hwN : w ∈ Desingularization.LogRegularModels.nonUnits R := by
    rw [C.maxl, Desingularization.LogRegularModels.spanIn, SetLike.mem_coe]
    refine multiset_sum_mem _ fun x hx => ?_
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨hz1, ⟨hzQ, hzpos⟩, hz0⟩ := hs z (Multiset.mem_of_mem_filter hz)
    have hinl : ∀ i, z.2 (Sum.inl i) = q * δ z.2 (Sum.inl i) := by
      intro i
      rw [hδ z hz]
      simp [γy]
    have hQ : (fun i => δ z.2 (Sum.inl i)) ∈ C.Q := by
      refine C.sat _ q hq0 ?_
      convert hzQ using 1
      funext i
      rw [hinl i]
      simp
    have hne : (fun i => δ z.2 (Sum.inl i)) ≠ 0 := by
      intro h
      apply hz0
      funext i
      rw [hinl i, show δ z.2 (Sum.inl i) = 0 from congrFun h i]
      simp
    have hpos : ∀ j, 0 ≤ δ z.2 (Sum.inr j) := by
      intro j
      have e := hδ z hz (Sum.inr j)
      have h1 := hzpos j
      have h2 := (hγy (Sum.inr j)).2
      have hqm' : (m : ℤ) < q := by exact_mod_cast hqm
      by_contra hlt
      push Not at hlt
      have : (q : ℤ) * δ z.2 (Sum.inr j) ≤ -q := by nlinarith
      linarith
    have hmo : laurentMonomial C.e (fun i => δ z.2 (Sum.inl i)) ∈ Submodule.span R
        ({f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((∏ i, C.e i ^ a i : Kˣ) : K)} ∪ Set.range C.y) :=
      Submodule.subset_span (Or.inl ⟨_, hQ, hne, rfl⟩)
    have hrest := prod_pow_mem_of_nonneg R C.y C.W (fun j => (hyN j).1) C.res.1 (δ z.2) hpos
    have := Submodule.smul_mem _ (⟨z.1 * _, R.mul_mem hz1 hrest⟩ : R) hmo
    rw [intMonomial_logCoordinates_eq_laurentMonomial_mul_prod]
    convert this using 1
    rw [Subalgebra.smul_def]
    ring
  have h1N : w ^ q ∈ Desingularization.LogRegularModels.nonUnits R := by
    have e : w ^ q = (⟨w ^ (q - 1), R.pow_mem (show w ∈ R ∧ ¬ Desingularization.LogRegularModels.IsUnitIn R w from hwN).1 _⟩ : R) • w := by
      rw [Subalgebra.smul_def, smul_eq_mul, ← pow_succ]
      congr 1
      omega
    rw [e, C.maxl]
    have h := hwN
    rw [C.maxl] at h
    exact Submodule.smul_mem _ _ h
  rw [hwq] at h1N
  exact h1N.2 ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite

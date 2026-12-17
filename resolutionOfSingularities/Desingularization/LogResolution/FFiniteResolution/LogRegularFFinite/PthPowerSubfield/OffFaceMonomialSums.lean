import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.ExponentSubmonoid
open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.OffFaceMonomialSums

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PowMulMonomialDecomposition Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.LogCoordinates

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def IsSumOfPowMulMonomialsOffFace (R : Subalgebra k K) {r c d : ℕ} (Q Fc : AddSubmonoid (Fin r → ℤ)) (t : Fin r ⊕ Fin c ⊕ Fin d → K)
    (q : ℕ) (x : K) : Prop :=
  ∃ s : Multiset (K × (Fin r ⊕ Fin c ⊕ Fin d → ℤ)),
    (∀ z ∈ s, z.1 ∈ R ∧ z.2 ∈ exponentSubmonoid Q c d ∧ (fun i => z.2 (Sum.inl i)) ∉ Fc) ∧ x = (s.map (powMulMonomial t q)).sum

theorem isSumOfPowMulMonomialsOffFace_mul {R : Subalgebra k K} {r c d : ℕ} {Q Fc : AddSubmonoid (Fin r → ℤ)}
    (hface : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ Fc → a ∈ Fc) {t : Fin r ⊕ Fin c ⊕ Fin d → K} (ht0 : ∀ i, t i ≠ 0)
    {q : ℕ} {x y : K} (hx : IsSumOfPowMulMonomials (R : Set K) (exponentSubmonoid Q c d) t q x) (hy : IsSumOfPowMulMonomialsOffFace R Q Fc t q y) : IsSumOfPowMulMonomialsOffFace R Q Fc t q (x * y) := by
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨s', hs', rfl⟩ := hy
  refine ⟨s.bind fun z => s'.map fun z' => (z.1 * z'.1, z.2 + z'.2), ?_, ?_⟩
  · intro w hw
    obtain ⟨z, hz, hw⟩ := Multiset.mem_bind.1 hw
    obtain ⟨z', hz', rfl⟩ := Multiset.mem_map.1 hw
    obtain ⟨h1, h2⟩ := hs z hz
    obtain ⟨h1', h2', h3'⟩ := hs' z' hz'
    refine ⟨R.mul_mem h1 h1', (exponentSubmonoid Q c d).add_mem h2 h2', fun h => h3' ?_⟩
    refine hface _ h2'.1 _ h2.1 ?_
    have : (fun i => z'.2 (Sum.inl i)) + (fun i => z.2 (Sum.inl i)) = fun i => (z.2 + z'.2) (Sum.inl i) :=
      funext fun i => by simp [add_comm]
    rw [this]; exact h
  · rw [Multiset.map_bind, Multiset.sum_bind, ← Multiset.sum_map_mul_right]
    congr 1
    refine Multiset.map_congr rfl fun z _ => ?_
    rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
    congr 1
    refine Multiset.map_congr rfl fun z' _ => ?_
    simp only [Function.comp, powMulMonomial]
    rw [intMonomial_add t ht0, mul_pow]; ring

theorem laurentMonomial_notMem_spanIn_offFace (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hA : LogCoordPBasisTaylorIntegral k) {K : Type u} [Field K] [Algebra k K]
    (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) (hR : IsPoint R) (C : LogCoordinatesFFinite R (π R)) (Fc : AddSubmonoid (Fin C.r → ℤ))
    (hface : ∀ a ∈ C.Q, ∀ b ∈ C.Q, a + b ∈ Fc → a ∈ Fc) {b : Fin C.r → ℤ} (hb : b ∈ Fc)
    (hN : ∀ q : ℕ, 1 < q → ∃ n : ℕ, ∀ x : Fin C.r → ℤ, (q ^ n) • x + b ∈ C.Q → x ∈ C.Q) :
    laurentMonomial C.e b ∉ Desingularization.LogRegularModels.spanIn R {m | ∃ a ∈ C.Q, a ∉ Fc ∧ m = laurentMonomial C.e a} := by
  intro hmem
  obtain ⟨hprime, hchar⟩ := ringExpChar_prime_and_charP_of_fFiniteCharPos k K
  have : Fact (ringExpChar K).Prime := ⟨hprime⟩
  obtain ⟨hgen, hpb, -⟩ := hA K π R hR C
  have ht0 := ne_zero_of_isPBasis hpb
  obtain ⟨n, hn⟩ := hN (ringExpChar K) hprime.one_lt
  have hrepR := isSumOfPowMulMonomials_of_mem_closure ht0 R.toSubring (exponentSubmonoid C.Q C.c C.d) _
    (fun x hx => (eq_pow_or_eq_intMonomial_of_mem_generators (R : Set K) C.e C.Q C.y C.W (ringExpChar K) x hx).imp_left
      fun ⟨b, hb, h⟩ => ⟨b, hb, h⟩)
    (fun x hx => hgen (Subalgebra.mem_toSubring.1 hx)) n
  have key : ∀ x ∈ Submodule.span R {m | ∃ a ∈ C.Q, a ∉ Fc ∧ m = laurentMonomial C.e a},
      IsSumOfPowMulMonomialsOffFace R C.Q Fc (logCoordinates C.e C.y C.W) (ringExpChar K ^ n) x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, haQ, haF, rfl⟩ := hx
      refine ⟨{(1, Sum.elim a 0)}, fun z hz => ?_, ?_⟩
      · rw [Multiset.mem_singleton] at hz; subst hz
        exact ⟨R.one_mem, ⟨by simpa using haQ, fun j => by simp⟩, by simpa using haF⟩
      · simp [powMulMonomial, intMonomial_logCoordinates_sumElim_zero]
    | zero => exact ⟨0, by simp, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨s, hs, rfl⟩ := hx
      obtain ⟨s', hs', rfl⟩ := hy
      refine ⟨s + s', fun z hz => ?_, by simp⟩
      rcases Multiset.mem_add.1 hz with h | h
      exacts [hs z h, hs' z h]
    | smul r x _ hx =>
      rw [Subalgebra.smul_def]
      exact isSumOfPowMulMonomialsOffFace_mul hface ht0 (hrepR _ (Subalgebra.mem_toSubring.2 r.2)) hx
  obtain ⟨s, hs, hsum⟩ := key _ hmem
  have hcl := intMonomial_eq_sum_filter_exponentsModEq hpb n s (Sum.elim b 0) (by rw [intMonomial_logCoordinates_sumElim_zero]; exact hsum)
  set t := logCoordinates C.e C.y C.W with ht
  set q := ringExpChar K ^ n with hq
  have hqpos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast pow_pos hprime.pos n
  let δ : (Fin C.r ⊕ Fin C.c ⊕ Fin C.d → ℤ) → (Fin C.r ⊕ Fin C.c ⊕ Fin C.d → ℤ) :=
    fun γ i => (γ i - Sum.elim b 0 i) / (q : ℤ)
  have hyR : ∀ j, C.y j ∈ R := fun j => by
    have : C.y j ∈ Desingularization.LogRegularModels.nonUnits R := by rw [C.maxl]; exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
    exact this.1
  have hfacts : ∀ z ∈ s.filter (fun z => ExponentsModEq q z.2 (Sum.elim b 0)),
      powMulMonomial t q z = laurentMonomial C.e b * (z.1 * intMonomial t (δ z.2)) ^ q ∧ z.1 * intMonomial t (δ z.2) ∈ Desingularization.LogRegularModels.nonUnits R := by
    intro z hz
    have hzf := Multiset.mem_filter.1 hz
    obtain ⟨hz1, ⟨hzQ, hzpos⟩, hzF⟩ := hs z hzf.1
    have hdec : ∀ i, z.2 i = Sum.elim b 0 i + (q : ℤ) * δ z.2 i := fun i => by
      show z.2 i = Sum.elim b 0 i + (q : ℤ) * ((z.2 i - Sum.elim b 0 i) / (q : ℤ))
      rw [Int.mul_ediv_cancel' (hzf.2 i)]; ring
    refine ⟨?_, ?_⟩
    · simp only [powMulMonomial]
      rw [intMonomial_eq_mul_pow_of_eq_add_mul t ht0 q hdec, intMonomial_logCoordinates_sumElim_zero, mul_pow]; ring
    · have hδQ : (fun i => δ z.2 (Sum.inl i)) ∈ C.Q := by
        refine hn _ ?_
        have : (q • fun i => δ z.2 (Sum.inl i)) + b = fun i => z.2 (Sum.inl i) := by
          funext i
          have h := hdec (Sum.inl i)
          simp only [Sum.elim_inl] at h
          rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, h]; ring
        rw [this]; exact hzQ
      have hδne : (fun i => δ z.2 (Sum.inl i)) ≠ 0 := by
        intro h0
        apply hzF
        have : (fun i => z.2 (Sum.inl i)) = b := by
          funext i
          have h := hdec (Sum.inl i)
          have h0i := congrFun h0 i
          simp only [Sum.elim_inl, Pi.zero_apply] at h h0i
          rw [h, h0i]; ring
        rw [this]; exact hb
      have hδpos : ∀ j, 0 ≤ δ z.2 (Sum.inr j) := by
        intro j
        have h := hdec (Sum.inr j)
        simp only [Sum.elim_inr, Pi.zero_apply, zero_add] at h
        have hz0 := hzpos j
        by_contra hneg
        push Not at hneg
        have := mul_neg_of_pos_of_neg hqpos hneg
        linarith
      have hm : laurentMonomial C.e (fun i => δ z.2 (Sum.inl i)) ∈ Submodule.span R
          ({f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((∏ i, C.e i ^ a i : Kˣ) : K)} ∪ Set.range C.y) :=
        Submodule.subset_span (Or.inl ⟨_, hδQ, hδne, rfl⟩)
      have hrest := prod_pow_mem_of_nonneg R C.y C.W hyR C.res.1 (δ z.2) hδpos
      have := Submodule.smul_mem _ (⟨z.1 * _, R.mul_mem hz1 hrest⟩ : R) hm
      rw [C.maxl, Desingularization.LogRegularModels.spanIn, SetLike.mem_coe]
      rw [intMonomial_logCoordinates_eq_laurentMonomial_mul_prod]
      convert this using 1
      rw [Subalgebra.smul_def]; ring
  set xs := ((s.filter (fun z => ExponentsModEq q z.2 (Sum.elim b 0))).map fun z => z.1 * intMonomial t (δ z.2)).sum with hxs
  have hmb : laurentMonomial C.e b = laurentMonomial C.e b * xs ^ q := by
    calc laurentMonomial C.e b = ((s.filter (fun z => ExponentsModEq q z.2 (Sum.elim b 0))).map (powMulMonomial t q)).sum := by
          rw [← intMonomial_logCoordinates_sumElim_zero C.e C.y C.W b]; exact hcl
      _ = ((s.filter (fun z => ExponentsModEq q z.2 (Sum.elim b 0))).map
            fun z => laurentMonomial C.e b * (z.1 * intMonomial t (δ z.2)) ^ q).sum :=
          congrArg Multiset.sum (Multiset.map_congr rfl fun z hz => (hfacts z hz).1)
      _ = laurentMonomial C.e b * xs ^ q := by
          rw [Multiset.sum_map_mul_left, hxs, hq, sum_map_pow_char_pow (p := ringExpChar K) n]
  have hx1 : xs ^ q = 1 := by
    have hne : laurentMonomial C.e b ≠ 0 := Units.ne_zero _
    have := hmb.symm
    rw [mul_eq_left₀ hne] at this
    exact this
  have hxN : xs ∈ Desingularization.LogRegularModels.nonUnits R := by
    rw [hxs, C.maxl, Desingularization.LogRegularModels.spanIn, SetLike.mem_coe]
    refine multiset_sum_mem _ fun x hx => ?_
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
    have := (hfacts z hz).2
    rw [C.maxl, Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at this
    exact this
  have hqN : xs ^ q ∈ Desingularization.LogRegularModels.nonUnits R := by
    have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (pow_pos hprime.pos n).ne'
    have hxR : xs ∈ R := hxN.1
    rw [C.maxl, Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hxN ⊢
    rw [← Nat.sub_add_cancel hq1, pow_succ]
    have := Submodule.smul_mem _ (⟨xs ^ (q - 1), R.pow_mem hxR _⟩ : R) hxN
    rw [Subalgebra.smul_def] at this
    exact this
  rw [hx1] at hqN
  exact hqN.2 ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.OffFaceMonomialSums

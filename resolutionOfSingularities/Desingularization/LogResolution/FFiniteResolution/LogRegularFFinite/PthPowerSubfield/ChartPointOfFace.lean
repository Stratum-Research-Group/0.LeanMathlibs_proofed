import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.ChartUnitExponentFaceClosure
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.BoxTranslates
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.OffFaceMonomialSums
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PBasisTaylorIntegralOfFrobeniusFinite
open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PowMulMonomialDecomposition Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.LogCoordinates
  Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.OffFaceMonomialSums Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.NonUnitsLocalization

universe u

namespace FaceLocalization

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem localizationAt_le_of_le {A : Subalgebra k K} {p q : Ideal A} (h : q ≤ p) : Desingularization.LogRegularModels.localizationAt A p ≤ Desingularization.LogRegularModels.localizationAt A q :=
  Algebra.adjoin_le (Set.union_subset (Desingularization.LogResolution.Torification.GaussSeminormLocalization.le_localizationAt A q) (by
    rintro _ ⟨b, hb, rfl⟩; exact Algebra.subset_adjoin (Or.inr ⟨b, fun h' => hb (h h'), rfl⟩)))

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : laurentMonomial e 0 = 1 := by simp [laurentMonomial]

end FaceLocalization

open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.FaceLocalization in
theorem laurentMonomial_not_mem_spanIn_of_mem_face (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hAC : LogChartRingPBasisTaylorIntegral k) {K : Type u} [Field K] [Algebra k K]
    (π : Desingularization.LogRegularModels.IdealSheaf k K) (A : Subalgebra k K) {r c d : ℕ} (e : Fin r → Kˣ) (Q Fc : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K)
    (W : Fin d → K) (a₀ : Fin r → ℤ) (hC : IsLogChartRing π A e Q y W a₀)
    (hface : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ Fc → a ∈ Fc) (P : Ideal A) (hP : P.IsPrime)
    (hunit : ∀ a ∈ Q, Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A P) (laurentMonomial e a) → a ∈ Fc) {b : Fin r → ℤ} (hb : b ∈ Fc)
    (hN : ∀ q : ℕ, 1 < q → ∃ n : ℕ, ∀ x : Fin r → ℤ, (q ^ n) • x + b ∈ Q → x ∈ Q) :
    laurentMonomial e b ∉ Desingularization.LogRegularModels.spanIn (Desingularization.LogRegularModels.localizationAt A P) {m | ∃ a ∈ Q, a ∉ Fc ∧ m = laurentMonomial e a} := by
  intro hmem
  obtain ⟨hprime, hchar⟩ := ringExpChar_prime_and_charP_of_fFiniteCharPos k K
  have : Fact (ringExpChar K).Prime := ⟨hprime⟩
  have hpb := (hAC K π A r c d e Q y W a₀ hC).1
  have ht0 := ne_zero_of_isPBasis hpb
  set p := ringExpChar K with hp
  obtain ⟨hPA, hgenA⟩ := hC.2.2.2.2.1
  have hAR : A ≤ Desingularization.LogRegularModels.localizationAt A P := Desingularization.LogResolution.Torification.GaussSeminormLocalization.le_localizationAt A P
  have hmonoR : ∀ b ∈ Q, laurentMonomial e b ∈ Desingularization.LogRegularModels.localizationAt A P := fun b hb =>
    hAR (hPA (Algebra.subset_adjoin (Or.inl (Or.inl ⟨b, hb, rfl⟩))))
  have hyR : ∀ j, y j ∈ Desingularization.LogRegularModels.localizationAt A P := fun j => hAR (hPA (Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))))
  have hWR : ∀ j, W j ∈ Desingularization.LogRegularModels.localizationAt A P := fun j => hAR (hPA (Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)))
  let X : Set K := {x | ∃ b ∈ ((Desingularization.LogRegularModels.localizationAt A P : Subalgebra k K) : Set K), x = b ^ p} ∪ {f | ∃ b ∈ Q, f = laurentMonomial e b} ∪
    Set.range y ∪ Set.range W
  have hcA : ∀ x ∈ A, x ∈ Subring.closure X := fun x hx => Subring.closure_mono (by
      rintro z (((⟨b, hb, rfl⟩ | h) | h) | h)
      · exact Or.inl (Or.inl (Or.inl ⟨b, hAR hb, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h) (hgenA hx)
  have hgenR : ∀ x ∈ Desingularization.LogRegularModels.localizationAt A P, x ∈ Subring.closure X := by
    intro x hx
    unfold Desingularization.LogRegularModels.localizationAt at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact hcA x hx
      · have hbinv : (b : K)⁻¹ ∈ Desingularization.LogRegularModels.localizationAt A P := Desingularization.LogResolution.Torification.GaussSeminormLocalization.inv_mem_localizationAt b hb
        have hb0 := Desingularization.LogResolution.Torification.GaussSeminormLocalization.coe_ne_zero_of_not_mem hb
        obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by have := hprime.one_lt; omega⟩
        have e1 : (b : K)⁻¹ = (b : K) ^ m * ((b : K)⁻¹) ^ p := by
          rw [hm, pow_succ, ← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hb0), one_mul]
        rw [e1]
        exact mul_mem (pow_mem (hcA _ b.2) _) (Subring.subset_closure (Or.inl (Or.inl (Or.inl ⟨_, hbinv, rfl⟩))))
    | algebraMap c => exact hcA _ (A.algebraMap_mem c)
    | add x z _ _ hx hz => exact add_mem hx hz
    | mul x z _ _ hx hz => exact mul_mem hx hz
  obtain ⟨n, hn⟩ := hN p hprime.one_lt
  have hrepR := isSumOfPowMulMonomials_of_mem_closure ht0 (Desingularization.LogRegularModels.localizationAt A P).toSubring (exponentSubmonoid Q c d) X
    (fun x hx => (eq_pow_or_eq_intMonomial_of_mem_generators ((Desingularization.LogRegularModels.localizationAt A P : Subalgebra k K) : Set K) e Q y W p x hx).imp_left
      fun ⟨b, hb, h⟩ => ⟨b, hb, h⟩)
    (fun x hx => hgenR x (Subalgebra.mem_toSubring.1 hx)) n
  have key : ∀ x ∈ Submodule.span (Desingularization.LogRegularModels.localizationAt A P) {m | ∃ a ∈ Q, a ∉ Fc ∧ m = laurentMonomial e a},
      Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.OffFaceMonomialSums.IsSumOfPowMulMonomialsOffFace (Desingularization.LogRegularModels.localizationAt A P) Q Fc (logCoordinates e y W) (p ^ n) x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, haQ, haF, rfl⟩ := hx
      refine ⟨{(1, Sum.elim a 0)}, fun z hz => ?_, ?_⟩
      · rw [Multiset.mem_singleton] at hz; subst hz
        exact ⟨one_mem _, ⟨by simpa using haQ, fun j => by simp⟩, by simpa using haF⟩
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
      exact Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.OffFaceMonomialSums.isSumOfPowMulMonomialsOffFace_mul hface ht0 (hrepR _ (Subalgebra.mem_toSubring.2 r.2)) hx
  obtain ⟨s, hs, hsum⟩ := key _ hmem
  have hcl := intMonomial_eq_sum_filter_exponentsModEq hpb n s (Sum.elim b 0) (by rw [intMonomial_logCoordinates_sumElim_zero]; exact hsum)
  set t := logCoordinates e y W with ht
  set q := p ^ n with hq
  have hqpos : (0 : ℤ) < (q : ℤ) := by exact_mod_cast pow_pos hprime.pos n
  let δ : (Fin r ⊕ Fin c ⊕ Fin d → ℤ) → (Fin r ⊕ Fin c ⊕ Fin d → ℤ) :=
    fun γ i => (γ i - Sum.elim b 0 i) / (q : ℤ)
  have hfacts : ∀ z ∈ s.filter (fun z => ExponentsModEq q z.2 (Sum.elim b 0)),
      powMulMonomial t q z = laurentMonomial e b * (z.1 * intMonomial t (δ z.2)) ^ q ∧ z.1 * intMonomial t (δ z.2) ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A P) := by
    intro z hz
    have hzf := Multiset.mem_filter.1 hz
    obtain ⟨hz1, ⟨hzQ, hzpos⟩, hzF⟩ := hs z hzf.1
    have hdec : ∀ i, z.2 i = Sum.elim b 0 i + (q : ℤ) * δ z.2 i := fun i => by
      show z.2 i = Sum.elim b 0 i + (q : ℤ) * ((z.2 i - Sum.elim b 0 i) / (q : ℤ))
      rw [Int.mul_ediv_cancel' (hzf.2 i)]; ring
    have hz2 : (q • fun i => δ z.2 (Sum.inl i)) + b = fun i => z.2 (Sum.inl i) := by
      funext i
      have h := hdec (Sum.inl i)
      simp only [Sum.elim_inl] at h
      rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, h]; ring
    refine ⟨?_, ?_⟩
    · simp only [powMulMonomial]
      rw [intMonomial_eq_mul_pow_of_eq_add_mul t ht0 q hdec, intMonomial_logCoordinates_sumElim_zero, mul_pow]; ring
    · have hδQ : (fun i => δ z.2 (Sum.inl i)) ∈ Q := hn _ (by rw [hz2]; exact hzQ)
      have hδF : (fun i => δ z.2 (Sum.inl i)) ∉ Fc := by
        intro hF
        apply hzF
        rw [← hz2]
        exact Fc.add_mem (Fc.nsmul_mem hF q) hb
      have hδpos : ∀ j, 0 ≤ δ z.2 (Sum.inr j) := by
        intro j
        have h := hdec (Sum.inr j)
        simp only [Sum.elim_inr, Pi.zero_apply, zero_add] at h
        have hz0 := hzpos j
        by_contra hneg
        push Not at hneg
        have := mul_neg_of_pos_of_neg hqpos hneg
        linarith
      have hmN : laurentMonomial e (fun i => δ z.2 (Sum.inl i)) ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A P) :=
        ⟨hmonoR _ hδQ, fun hU => hδF (hunit _ hδQ hU)⟩
      have hrest := prod_pow_mem_of_nonneg (Desingularization.LogRegularModels.localizationAt A P) y W hyR hWR (δ z.2) hδpos
      rw [intMonomial_logCoordinates_eq_laurentMonomial_mul_prod]
      have := Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.NonUnitsLocalization.mul_mem_nonUnits (mul_mem hz1 hrest) hmN
      convert this using 1; ring
  set xs := ((s.filter (fun z => ExponentsModEq q z.2 (Sum.elim b 0))).map fun z => z.1 * intMonomial t (δ z.2)).sum with hxs
  have hmb : laurentMonomial e b = laurentMonomial e b * xs ^ q := by
    calc laurentMonomial e b = ((s.filter (fun z => ExponentsModEq q z.2 (Sum.elim b 0))).map (powMulMonomial t q)).sum := by
          rw [← intMonomial_logCoordinates_sumElim_zero e y W b]; exact hcl
      _ = ((s.filter (fun z => ExponentsModEq q z.2 (Sum.elim b 0))).map
            fun z => laurentMonomial e b * (z.1 * intMonomial t (δ z.2)) ^ q).sum :=
          congrArg Multiset.sum (Multiset.map_congr rfl fun z hz => (hfacts z hz).1)
      _ = laurentMonomial e b * xs ^ q := by
          rw [Multiset.sum_map_mul_left, hxs, hq, sum_map_pow_char_pow (p := ringExpChar K) n]
  have hx1 : xs ^ q = 1 := by
    have hne : laurentMonomial e b ≠ 0 := Units.ne_zero _
    have := hmb.symm
    rw [mul_eq_left₀ hne] at this
    exact this
  have hxN : xs ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A P) := by
    have : xs ∈ Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.NonUnitsLocalization.nonUnitsSubmodule (k := k) hP := by
      rw [hxs]
      refine multiset_sum_mem _ fun x hx => ?_
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
      exact (hfacts z hz).2
    exact this
  have hqN : xs ^ q ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A P) := by
    have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (pow_pos hprime.pos n).ne'
    rw [← Nat.sub_add_cancel hq1, pow_succ]
    exact Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.NonUnitsLocalization.mul_mem_nonUnits (pow_mem hxN.1 _) hxN
  rw [hx1] at hqN
  exact hqN.2 ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.FaceLocalization in
theorem chartExistsPointOfFace_of_logChartRingPBasisTaylorIntegral (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hAC : LogChartRingPBasisTaylorIntegral k) : ChartExistsPointOfFace k := by
  intro K _ _ π A r c d e Q Fc y W a₀ hC hFQ hface R hR hunit
  obtain ⟨P, hP, rfl⟩ := hR
  obtain ⟨hPA, -⟩ := hC.2.2.2.2.1
  have hAR : A ≤ Desingularization.LogRegularModels.localizationAt A P := Desingularization.LogResolution.Torification.GaussSeminormLocalization.le_localizationAt A P
  have hmA : ∀ a ∈ Q, laurentMonomial e a ∈ A := fun a ha => hPA (Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ha, rfl⟩)))
  have hsep : ∀ b ∈ Fc, laurentMonomial e b ∉ Desingularization.LogRegularModels.spanIn (Desingularization.LogRegularModels.localizationAt A P) {m | ∃ a ∈ Q, a ∉ Fc ∧ m = laurentMonomial e a} := fun b hb =>
    laurentMonomial_not_mem_spanIn_of_mem_face k hAC π A e Q Fc y W a₀ hC hface P hP hunit hb
      (fun q hq => ExponentBox.exists_pow_forall_mem_of_smul_add_mem Q hC.2.1 hC.2.2.1 (hFQ hb) q hq)
  have h1P : (1 : A) ∉ P := (Ideal.ne_top_iff_one P).1 hP.ne_top
  let J : Ideal A := Ideal.span {x | ∃ a ∈ Q, a ∉ Fc ∧ (x : K) = laurentMonomial e a}
  let M : Submonoid A :=
    { carrier := {x | ∃ b ∈ Fc, ∃ s : A, s ∉ P ∧ (x : K) = laurentMonomial e b * s}
      mul_mem' := by
        rintro x z ⟨b, hb, s, hs, hx⟩ ⟨b', hb', s', hs', hz⟩
        refine ⟨b + b', Fc.add_mem hb hb', s * s', fun h => (hP.mem_or_mem h).elim hs hs', ?_⟩
        rw [MulMemClass.coe_mul, hx, hz, laurentMonomial_add, MulMemClass.coe_mul]; ring
      one_mem' := ⟨0, Fc.zero_mem, 1, h1P, by rw [laurentMonomial_zero]; simp⟩ }
  have hJK : ∀ x ∈ J, (x : K) ∈ Desingularization.LogRegularModels.spanIn (Desingularization.LogRegularModels.localizationAt A P) {m | ∃ a ∈ Q, a ∉ Fc ∧ m = laurentMonomial e a} := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, haQ, haF, hxa⟩ := hx
      exact Submodule.subset_span ⟨a, haQ, haF, hxa⟩
    | zero => exact Submodule.zero_mem _
    | add x z _ _ hx hz => rw [AddMemClass.coe_add]; exact Submodule.add_mem _ hx hz
    | smul a x _ hx =>
      rw [smul_eq_mul, MulMemClass.coe_mul]
      have := Submodule.smul_mem _ (⟨(a : K), hAR a.2⟩ : Desingularization.LogRegularModels.localizationAt A P) hx
      rwa [Subalgebra.smul_def] at this
  have hdisj : Disjoint (J : Set A) M := by
    rw [Set.disjoint_left]
    rintro x hxJ ⟨b, hb, s, hs, hxb⟩
    apply hsep b hb
    have h1 := hJK x hxJ
    have hsinv := Desingularization.LogResolution.Torification.GaussSeminormLocalization.inv_mem_localizationAt s hs
    have hs0 := Desingularization.LogResolution.Torification.GaussSeminormLocalization.coe_ne_zero_of_not_mem hs
    have heq : laurentMonomial e b = (s : K)⁻¹ * x := by rw [hxb]; field_simp
    rw [heq]
    have := Submodule.smul_mem _ (⟨_, hsinv⟩ : Desingularization.LogRegularModels.localizationAt A P) h1
    rwa [Subalgebra.smul_def] at this
  obtain ⟨𝔓, h𝔓, hJ𝔓, hd𝔓⟩ := Ideal.exists_le_prime_disjoint J M hdisj
  have h𝔓P : 𝔓 ≤ P := fun x hx => by
    by_contra hxP
    exact Set.disjoint_left.1 hd𝔓 hx ⟨0, Fc.zero_mem, x, hxP, by rw [laurentMonomial_zero, one_mul]⟩
  refine ⟨Desingularization.LogRegularModels.localizationAt A 𝔓, ⟨𝔓, h𝔓, rfl⟩, localizationAt_le_of_le h𝔓P, fun a ha => ⟨fun hU => ?_, fun haF => ?_⟩⟩
  · by_contra haF
    have hin : (⟨laurentMonomial e a, hmA a ha⟩ : A) ∈ 𝔓 := hJ𝔓 (Ideal.subset_span ⟨a, ha, haF, rfl⟩)
    exact ((Desingularization.LogResolution.Torification.GaussSeminormLocalization.isUnitIn_localizationAt_iff h𝔓 ⟨laurentMonomial e a, hmA a ha⟩).1 hU) hin
  · have hnot : (⟨laurentMonomial e a, hmA a ha⟩ : A) ∉ 𝔓 := fun hin =>
      Set.disjoint_left.1 hd𝔓 hin ⟨a, haF, 1, h1P, by simp⟩
    exact (Desingularization.LogResolution.Torification.GaussSeminormLocalization.isUnitIn_localizationAt_iff h𝔓 ⟨laurentMonomial e a, hmA a ha⟩).2 hnot

theorem chartExistsPointOfFace (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : ChartExistsPointOfFace k := by
  have h := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k Desingularization.LogResolution.FFiniteCharPos.pos
  have : Fact (ringExpChar k).Prime := ⟨h.1⟩
  have := h.2
  exact chartExistsPointOfFace_of_logChartRingPBasisTaylorIntegral k (logChartRingPBasisTaylorIntegral_of_frobeniusFinite k (ringExpChar k))

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite

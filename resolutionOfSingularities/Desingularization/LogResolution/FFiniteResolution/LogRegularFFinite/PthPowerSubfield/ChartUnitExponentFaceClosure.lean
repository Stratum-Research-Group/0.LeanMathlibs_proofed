import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.FreeCoordinatesOfMonomialRadical
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PowerDivisibilityMembership
import Desingularization.LogResolution.TorusFamilies.SeminormLocalization
open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PowMulMonomialDecomposition Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.LogCoordinates

universe u

namespace NonUnitsLocalization

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_mul {R : Subalgebra k K} {x z : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) (hz : Desingularization.LogRegularModels.IsUnitIn R z) : Desingularization.LogRegularModels.IsUnitIn R (x * z) :=
  ⟨mul_mem hx.1 hz.1, mul_ne_zero hx.2.1 hz.2.1, by rw [mul_inv]; exact mul_mem hx.2.2 hz.2.2⟩

theorem mem_nonUnits_localizationAt_iff {A : Subalgebra k K} {P : Ideal A} (hP : P.IsPrime) {x : K} :
    x ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A P) ↔ ∃ α β : A, α ∈ P ∧ β ∉ P ∧ x = (α : K) / β := by
  constructor
  · intro hx
    obtain ⟨α, β, hβ, rfl⟩ := (Desingularization.LogResolution.Torification.GaussSeminormLocalization.mem_localizationAt_iff hP).1 hx.1
    refine ⟨α, β, ?_, hβ, rfl⟩
    by_contra hα
    apply hx.2
    refine ⟨hx.1, div_ne_zero (Desingularization.LogResolution.Torification.GaussSeminormLocalization.coe_ne_zero_of_not_mem hα) (Desingularization.LogResolution.Torification.GaussSeminormLocalization.coe_ne_zero_of_not_mem hβ), ?_⟩
    rw [inv_div]; exact (Desingularization.LogResolution.Torification.GaussSeminormLocalization.mem_localizationAt_iff hP).2 ⟨β, α, hα, rfl⟩
  · rintro ⟨α, β, hα, hβ, rfl⟩
    refine ⟨(Desingularization.LogResolution.Torification.GaussSeminormLocalization.mem_localizationAt_iff hP).2 ⟨α, β, hβ, rfl⟩, fun hU => ?_⟩
    have hβU : Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A P) (β : K) := (Desingularization.LogResolution.Torification.GaussSeminormLocalization.isUnitIn_localizationAt_iff hP β).2 hβ
    have := isUnitIn_mul hU hβU
    rw [div_mul_cancel₀ _ (Desingularization.LogResolution.Torification.GaussSeminormLocalization.coe_ne_zero_of_not_mem hβ)] at this
    exact (Desingularization.LogResolution.Torification.GaussSeminormLocalization.isUnitIn_localizationAt_iff hP α).1 this hα

theorem add_mem_nonUnits_localizationAt {A : Subalgebra k K} {P : Ideal A} (hP : P.IsPrime) {x z : K} (hx : x ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A P))
    (hz : z ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A P)) : x + z ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A P) := by
  obtain ⟨α, β, hα, hβ, rfl⟩ := (mem_nonUnits_localizationAt_iff hP).1 hx
  obtain ⟨α', β', hα', hβ', rfl⟩ := (mem_nonUnits_localizationAt_iff hP).1 hz
  refine (mem_nonUnits_localizationAt_iff hP).2 ⟨α * β' + α' * β, β * β', P.add_mem (P.mul_mem_right _ hα) (P.mul_mem_right _ hα'),
    fun h => (hP.mem_or_mem h).elim hβ hβ', ?_⟩
  rw [div_add_div _ _ (Desingularization.LogResolution.Torification.GaussSeminormLocalization.coe_ne_zero_of_not_mem hβ) (Desingularization.LogResolution.Torification.GaussSeminormLocalization.coe_ne_zero_of_not_mem hβ')]
  push_cast; ring

theorem mul_mem_nonUnits {R : Subalgebra k K} {x z : K} (hx : x ∈ R) (hz : z ∈ Desingularization.LogRegularModels.nonUnits R) : x * z ∈ Desingularization.LogRegularModels.nonUnits R := by
  refine ⟨mul_mem hx hz.1, fun hU => hz.2 ⟨hz.1, right_ne_zero_of_mul hU.2.1, ?_⟩⟩
  have : z⁻¹ = x * (x * z)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (left_ne_zero_of_mul hU.2.1), one_mul]
  rw [this]; exact mul_mem hx hU.2.2

def nonUnitsSubmodule {A : Subalgebra k K} {P : Ideal A} (hP : P.IsPrime) : Submodule (Desingularization.LogRegularModels.localizationAt A P) K where
  carrier := Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A P)
  add_mem' hx hz := add_mem_nonUnits_localizationAt hP hx hz
  zero_mem' := ⟨zero_mem _, fun h => h.2.1 rfl⟩
  smul_mem' c x hx := by rw [Subalgebra.smul_def, smul_eq_mul]; exact mul_mem_nonUnits c.2 hx

theorem exists_sub_of_mem_closure {r : ℕ} {G : AddSubmonoid (Fin r → ℤ)} {a : Fin r → ℤ}
    (ha : a ∈ AddSubgroup.closure (G : Set (Fin r → ℤ))) : ∃ a1 ∈ G, ∃ a2 ∈ G, a = a1 - a2 := by
  induction ha using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨x, hx, 0, zero_mem _, by simp⟩
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
  | add x z _ _ hx hz =>
    obtain ⟨a1, h1, a2, h2, rfl⟩ := hx
    obtain ⟨b1, g1, b2, g2, rfl⟩ := hz
    exact ⟨a1 + b1, add_mem h1 g1, a2 + b2, add_mem h2 g2, by abel⟩
  | neg x _ hx =>
    obtain ⟨a1, h1, a2, h2, rfl⟩ := hx
    exact ⟨a2, h2, a1, h1, by abel⟩

end NonUnitsLocalization

open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.NonUnitsLocalization Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.LaurentMonomialStratum in
theorem chartUnitExponentMemFaceClosure_of_logChartRingPBasisTaylorIntegral (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hAC : LogChartRingPBasisTaylorIntegral k) : ChartUnitExponentMemFaceClosure k := by
  intro K _ _ π A r c d e Q y W a₀ hC R hR a ha
  obtain ⟨P, hP, rfl⟩ := hR
  obtain ⟨hprime, hchar⟩ := ringExpChar_prime_and_charP_of_fFiniteCharPos k K
  have : Fact (ringExpChar K).Prime := ⟨hprime⟩
  have hpb := (hAC K π A r c d e Q y W a₀ hC).1
  have ht0 := ne_zero_of_isPBasis hpb
  set p := ringExpChar K with hp
  have hsatQ : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q := hC.2.2.1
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
  let G : AddSubmonoid (Fin r → ℤ) :=
    { carrier := {b | b ∈ Q ∧ Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A P) (laurentMonomial e b)}
      add_mem' := fun {b b'} hb hb' => ⟨Q.add_mem hb.1 hb'.1, by rw [laurentMonomial_add]; exact isUnitIn_mul hb.2 hb'.2⟩
      zero_mem' := ⟨Q.zero_mem, by rw [laurentMonomial_zero]; exact ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩⟩ }
  have key : ∀ n : ℕ, ∃ g ∈ AddSubgroup.closure (G : Set (Fin r → ℤ)), ∀ i, ((p ^ n : ℕ) : ℤ) ∣ g i - a i := by
    intro n
    obtain ⟨s, hs, hsum⟩ := isSumOfPowMulMonomials_of_mem_closure ht0 (Desingularization.LogRegularModels.localizationAt A P).toSubring (exponentSubmonoid Q c d) X
      (fun x hx => (eq_pow_or_eq_intMonomial_of_mem_generators ((Desingularization.LogRegularModels.localizationAt A P : Subalgebra k K) : Set K) e Q y W p x hx).imp_left
        fun ⟨b, hb, h⟩ => ⟨b, hb, h⟩)
      (fun x hx => hgenR x (Subalgebra.mem_toSubring.1 hx)) n (laurentMonomial e a) ha.1
    have hcl := intMonomial_eq_sum_filter_exponentsModEq hpb n s (Sum.elim a 0) (by rw [intMonomial_logCoordinates_sumElim_zero]; exact hsum)
    by_contra hno
    push Not at hno
    apply (show laurentMonomial e a ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A P) from ?_).2 ha
    rw [← intMonomial_logCoordinates_sumElim_zero e y W a, hcl]
    have : ((s.filter (fun z => ExponentsModEq (p ^ n) z.2 (Sum.elim a 0))).map (powMulMonomial (logCoordinates e y W) (p ^ n))).sum ∈
        nonUnitsSubmodule (k := k) hP := by
      refine multiset_sum_mem _ fun x hx => ?_
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
      have hzf := Multiset.mem_filter.1 hz
      obtain ⟨hz1, hzQ, hzpos⟩ := hs z hzf.1
      have hnotG : ¬ Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt A P) (laurentMonomial e (fun i => z.2 (Sum.inl i))) := by
        intro hU
        obtain ⟨i, hi⟩ := hno _ (AddSubgroup.subset_closure ⟨hzQ, hU⟩)
        apply hi
        have := hzf.2 (Sum.inl i)
        rwa [Sum.elim_inl] at this
      have hmN : laurentMonomial e (fun i => z.2 (Sum.inl i)) ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A P) := ⟨hmonoR _ hzQ, hnotG⟩
      have hrest := prod_pow_mem_of_nonneg (Desingularization.LogRegularModels.localizationAt A P) y W hyR hWR z.2 hzpos
      show _ ∈ Desingularization.LogRegularModels.nonUnits (Desingularization.LogRegularModels.localizationAt A P)
      simp only [powMulMonomial]; rw [intMonomial_logCoordinates_eq_laurentMonomial_mul_prod, ← mul_assoc, mul_comm _ (laurentMonomial e _), mul_assoc]
      rw [mul_comm]
      exact mul_mem_nonUnits (mul_mem (pow_mem hz1 _) hrest) hmN
    exact this
  have hsatH : ∀ (x : Fin r → ℤ) (N : ℕ), 0 < N → N • x ∈ AddSubgroup.closure (G : Set (Fin r → ℤ)) →
      x ∈ AddSubgroup.closure (G : Set (Fin r → ℤ)) := by
    intro x N hN hx
    obtain ⟨g1, hg1, g2, hg2, hxg⟩ := exists_sub_of_mem_closure hx
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    set b := x + g2 with hb
    have hNb : (M + 1) • b = g1 + M • g2 := by
      rw [hb, smul_add, hxg, succ_nsmul g2 M]; abel
    have hNbG : (M + 1) • b ∈ G := by rw [hNb]; exact G.add_mem hg1 (G.nsmul_mem hg2 M)
    have hbQ : b ∈ Q := hsatQ b (M + 1) (by omega) hNbG.1
    have hbG : b ∈ G := by
      refine ⟨hbQ, ?_⟩
      have hMb : M • b ∈ Q := Q.nsmul_mem hbQ M
      have hsplit : laurentMonomial e ((M + 1) • b) = laurentMonomial e b * laurentMonomial e (M • b) := by
        rw [← laurentMonomial_add, succ_nsmul', add_comm]
      have hU := hNbG.2
      refine ⟨hmonoR b hbQ, Units.ne_zero _, ?_⟩
      have : (laurentMonomial e b)⁻¹ = laurentMonomial e (M • b) * (laurentMonomial e ((M + 1) • b))⁻¹ := by
        have h1 : laurentMonomial e b ≠ 0 := Units.ne_zero _
        have h2 : laurentMonomial e (M • b) ≠ 0 := Units.ne_zero _
        rw [hsplit]; field_simp
      rw [this]; exact mul_mem (hmonoR _ hMb) hU.2.2
    have : x = b - g2 := by rw [hb]; abel
    rw [this]
    exact sub_mem (AddSubgroup.subset_closure hbG) (AddSubgroup.subset_closure hg2)
  exact PowerDivisibility.mem_of_forall_exists_pow_dvd_sub _ hsatH hprime.one_lt a key

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite

import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.MonomialGenerators
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.IntegerPairingSaturation
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.TaylorMapUniqueness
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.TaylorStableIdealMonomial
import Desingularization.LogResolution.LogChartAlgebra.NormalizedBlowupCharts
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite

namespace ConductorSet

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PBasisConstantCoefficient Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.MonomialGenerators

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_ne_zero_mul_pow_mem_of_isIntegral {R : Subalgebra k K} (hfr : ∀ x : K, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x = a / b) {f : K}
    (hf : IsIntegral R f) : ∃ c ∈ R, c ≠ 0 ∧ ∀ j : ℕ, c * f ^ j ∈ R := by
  classical
  obtain ⟨T, hT⟩ := hf.fg_adjoin_singleton
  choose a ha b hb hb0 hab using hfr
  have key : ∀ x ∈ Submodule.span R (T : Set K), (∏ t ∈ T, b t) * x ∈ R := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem t ht =>
      have e1 : t * b t = a t := (eq_div_iff (hb0 t)).1 (hab t)
      have e2 : (∏ s ∈ T, b s) * t = (∏ s ∈ T.erase t, b s) * (t * b t) := by
        rw [← Finset.mul_prod_erase T b ht]; ring
      rw [e2, e1]
      exact R.mul_mem (Subalgebra.prod_mem _ fun s _ => hb s) (ha t)
    | zero => rw [mul_zero]; exact R.zero_mem
    | add x z _ _ hx hz => rw [mul_add]; exact R.add_mem hx hz
    | smul s x _ hx => rw [Subalgebra.smul_def, smul_eq_mul, mul_left_comm]; exact R.mul_mem s.2 hx
  refine ⟨∏ t ∈ T, b t, Subalgebra.prod_mem _ fun t _ => hb t, Finset.prod_ne_zero_iff.2 fun t _ => hb0 t,
    fun j => key _ ?_⟩
  rw [hT, Subalgebra.mem_toSubmodule]
  exact Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton R f) j

def conductorSet (R : Subalgebra k K) (p : ℕ) (f : K) : Set K := {x | x ∈ R ∧ ∃ n : ℕ, ∀ i : ℕ, x * f ^ (p ^ n * i) ∈ R}

theorem mul_pow_prime_pow_mul_mem_of_le {R : Subalgebra k K} {p : ℕ} {f x : K} {n n' : ℕ} (hx : ∀ i : ℕ, x * f ^ (p ^ n * i) ∈ R)
    (h : n ≤ n') : ∀ i : ℕ, x * f ^ (p ^ n' * i) ∈ R := by
  intro i
  have : p ^ n' * i = p ^ n * (p ^ (n' - n) * i) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]
  rw [this]; exact hx _

theorem spanIn_conductorSet (R : Subalgebra k K) (p : ℕ) (f : K) : Desingularization.LogRegularModels.spanIn R (conductorSet R p f) = conductorSet R p f := by
  refine Set.ext fun x => ⟨fun hx => ?_, fun hx => Submodule.subset_span hx⟩
  change x ∈ Submodule.span R (conductorSet R p f) at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨R.zero_mem, 0, fun i => by rw [zero_mul]; exact R.zero_mem⟩
  | add x z _ _ hx hz =>
    obtain ⟨hxR, n1, h1⟩ := hx
    obtain ⟨hzR, n2, h2⟩ := hz
    exact ⟨R.add_mem hxR hzR, max n1 n2, fun i => by
      rw [add_mul]; exact R.add_mem (mul_pow_prime_pow_mul_mem_of_le h1 (le_max_left _ _) i) (mul_pow_prime_pow_mul_mem_of_le h2 (le_max_right _ _) i)⟩
  | smul t x _ hx =>
    obtain ⟨hxR, n1, h1⟩ := hx
    refine ⟨?_, n1, fun i => ?_⟩
    · rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem t.2 hxR
    · rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]; exact R.mul_mem t.2 (h1 i)

theorem coeff_mul_of_coeff_eq_C_of_le {σ : Type*} (F G : MvPowerSeries σ K) (cc : K) (dd : σ →₀ ℕ)
    (h : ∀ d' ≤ dd, coeff d' G = coeff d' (C cc)) : coeff dd (F * G) = coeff dd F * cc := by
  classical
  rw [← coeff_mul_C, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq' : q.1 + q.2 = dd := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
  rw [h q.2 (by rw [← hq']; exact le_add_self)]

theorem coeffsIn_conductorSet_of_mem (p : ℕ) [Fact p.Prime] [CharP K p] {R : Subalgebra k K} {f : K} {σ : Type}
    (τ : K →+* MvPowerSeries σ K) (h0 : ∀ g, constantCoeff (τ g) = g) (hK : ∀ g ∈ R, CoeffsIn (R : Set K) (τ g)) :
    ∀ x ∈ conductorSet R p f, CoeffsIn (conductorSet R p f) (τ x) := by
  intro x hx dd
  obtain ⟨hxR, n, hn⟩ := hx
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  refine ⟨hK x hxR dd, max n dd.degree, fun i => ?_⟩
  have hdeg : dd.degree < p ^ max n dd.degree :=
    lt_of_lt_of_le (Nat.lt_pow_self hp1) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hpow : f ^ (p ^ max n dd.degree * i) = (f ^ i) ^ p ^ max n dd.degree := by
    rw [← pow_mul, mul_comm]
  have heq : coeff dd (τ x) * f ^ (p ^ max n dd.degree * i) = coeff dd (τ (x * f ^ (p ^ max n dd.degree * i))) := by
    rw [map_mul, hpow]
    refine (coeff_mul_of_coeff_eq_C_of_le _ _ _ _ fun d' hd' => ?_).symm
    exact PthPowerFiniteness.LowDegreeCoefficients.coeff_pow_pow_eq_coeff_C_of_degree_lt p τ h0 (f ^ i) _ d' (lt_of_le_of_lt (Finsupp.degree_mono hd') hdeg)
  rw [heq]
  exact hK _ (mul_pow_prime_pow_mul_mem_of_le hn (le_max_left _ _) i) dd

theorem subset_closure_generatorSet (p : ℕ) [Fact p.Prime] [CharP K p] (R : Subalgebra k K) {r c d : ℕ} (e : Fin r → Kˣ)
    (y : Fin c → K) (W : Fin d → K) (Q : AddSubmonoid (Fin r → ℤ))
    (hLG : (R : Set K) ⊆ Subring.closure ({x | ∃ a ∈ R, x = a ^ p} ∪ {f | ∃ a ∈ Q, f = laurentMonomial e a} ∪
      Set.range y ∪ Set.range W)) :
    (R : Set K) ⊆ AddSubgroup.closure (generatorSet p e y W R Q) := by
  have hmul : ∀ x ∈ generatorSet p e y W R Q, ∀ z ∈ generatorSet p e y W R Q, x * z ∈ generatorSet p e y W R Q := by
    rintro _ ⟨u, hu, a, ha, α, β, rfl⟩ _ ⟨u', hu', a', ha', α', β', rfl⟩
    refine ⟨u * u', R.mul_mem hu hu', a + a', Q.add_mem ha ha', α + α', β + β', ?_⟩
    simp only [generator, laurentMonomial_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib, mul_pow]
    ring
  have hcl : ∀ x ∈ AddSubgroup.closure (generatorSet p e y W R Q), ∀ z ∈ AddSubgroup.closure (generatorSet p e y W R Q),
      x * z ∈ AddSubgroup.closure (generatorSet p e y W R Q) := by
    intro x hx z hz
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      induction hz using AddSubgroup.closure_induction with
      | mem z hz => exact AddSubgroup.subset_closure (hmul x hx z hz)
      | zero => rw [mul_zero]; exact zero_mem _
      | add z w _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
      | neg z _ h => rw [mul_neg]; exact neg_mem h
    | zero => rw [zero_mul]; exact zero_mem _
    | add x w _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
    | neg x _ h => rw [neg_mul]; exact neg_mem h
  have hone : (1 : K) ∈ generatorSet p e y W R Q :=
    ⟨1, R.one_mem, 0, Q.zero_mem, 0, 0, by simp [generator, laurentMonomial_eq_prod]⟩
  let S : Subring K :=
    { carrier := AddSubgroup.closure (generatorSet p e y W R Q)
      mul_mem' := fun hx hz => hcl _ hx _ hz
      one_mem' := AddSubgroup.subset_closure hone
      add_mem' := fun hx hz => add_mem hx hz
      zero_mem' := zero_mem _
      neg_mem' := fun hx => neg_mem hx }
  have hle : Subring.closure ({x | ∃ a ∈ R, x = a ^ p} ∪ {f | ∃ a ∈ Q, f = laurentMonomial e a} ∪
      Set.range y ∪ Set.range W) ≤ S := by
    rw [Subring.closure_le]
    rintro z (((⟨u, hu, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨j, rfl⟩) | ⟨l, rfl⟩)
    · exact AddSubgroup.subset_closure ⟨u, hu, 0, Q.zero_mem, 0, 0, by simp [generator, laurentMonomial_eq_prod]⟩
    · exact AddSubgroup.subset_closure ⟨1, R.one_mem, a, ha, 0, 0, by simp [generator]⟩
    · exact AddSubgroup.subset_closure ⟨1, R.one_mem, 0, Q.zero_mem, Pi.single j 1, 0, by
        simp [generator, laurentMonomial_eq_prod, Pi.single_apply, pow_ite]⟩
    · exact AddSubgroup.subset_closure ⟨1, R.one_mem, 0, Q.zero_mem, 0, Pi.single l 1, by
        simp [generator, laurentMonomial_eq_prod, Pi.single_apply, pow_ite]⟩
  intro x hx
  exact hle (hLG hx)

end ConductorSet

universe u

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PBasisConstantCoefficient Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.MonomialGenerators Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.ConductorSet

theorem goodPointIsNormalOfFG_of_existsUniqueTaylorMap (k : Type u) [Field k] [Desingularization.LogResolution.FrobeniusFinite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hT : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ExistsUniqueTaylorMap.{u} p) : GoodPointIsNormalOfFG k := by
  intro K _ _ π A R hAfg hAfr hR hgood f hf
  obtain ⟨C⟩ := hgood
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hLA := logCoordPBasisTaylorIntegralOfFG_of_frobeniusFinite k p K π R ⟨A, hAfg, hAfr, hR⟩ C
  have hpb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (logCoordinates C.e C.y C.W) := by rw [← ringExpChar.eq K p]; exact hLA.2.1
  obtain ⟨τ1, h0, he, hy, hW⟩ := TaylorMapLogCoordinates.exists_taylorMap_logCoordinates p hT C.e C.y C.W hpb
  have hK : ∀ g ∈ R, CoeffsIn (R : Set K) (TaylorMapLogCoordinates.toPrimeSubfieldAlgHom k p τ1 g) :=
    hLA.2.2 (TaylorMapLogCoordinates.toPrimeSubfieldAlgHom k p τ1) ⟨h0, he, hy, hW⟩
  have hK1 : ∀ g ∈ R, CoeffsIn (R : Set K) (τ1 g) := hK
  have hAR : A ≤ R := Desingularization.LogResolution.BirationalAlgebra.NormalizedBlowupChart.le_of_mem_spec hR
  obtain ⟨c0, hc0R, hc0, hc0f⟩ := exists_ne_zero_mul_pow_mem_of_isIntegral (R := R) (fun x => by
      obtain ⟨a, ha, b, hb, hb0, hx⟩ := hAfr x
      exact ⟨a, hAR ha, b, hAR hb, hb0, hx⟩) hf
  have hcJ : c0 ∈ conductorSet R p f := ⟨hc0R, 0, fun i => hc0f _⟩
  have hML := eq_spanIn_monomials_of_mem_spec p hAfg hR C (TaylorMapLogCoordinates.toPrimeSubfieldAlgHom k p τ1) (conductorSet R p f) h0 ⟨he, hy, hW⟩ hK
    (fun x hx => hx.1) (spanIn_conductorSet R p f) (coeffsIn_conductorSet_of_mem p τ1 h0 hK1)
  obtain ⟨m, hmJ, a, haQ, rfl⟩ : ∃ m, m ∈ conductorSet R p f ∧ ∃ a ∈ C.Q, m = laurentMonomial C.e a := by
    by_contra hno
    have hempty : conductorSet R p f ∩ {m | ∃ a ∈ C.Q, m = laurentMonomial C.e a} = ∅ := by
      ext m
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hno ⟨m, h⟩
    have hc : c0 ∈ Desingularization.LogRegularModels.spanIn R (conductorSet R p f ∩ {m | ∃ a ∈ C.Q, m = laurentMonomial C.e a}) := hML ▸ hcJ
    rw [hempty] at hc
    simp [Desingularization.LogRegularModels.spanIn] at hc
    exact hc0 hc
  obtain ⟨-, n1, hn1⟩ := hmJ
  obtain ⟨N, hN⟩ := SaturatedMonoidPairing.exists_bound_mem_of_nsmul_add_mem C.Q C.fg C.sat a
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hNn : N < p ^ max n1 N :=
    lt_of_lt_of_le (Nat.lt_pow_self hp1) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hen : laurentMonomial C.e a * f ^ (p ^ max n1 N) ∈ R := by
    have := mul_pow_prime_pow_mul_mem_of_le hn1 (le_max_left n1 N) 1
    rwa [mul_one] at this
  have hyR : ∀ j, C.y j ∈ R := fun j => (PthPowerFiniteness.LocalRingParameters.parameters_mem_nonUnits C j).1
  have hWR : ∀ l, C.W l ∈ R := C.res.1
  have hG := subset_closure_generatorSet p R C.e C.y C.W C.Q (by
    have h := hLA.1
    unfold IsGeneratedByPthPowersAndMonomials at h
    rwa [ringExpChar.eq K p] at h)
  have hM0 : f ^ (p ^ max n1 N) ∈ Desingularization.LogRegularModels.spanIn R (monomialGenerators p C.e C.Q a 0) := by
    have e1 : f ^ (p ^ max n1 N) = (laurentMonomial C.e a * f ^ (p ^ max n1 N)) * laurentMonomial C.e (-a) := by
      rw [mul_comm (laurentMonomial C.e a), mul_assoc, ← laurentMonomial_add, add_neg_cancel, laurentMonomial_eq_prod]
      simp
    rw [e1]
    exact mul_mem_spanIn hen ⟨-a, by simp [C.Q.zero_mem], rfl⟩
  have hdesc : ∀ j ≤ max n1 N, f ^ (p ^ (max n1 N - j)) ∈ Desingularization.LogRegularModels.spanIn R (monomialGenerators p C.e C.Q a j) := by
    intro j
    induction j with
    | zero => intro _; simpa using hM0
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have e2 : f ^ (p ^ (max n1 N - j)) = (f ^ (p ^ (max n1 N - (j + 1)))) ^ p := by
        rw [← pow_mul, ← pow_succ]
        congr 2
        omega
      rw [e2] at h1
      exact mem_spanIn_succ_of_pow_mem_spanIn hpb R C.Q a j hyR hWR hG _ h1
  have hfn := hdesc (max n1 N) le_rfl
  rw [Nat.sub_self, pow_zero, pow_one] at hfn
  have hsub : Desingularization.LogRegularModels.spanIn R (monomialGenerators p C.e C.Q a (max n1 N)) ⊆ (R : Set K) := by
    intro x hx
    change x ∈ Submodule.span R _ at hx
    induction hx using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨b, hb, rfl⟩ := hm
      exact PthPowerFiniteness.LocalRingParameters.laurentMonomial_mem_of_mem_monoid C (hN _ hNn b hb)
    | zero => exact R.zero_mem
    | add x z _ _ hx hz => exact R.add_mem hx hz
    | smul t x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem t.2 hx
  exact hsub hfn

theorem goodPointIsNormalOfFG_of_charP (k : Type u) [Field k] [Desingularization.LogResolution.FrobeniusFinite k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    GoodPointIsNormalOfFG k :=
  goodPointIsNormalOfFG_of_existsUniqueTaylorMap k p (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.existsUniqueTaylorMap p)

theorem goodPointIsNormalOfFG_of_fFiniteCharPos (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : GoodPointIsNormalOfFG k := by
  have h := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k Desingularization.LogResolution.FFiniteCharPos.pos
  haveI : Fact (ringExpChar k).Prime := ⟨h.1⟩
  haveI : CharP k (ringExpChar k) := h.2
  exact goodPointIsNormalOfFG_of_charP k (ringExpChar k)

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite

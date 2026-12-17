import Mathlib
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartMonomials
import Desingularization.SemistableReduction.LogChartAlgebra.SncRegularityResidue
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open IsLocalRing

universe u

namespace Desingularization.WeakFactorization.WeightedMonomials

theorem prod_dvd_of_prime_dvd {S : Type u} [CommRing S] [IsDomain S] {ι : Type*} [DecidableEq ι] (x : ι → S) (s : Finset ι)
    (hp : ∀ i ∈ s, Prime (x i)) (hnd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ x i ∣ x j) (b : S)
    (hb : ∀ i ∈ s, x i ∣ b) : (∏ i ∈ s, x i) ∣ b := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty => simp
  | insert a s ha ih =>
    have hs : (∏ i ∈ s, x i) ∣ b :=
      ih (fun i hi => hp i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj hij => hnd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
        b (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha]
    obtain ⟨c, rfl⟩ := hs
    have hpa : Prime (x a) := hp a (Finset.mem_insert_self a s)
    rcases hpa.dvd_or_dvd (hb a (Finset.mem_insert_self a s)) with h1 | h1
    · exfalso
      obtain ⟨j, hj, hdj⟩ := (hpa.dvd_finsetProd_iff x).1 h1
      have haj : a ≠ j := by
        rintro rfl
        exact ha hj
      exact hnd a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj) haj hdj
    · obtain ⟨d, rfl⟩ := h1
      exact ⟨d, by ring⟩

theorem linearIndependent_cotangent_of_span_eq {S : Type u} [CommRing S] [IsRegularLocalRing S] {ι : Type*} [Fintype ι] (f : ι → S)
    (hf : ∀ t, f t ∈ maximalIdeal S) (hspan : Ideal.span (Set.range f) = maximalIdeal S)
    (hdim : ringKrullDim S = (Fintype.card ι : WithBot ℕ∞)) :
    LinearIndependent (ResidueField S) (fun t => (maximalIdeal S).toCotangent ⟨f t, hf t⟩) := by
  have hspanM : Submodule.span S (Set.range (fun t => (⟨f t, hf t⟩ : maximalIdeal S))) = ⊤ := by
    apply Submodule.map_injective_of_injective (maximalIdeal S).injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    exact hspan
  have htop : Submodule.span (ResidueField S)
      (Set.range (fun t => (maximalIdeal S).toCotangent ⟨f t, hf t⟩)) = ⊤ := by
    rw [Set.range_comp' ((maximalIdeal S).toCotangent) (fun t => (⟨f t, hf t⟩ : maximalIdeal S))]
    exact IsLocalRing.CotangentSpace.span_image_eq_top_iff.2 hspanM
  have hfin : (Module.finrank (ResidueField S) (IsLocalRing.CotangentSpace S) : WithBot ℕ∞) =
      (Fintype.card ι : WithBot ℕ∞) :=
    ((IsRegularLocalRing.iff_finrank_cotangentSpace S).1 inferInstance).trans hdim
  have hfin' : Fintype.card ι = Module.finrank (ResidueField S) (IsLocalRing.CotangentSpace S) := by
    exact_mod_cast hfin.symm
  exact linearIndependent_of_top_le_span_of_card_eq_finrank htop.ge hfin'

theorem prime_of_linearIndependent_cotangent {S : Type u} [CommRing S] [IsRegularLocalRing S] {ι : Type*} (f : ι → S)
    (hf : ∀ t, f t ∈ maximalIdeal S)
    (hli : LinearIndependent (ResidueField S) (fun t => (maximalIdeal S).toCotangent ⟨f t, hf t⟩)) (t : ι) :
    Prime (f t) := by
  have hne : (maximalIdeal S).toCotangent ⟨f t, hf t⟩ ≠ 0 := hli.ne_zero t
  have hsq : f t ∉ maximalIdeal S ^ 2 := fun h => hne ((Ideal.toCotangent_eq_zero _ _).2 h)
  have h0 : f t ≠ 0 := by
    intro h
    apply hsq
    rw [h]
    exact Submodule.zero_mem _
  have : IsRegularLocalRing (S ⧸ Ideal.span {f t}) :=
    Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isRegularLocalRing_quotient_span_singleton
      (hf t) hsq
  have hdom : IsDomain (S ⧸ Ideal.span {f t}) := inferInstance
  exact (Ideal.span_singleton_prime h0).1 ((Ideal.Quotient.isDomain_iff_prime _).1 hdom)

theorem not_dvd_of_linearIndependent_cotangent {S : Type u} [CommRing S] [IsLocalRing S] {ι : Type*} (f : ι → S)
    (hf : ∀ t, f t ∈ maximalIdeal S)
    (hli : LinearIndependent (ResidueField S) (fun t => (maximalIdeal S).toCotangent ⟨f t, hf t⟩)) (t t' : ι)
    (htt : t ≠ t') : ¬ f t ∣ f t' := by
  rintro ⟨c, hc⟩
  have hel : (⟨f t', hf t'⟩ : maximalIdeal S) = c • (⟨f t, hf t⟩ : maximalIdeal S) := by
    ext
    simp [hc, mul_comm]
  have key : (maximalIdeal S).toCotangent ⟨f t', hf t'⟩ =
      (algebraMap S (ResidueField S) c) • (maximalIdeal S).toCotangent ⟨f t, hf t⟩ := by
    rw [hel, map_smul, algebraMap_smul]
  have hinj : Function.Injective ![t', t] := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (by simpa using hij) (Ne.symm htt)
    · exact absurd (by simpa using hij) htt
    · rfl
  have h2 := hli.comp ![t', t] hinj
  have h3 : LinearIndependent (ResidueField S)
      ![(maximalIdeal S).toCotangent ⟨f t', hf t'⟩, (maximalIdeal S).toCotangent ⟨f t, hf t⟩] := by
    convert h2 using 1
    ext i
    fin_cases i <;> rfl
  obtain ⟨h4, -⟩ := LinearIndependent.pair_iff.1 h3 1 (-(algebraMap S (ResidueField S) c)) (by
    rw [key]
    simp)
  exact one_ne_zero h4

end Desingularization.WeakFactorization.WeightedMonomials

open IsLocalRing Desingularization.SemistableReduction.BallPresentations

namespace Desingularization.WeakFactorization.WeightedMonomials

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem key_integrality (R : Subalgebra k K) (hreg : IsRegularLocalRing R)
    (hfr : ∀ x : K, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x = a / b)
    {ι : Type*} [Fintype ι] (f : ι → K) (hfR : ∀ t, f t ∈ R) (hmax : _root_.Desingularization.LogRegularModels.nonUnits R = _root_.Desingularization.LogRegularModels.spanIn R (Set.range f))
    (hdim : ringKrullDim R = (Fintype.card ι : WithBot ℕ∞))
    {a : ℕ} (emb : Fin a → ι) (hemb : Function.Injective emb)
    (N : ℕ) (hN : 0 < N) (e : Fin a → ℕ) (he : ∀ i, e i < N) (h : K)
    (hh : h ^ N * ∏ i, f (emb i) ^ e i ∈ R) : h ∈ R := by
  classical
  have : IsIntegrallyClosed R :=
    Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing R
  have : IsFractionRing R K := by
    refine IsFractionRing.of_field R K (fun z => ?_)
    obtain ⟨x, hx, y, hy, -, hz⟩ := hfr z
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, hz⟩
  obtain ⟨g, hgK⟩ : ∃ g : ι → R, ∀ t, (g t : K) = f t := ⟨fun t => ⟨f t, hfR t⟩, fun t => rfl⟩
  have hgmax : ∀ t, g t ∈ maximalIdeal R := by
    intro t
    have hmem : ((g t : R) : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R := by
      rw [hmax, hgK]
      exact Submodule.subset_span ⟨t, rfl⟩
    exact (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity.coe_mem_nonUnits_iff_mem_maximalIdeal
      R (g t)).1 hmem
  have hgspan : Ideal.span (Set.range g) = maximalIdeal R := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨t, rfl⟩
      exact hgmax t
    · intro x hx
      have hxK : (x : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R (Set.range f) := by
        rw [← hmax]
        exact (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity.coe_mem_nonUnits_iff_mem_maximalIdeal
          R x).2 hx
      have hfun : (Algebra.linearMap R K) ∘ g = f := funext hgK
      have hmap : Submodule.map (Algebra.linearMap R K) (Ideal.span (Set.range g)) =
          Submodule.span R (Set.range f) := by
        rw [Ideal.span, Submodule.map_span, ← Set.range_comp, hfun]
      have hxm : (x : K) ∈ Submodule.map (Algebra.linearMap R K) (Ideal.span (Set.range g)) := by
        rw [hmap]
        exact hxK
      obtain ⟨y, hy, hyx⟩ := hxm
      have hyx' : y = x := Subtype.ext hyx
      rw [← hyx']
      exact hy
  have hli := linearIndependent_cotangent_of_span_eq g hgmax hgspan hdim
  have hprime : ∀ t, Prime (g t) := fun t => prime_of_linearIndependent_cotangent g hgmax hli t
  have hnd : ∀ t t', t ≠ t' → ¬ g t ∣ g t' :=
    fun t t' htt => not_dvd_of_linearIndependent_cotangent g hgmax hli t t' htt
  obtain ⟨c0, hc0⟩ : ∃ c0 : R, (c0 : K) = h ^ N * ∏ i, f (emb i) ^ e i := ⟨⟨_, hh⟩, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : R, P = ∏ i, g (emb i) := ⟨_, rfl⟩
  have hPK : (P : K) = ∏ i, f (emb i) := by
    rw [hP]
    push_cast
    simp only [hgK]
  have hyR : (h * (P : K)) ^ N = (c0 : K) * ∏ i, f (emb i) ^ (N - e i) := by
    rw [hc0, hPK, mul_pow, ← Finset.prod_pow, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← pow_add, Nat.add_sub_cancel' (he i).le]
  have hint : IsIntegral R (h * (P : K)) := by
    refine IsIntegral.of_pow hN ?_
    rw [hyR]
    have hmem : (c0 : K) * ∏ i, f (emb i) ^ (N - e i) ∈ R :=
      R.mul_mem c0.2 (R.prod_mem (fun i _ => R.pow_mem (hfR (emb i)) _))
    have hval : (c0 : K) * ∏ i, f (emb i) ^ (N - e i) = algebraMap R K ⟨_, hmem⟩ := rfl
    rw [hval]
    exact isIntegral_algebraMap
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hr' : (r : K) = h * (P : K) := hr
  have hrel : r ^ N * ∏ i, g (emb i) ^ e i = P ^ N * c0 := by
    apply Subtype.ext
    push_cast
    simp only [hgK]
    rw [hr', hc0, hPK]
    ring
  have hdvd : ∀ i, g (emb i) ∣ r := by
    intro i
    have h1 : g (emb i) ^ N ∣ r ^ N * ∏ j, g (emb j) ^ e j := by
      rw [hrel, hP, ← Finset.prod_pow]
      exact Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
    rw [← Finset.mul_prod_erase Finset.univ (fun j => g (emb j) ^ e j) (Finset.mem_univ i)] at h1
    have h2 : g (emb i) ^ e i * g (emb i) ^ (N - e i) ∣
        g (emb i) ^ e i * (r ^ N * ∏ j ∈ Finset.univ.erase i, g (emb j) ^ e j) := by
      rw [← pow_add, Nat.add_sub_cancel' (he i).le]
      calc g (emb i) ^ N ∣ r ^ N * (g (emb i) ^ e i * ∏ j ∈ Finset.univ.erase i, g (emb j) ^ e j) := h1
        _ = g (emb i) ^ e i * (r ^ N * ∏ j ∈ Finset.univ.erase i, g (emb j) ^ e j) := by ring
    have h0 : g (emb i) ^ e i ≠ 0 := pow_ne_zero _ (hprime _).ne_zero
    have h3 := (mul_dvd_mul_iff_left h0).1 h2
    have hNe : N - e i ≠ 0 := by
      have := he i
      omega
    have h4 : g (emb i) ∣ r ^ N * ∏ j ∈ Finset.univ.erase i, g (emb j) ^ e j :=
      (dvd_pow_self _ hNe).trans h3
    rcases (hprime _).dvd_or_dvd h4 with h5 | h5
    · exact (hprime _).dvd_of_dvd_pow h5
    · exfalso
      obtain ⟨j, hj, hdj⟩ := ((hprime _).dvd_finsetProd_iff _).1 h5
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      exact hnd (emb i) (emb j) (fun hij => hji (hemb hij).symm) ((hprime _).dvd_of_dvd_pow hdj)
  have hPr : P ∣ r := by
    rw [hP]
    exact prod_dvd_of_prime_dvd (fun i => g (emb i)) Finset.univ (fun i _ => hprime _)
      (fun i _ j _ hij => hnd _ _ (fun h' => hij (hemb h'))) r (fun i _ => hdvd i)
  obtain ⟨q, rfl⟩ := hPr
  have hP0 : (P : K) ≠ 0 := by
    rw [hPK]
    refine Finset.prod_ne_zero_iff.2 (fun i _ => ?_)
    rw [← hgK]
    intro h0
    exact (hprime (emb i)).ne_zero (by exact_mod_cast h0)
  have hq : (P : K) * (q : K) = h * (P : K) := by
    rw [← hr']
    rfl
  have hhq : h = (q : K) := by
    apply mul_right_cancel₀ hP0
    rw [← hq, mul_comm]
  rw [hhq]
  exact q.2

end Desingularization.WeakFactorization.WeightedMonomials

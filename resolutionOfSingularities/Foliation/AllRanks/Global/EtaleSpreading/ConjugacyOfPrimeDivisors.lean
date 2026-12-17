import Foliation.AllRanks.Global.EtaleSpreading.ConjugacyOverOneChart
import Foliation.AllRanks.Global.EtaleSpreading.AdaptedNeighbourhoodExistence
import Foliation.AllRanks.Local.Uniformization.EveryValuation

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem exists_prime_toE_of_mem_spec [Desingularization.PerfectBaseField k] {A R : Subalgebra k K} (hR : R ∈ spec A) :
    ∃ q : Ideal (Statement.mapToExtension K A), q.IsPrime ∧ Statement.RationalCharts.localizationAt (Statement.mapToExtension K A) q = Statement.mapToExtension K R ∧
      ∀ (a : Statement.mapToExtension K A) (x : K), (x : E) = a → (a ∈ q ↔ ¬ IsUnitIn R x) := by
  have hloc : IsLocalizationOf A R := ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.mp hR).2
  haveI : IsLocalRing R := (ChartProperties.subalgebraSpectrumProperties k).loc_iff.mp ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.mp hR).1
  let q : Ideal (Statement.mapToExtension K A) := (IsLocalRing.maximalIdeal R).comap (Local.Uniformization.inclusionToOverring hloc.1).toRingHom
  have hq : q.IsPrime := Ideal.comap_isPrime _ _
  have hqm : ∀ a, a ∈ q ↔ ¬ IsUnitIn R (Local.Uniformization.inclusionToOverring hloc.1 a) := by
    intro a
    rw [(ChartProperties.subalgebraSpectrumProperties k).isU_iff]
    exact IsLocalRing.mem_maximalIdeal _
  refine ⟨q, hq, Local.Uniformization.locAt_toE hloc q hq hqm, fun a x hx => ?_⟩
  have e : ((Local.Uniformization.inclusionToOverring hloc.1 a : R) : K) = x := Subtype.ext ((Local.Uniformization.inclusionToOverring_coe hloc.1 a).trans hx.symm)
  rw [hqm a, e]

theorem comap_radical_span_le_prime (A : Subalgebra k E) (p : Ideal A) (hp : p.IsPrime) (g : E) (hg : g ∈ A) (Q : Ideal A)
    (hQ : Q.IsPrime) (hQp : Q ≤ p) (hgQ : (⟨g, hg⟩ : A) ∈ Q) :
    (Ideal.span {(⟨g, Local.Slicing.le_localizationAt A p hp hg⟩ : Statement.RationalCharts.localizationAt A p)}).radical.comap
      (Subalgebra.inclusion (Local.Slicing.le_localizationAt A p hp)) ≤ Q := by
  intro a ha
  obtain ⟨N, hN⟩ := ha
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hN
  obtain ⟨u, s, hs, hcus⟩ := (Local.Slicing.mem_localizationAt_iff A p hp (c : E)).1 c.2
  have hs0 := Local.Slicing.coe_ne_zero_of_not_mem_prime A p hp hs
  have hcE : (c : E) * g = (a : E) ^ N := by
    have h := congrArg (fun w : Statement.RationalCharts.localizationAt A p => (w : E)) hc
    simpa using h
  have he : s * a ^ N = u * ⟨g, hg⟩ := by
    apply Subtype.ext
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow]
    rw [← hcE, hcus]
    field_simp
  have hsQ : s ∉ Q := fun h => hs (hQp h)
  have hmem : s * a ^ N ∈ Q := by rw [he]; exact Q.mul_mem_left u hgQ
  exact hQ.mem_of_pow_mem N ((hQ.mem_or_mem hmem).resolve_left hsQ)

set_option maxHeartbeats 800000 in

theorem exists_nbhd_rootDivisorsConjugateOn (hS : FoliationSetting K F X π) (P : StrongVGPoint K F X π) (A : Subalgebra k K) (hch : IsAffineChart A)
    (hyA : P.point ∈ spec A) (hAW : spec A ⊆ P.model) (hGA : ∀ i, P.equations i ∈ A) :
    ∃ N, IsOpenSubspace N P.model ∧ P.point ∈ N ∧ RootDivisorsConjugateOn K N P.roots P.rootDegree := by
  haveI : IsAlgClosed k := hS.1
  haveI : CharZero k := hS.2.1
  haveI : IsAlgClosed E := hS.2.2.1
  haveI : Algebra.IsAlgebraic K E := hS.2.2.2.1
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hm : 0 < P.rootDegree := P.isStronglyVeryGood_roots.1.1.1
  have hGn : ∀ i, P.roots i ^ P.rootDegree = toEFamily P.equations i := fun i => P.isStronglyVeryGood_roots.1.1.2.2.1 i
  obtain ⟨hAK, hfg, hfrac, hic⟩ := Local.Uniformization.toE_fg_isIntegrallyClosed_of_isChart hch
  haveI : Algebra.FiniteType k (Statement.mapToExtension K A) := (Subalgebra.fg_iff_finiteType (Statement.mapToExtension K A)).mp hfg
  haveI : IsNoetherianRing (Statement.mapToExtension K A) := Algebra.FiniteType.isNoetherianRing k (Statement.mapToExtension K A)
  have hAK' : ∀ z ∈ (Statement.mapToExtension K A), z ∈ K := fun z hz => hAK hz
  have hGe : ∀ i, toEFamily P.equations i ∈ (Statement.mapToExtension K A) := fun i => Subalgebra.mem_map.mpr ⟨P.equations i, hGA i, rfl⟩

  obtain ⟨p, hp, hyE, hpm⟩ := exists_prime_toE_of_mem_spec (K := K) hyA
  have hAO : (Statement.mapToExtension K A) ≤ Statement.RationalCharts.localizationAt (Statement.mapToExtension K A) p := Local.Slicing.le_localizationAt (Statement.mapToExtension K A) p hp
  haveI := Local.Slicing.isLocalRing_localizationAt (Statement.mapToExtension K A) p hp
  haveI := Local.Slicing.isNoetherianRing_localizationAt (Statement.mapToExtension K A) p hp hfg
  haveI := Local.Slicing.isIntegrallyClosed_localizationAt (Statement.mapToExtension K A) p hp hic
  have hOK := Local.Uniformization.locAt_subset_field K (Statement.mapToExtension K A) hAK' p
  have hfracO : ∀ x ∈ K, ∃ a ∈ Statement.RationalCharts.localizationAt (Statement.mapToExtension K A) p, ∃ b ∈ Statement.RationalCharts.localizationAt (Statement.mapToExtension K A) p, b ≠ 0 ∧ x = a / b := by
    intro x hx
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x hx
    exact ⟨a, hAO ha, b, hAO hb, hb0, rfl⟩
  have hWp : IsWeakKummerData K (Statement.RationalCharts.localizationAt (Statement.mapToExtension K A) p) (toEFamily P.equations) P.roots P.rootDegree := by rw [hyE]; exact P.isStronglyVeryGood_roots.1.1

  let T : Fin P.numEquations → Ideal (Statement.mapToExtension K A) := fun i =>
    (Ideal.span {(⟨toEFamily P.equations i, hAO (hGe i)⟩ : Statement.RationalCharts.localizationAt (Statement.mapToExtension K A) p)}).radical.comap (Subalgebra.inclusion hAO)
  have hTp : ∀ i, (T i).IsPrime := by
    intro i
    haveI := radical_span_isPrime_of_elementwise (Statement.RationalCharts.localizationAt (Statement.mapToExtension K A) p) (toEFamily P.equations i) (hAO (hGe i))
      (radical_prime_elementwise_of_isWeakKummerData K (Statement.RationalCharts.localizationAt (Statement.mapToExtension K A) p) hOK hfracO (toEFamily P.equations) P.roots hWp i)
    exact Ideal.comap_isPrime _ _
  have hTG : ∀ i, (⟨toEFamily P.equations i, hGe i⟩ : (Statement.mapToExtension K A)) ∈ T i := by
    intro i
    simp only [T, Ideal.mem_comap, Subalgebra.inclusion_mk]
    exact Ideal.le_radical (Ideal.mem_span_singleton_self _)
  have hTle : ∀ i (Q : Ideal (Statement.mapToExtension K A)), Q.IsPrime → Q ≤ p → (⟨toEFamily P.equations i, hGe i⟩ : (Statement.mapToExtension K A)) ∈ Q → T i ≤ Q :=
    fun i Q hQ hQp hGQ => comap_radical_span_le_prime (Statement.mapToExtension K A) p hp (toEFamily P.equations i) (hGe i) Q hQ hQp hGQ

  have hfin : ∀ i, (Ideal.span {(⟨toEFamily P.equations i, hGe i⟩ : (Statement.mapToExtension K A))}).minimalPrimes.Finite := fun i =>
    Ideal.finite_minimalPrimes_of_isNoetherianRing (Statement.mapToExtension K A) _
  let aQ : Ideal (Statement.mapToExtension K A) → (Statement.mapToExtension K A) := fun Q => if h : Q ≤ p then 1 else (SetLike.not_le_iff_exists.mp h).choose
  have haQp : ∀ Q, aQ Q ∉ p := by
    intro Q
    by_cases h : Q ≤ p
    · simp only [aQ, dif_pos h]; exact fun h1 => hp.ne_top ((Ideal.eq_top_iff_one p).mpr h1)
    · simp only [aQ, dif_neg h]; exact (SetLike.not_le_iff_exists.mp h).choose_spec.2
  have haQQ : ∀ Q, ¬ Q ≤ p → aQ Q ∈ Q := by
    intro Q h
    simp only [aQ, dif_neg h]; exact (SetLike.not_le_iff_exists.mp h).choose_spec.1
  let f : (Statement.mapToExtension K A) := ∏ i, ∏ Q ∈ (hfin i).toFinset, aQ Q
  have hfp : f ∉ p := by
    have : f ∈ p.primeCompl :=
      Submonoid.prod_mem _ (fun i _ => Submonoid.prod_mem _ (fun Q _ => haQp Q))
    exact this
  have hfQ : ∀ i Q, Q ∈ (Ideal.span {(⟨toEFamily P.equations i, hGe i⟩ : (Statement.mapToExtension K A))}).minimalPrimes → ¬ Q ≤ p → f ∈ Q := by
    intro i Q hQ hQp
    have hd : aQ Q ∣ f := (Finset.dvd_prod_of_mem _ ((hfin i).mem_toFinset.mpr hQ)).trans
      (Finset.dvd_prod_of_mem (fun j => ∏ Q ∈ (hfin j).toFinset, aQ Q) (Finset.mem_univ i))
    obtain ⟨c, hc⟩ := hd
    rw [hc]; exact Q.mul_mem_right c (haQQ Q hQp)

  obtain ⟨hfK, hfKA'⟩ := Local.Uniformization.mem_toE.1 f.2
  obtain ⟨fK, hfKA, hfKe⟩ : ∃ fK : K, fK ∈ A ∧ (fK : E) = f := ⟨⟨(f : E), hfK⟩, hfKA', rfl⟩
  have hfyu : IsUnitIn P.point fK := not_not.mp ((hpm f fK hfKe).not.mp hfp)
  obtain ⟨hch', hsp'⟩ := (ChartProperties.subalgebraSpectrumProperties k).away_chart hch hfKA hfyu.2.1
  refine ⟨spec (away A fK), ⟨fun R hR => hAW (by rw [hsp'] at hR; exact hR.1),
    fun R hR => ⟨away A fK, hch', hR, subset_rfl⟩⟩, by rw [hsp']; exact ⟨hyA, hfyu⟩, ?_⟩

  have hTq : ∀ (R : Subalgebra k K), R ∈ spec (away A fK) → ∀ i, ∃ q : Ideal (Statement.mapToExtension K A), q.IsPrime ∧
      Statement.RationalCharts.localizationAt (Statement.mapToExtension K A) q = Statement.mapToExtension K R ∧
      ∀ Q : Ideal (Statement.mapToExtension K A), Q.IsPrime → Q ≤ q → (⟨toEFamily P.equations i, hGe i⟩ : (Statement.mapToExtension K A)) ∈ Q →
        (∀ q' : Ideal (Statement.mapToExtension K A), q'.IsPrime → (⟨toEFamily P.equations i, hGe i⟩ : (Statement.mapToExtension K A)) ∈ q' → q' ≤ Q → q' = Q) → Q = T i := by
    intro R hR i
    rw [hsp'] at hR
    obtain ⟨hRA, hRu⟩ := hR
    obtain ⟨q, hq, hqE, hqm⟩ := exists_prime_toE_of_mem_spec (K := K) hRA
    have hfq : f ∉ q := fun h => (hqm f fK hfKe).1 h hRu
    refine ⟨q, hq, hqE, fun Q hQ hQq hGQ hmin => ?_⟩
    have hQmin : Q ∈ (Ideal.span {(⟨toEFamily P.equations i, hGe i⟩ : (Statement.mapToExtension K A))}).minimalPrimes := by
      refine ⟨⟨hQ, (Ideal.span_singleton_le_iff_mem Q).mpr hGQ⟩, fun q' hq' hle => ?_⟩
      exact (hmin q' hq'.1 ((Ideal.span_singleton_le_iff_mem q').mp hq'.2) hle).ge
    by_cases hQp : Q ≤ p
    · exact (hmin (T i) (hTp i) (hTG i) (hTle i Q hQ hQp hGQ)).symm
    · exact absurd (hQq (hfQ i Q hQmin hQp)) hfq
  intro i R₁ hR₁ R₂ hR₂ P₁ P₂ hP₁ hP₂ hh₁ hh₂ hn₁ hn₂
  obtain ⟨q₁, hq₁, he₁, hT₁⟩ := hTq R₁ hR₁ i
  obtain ⟨q₂, hq₂, he₂, hT₂⟩ := hTq R₂ hR₂ i
  exact conj_primeDivisors_over_chart K (Statement.mapToExtension K A) hAK' hfg hic hfrac hm (toEFamily P.equations) P.roots hGe hGn i (T i) q₁ q₂ hq₁ hq₂ hT₁ hT₂
    (Statement.mapToExtension K R₁) (Statement.mapToExtension K R₂) he₁ he₂ P₁ P₂ hP₁ hP₂ hh₁ hh₂ hn₁ hn₂

variable (K F X π)

theorem rootDivisorsConjugateSpreads_holds : RootDivisorsConjugateSpreads K F X π := by
  intro hS P
  haveI : CharZero k := hS.2.1
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hGy : ∀ i, P.equations i ∈ P.point := by
    intro i
    obtain ⟨c, hc, hce⟩ := Subalgebra.mem_map.mp (P.isStronglyVeryGood_roots.1.1.2.1 i)
    have : c = P.equations i := Subtype.ext hce
    exact this ▸ hc
  obtain ⟨A₀, hA₀, hyA₀, hA₀W⟩ := (ChartProperties.normalVarietyProperties k).pt P.isNormalVariety P.point_mem
  obtain ⟨f₀, hf₀A, hf₀u, hT₀⟩ := (ChartProperties.subalgebraSpectrumProperties k).spread hyA₀ (Set.finite_range P.equations)
    (by rintro _ ⟨i, rfl⟩; exact hGy i)
  obtain ⟨hch, hsp⟩ := (ChartProperties.subalgebraSpectrumProperties k).away_chart hA₀ hf₀A hf₀u.2.1
  exact exists_nbhd_rootDivisorsConjugateOn hS P (away A₀ f₀) hch (by rw [hsp]; exact ⟨hyA₀, hf₀u⟩)
    (by rw [hsp]; exact fun R hR => hA₀W hR.1) (fun i => hT₀ ⟨i, rfl⟩)

end Foliation.AllRanks.Global.EtaleSpreading

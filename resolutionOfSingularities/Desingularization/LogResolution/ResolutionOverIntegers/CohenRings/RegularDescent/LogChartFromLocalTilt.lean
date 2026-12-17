import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.QuotientEquivAway
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FaithfulChartData
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace CompletedCoordinateChart
namespace PBasisLocalization

open IsLocalRing

theorem monomial_append_zero {R : Type*} [CommRing R] {r c : ℕ} (x : Fin r → R) (w : Fin c → R) (α : Fin r → ℕ) :
    monomial (Fin.append x w) (Fin.append α (fun _ => 0)) = monomial x α := by
  unfold monomial
  rw [Fin.prod_univ_add]
  simp

theorem mem_nonZeroDivisors_of_isSMulRegular {R : Type*} [CommRing R] {f : R} (h : IsSMulRegular R f) : f ∈ nonZeroDivisors R :=
  mem_nonZeroDivisors_iff_left.2 fun y hy => h (show f • y = f • (0 : R) by rw [smul_eq_mul, smul_eq_mul, hy, mul_zero])

theorem monomial_ne_zero {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] (q : Ideal A) [q.IsPrime] (R0 : Type*) [CommRing R0]
    [Algebra A R0] [IsLocalization.AtPrime R0 q] {r : ℕ} (x : Fin r → A) (α : Fin r → ℕ)
    (hrsop : (Ideal.span (Set.range fun i => algebraMap A R0 (x i)) : Set R0) = nonunits R0)
    (hdim : ringKrullDim R0 = r) : monomial x α ≠ 0 := by
  haveI : IsLocalRing R0 := IsLocalization.AtPrime.isLocalRing R0 q
  haveI : IsNoetherianRing R0 := IsLocalization.isNoetherianRing q.primeCompl R0 inferInstance
  intro h0
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h0
  have hxi : x i = 0 := pow_eq_zero_iff'.1 hi |>.1
  set f := fun i => algebraMap A R0 (x i)
  have hmax : maximalIdeal R0 = Ideal.span (Set.range f \ {0}) := by
    rw [Ideal.span_sdiff_singleton_zero]; ext z
    rw [← SetLike.mem_coe, ← SetLike.mem_coe (x := z) (p := Ideal.span _), hrsop]; rfl
  have h0mem : (0 : R0) ∈ Set.range f := ⟨i, by simp [f, hxi]⟩
  have h1 := ringKrullDim_le_spanFinrank_maximalIdeal (R := R0)
  rw [hmax, hdim] at h1
  have h2 := Submodule.spanFinrank_span_le_ncard_of_finite (R := R0) (Set.toFinite (Set.range f \ {0}))
  rw [Set.ncard_sdiff_singleton_of_mem h0mem] at h2
  have h3 := ncard_range_le f
  have hr : 0 < r := Fin.pos i
  have h4 : (r : WithBot ℕ∞) ≤ ((r - 1 : ℕ) : WithBot ℕ∞) := by
    refine h1.trans ?_
    exact_mod_cast h2.trans (Nat.sub_le_sub_right h3 1)
  have h5 : r ≤ r - 1 := by exact_mod_cast h4
  omega

end PBasisLocalization

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.PBasisLocalization IsLocalRing

theorem logChartExistsAtPrime_of_localTiltExists {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] (hLocalTilt : LocalTiltExists Λ)
    (hK2 : ∀ (p : ℕ) [Fact p.Prime], PBasisOfRegularLocalRing.{u} p) (hN : ∀ (p : ℕ) [Fact p.Prime], PBasisSpreadsOut.{u} p)
    (hReg : ∀ (p : ℕ) [Fact p.Prime], KunzRegularity.{u} p) : LogChartExistsAtPrime Λ := by
  intro p _ κ _ _ red e m s t φ hB A _ _ _ _ q _ R0 _ _ _ r x α g1 hα hpg hsc hrsop hdimR
  classical
  haveI : IsNoetherianRing Λ := FrobeniusLiftBase.isNoetherianRing_of_frobeniusLiftBase hB
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing Λ A
  haveI : IsLocalRing R0 := IsLocalization.AtPrime.isLocalRing R0 q
  have hκ : (frobenius κ p).Finite :=
    MixedTaylorPresentation.PBasisKaehler.finite_frobenius_of_isPBasisOfRing p _ ((isPBasis_iff_isPBasisOfRing _).1 hB.pbasis)
  have hxq : ∀ i, x i ∈ q := by
    intro i
    have h1 : algebraMap A R0 (x i) ∈ (Ideal.span (Set.range fun i => algebraMap A R0 (x i)) : Set R0) :=
      Ideal.subset_span ⟨i, rfl⟩
    rw [hrsop] at h1
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff R0 q (x i)).1 ((mem_maximalIdeal _).2 h1)
  have hmΛ : ∀ a ∈ maximalIdeal Λ,
      algebraMap A R0 (algebraMap Λ A a) ∈ Ideal.span {algebraMap A R0 (monomial x α)} := by
    intro a ha
    rw [hB.maxl] at ha
    have hle : Ideal.span (insert (p : Λ) (Set.range t)) ≤
        (Ideal.span {algebraMap A R0 (monomial x α)}).comap ((algebraMap A R0).comp (algebraMap Λ A)) := by
      rw [Ideal.span_le]
      rintro _ (rfl | ⟨i, rfl⟩)
      · rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.comp_apply, map_natCast, hpg, map_mul]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
      · exact hsc i
    exact hle ha
  obtain ⟨h0, hh0, Rb, _, _, _, X, eb0, hXr, heb0⟩ := hLocalTilt p κ red e m s t φ hB A q R0 r x α hα hmΛ hrsop hdimR
  haveI : IsNoetherianRing Rb := Algebra.FiniteType.isNoetherianRing κ Rb
  have hXnzd := mem_nonZeroDivisors_of_isSMulRegular hXr
  let B0 := Localization.Away h0
  have hpow : Submonoid.powers h0 ≤ nonZeroDivisors A :=
    powers_le_nonZeroDivisors_of_noZeroDivisors (fun h => hh0 (h ▸ q.zero_mem))
  haveI : IsDomain B0 := IsLocalization.isDomain_localization hpow
  haveI : IsNoetherianRing B0 := IsLocalization.isNoetherianRing (Submonoid.powers h0) B0 inferInstance
  have hdisj : Disjoint (Submonoid.powers h0 : Set A) q := by
    rw [Set.disjoint_left]; rintro _ ⟨k, rfl⟩ hk; exact hh0 (Ideal.IsPrime.mem_of_pow_mem ‹_› k hk)
  obtain ⟨Q0, hQ0def⟩ : ∃ Q0 : Ideal B0, Q0 = q.map (algebraMap A B0) := ⟨_, rfl⟩
  haveI hQ0 : Q0.IsPrime := hQ0def ▸ IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers h0) B0 q ‹_› hdisj
  have hQ0u : Q0.comap (algebraMap A B0) = q := by
    rw [hQ0def]; exact IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers h0) B0 ‹_› hdisj
  let xS : Fin r → B0 := fun i => algebraMap A B0 (x i)
  have hxSm : monomial xS α = algebraMap A B0 (monomial x α) := (map_monomial _ x α).symm
  have hxne := monomial_ne_zero q R0 x α hrsop hdimR
  have hreg : monomial xS α ∈ nonZeroDivisors B0 := by
    rw [hxSm, mem_nonZeroDivisors_iff_ne_zero]
    exact fun h => hxne ((IsLocalization.injective B0 hpow) (by rw [h, map_zero]))
  have hxQ : ∀ i, xS i ∈ Q0 := fun i => hQ0def ▸ Ideal.mem_map_of_mem _ (hxq i)
  have hht : Q0.height = r := by
    have h1 : (Q0.comap (algebraMap A B0)).height = Q0.height :=
      IsLocalization.height_under (Submonoid.powers h0) Q0
    rw [← h1, hQ0u]
    have h2 := IsLocalization.AtPrime.ringKrullDim_eq_height q R0
    rw [hdimR] at h2
    exact_mod_cast h2.symm
  have hspan : ∀ y : A, algebraMap A R0 y ∈ maximalIdeal R0 →
      algebraMap A R0 y ∈ (Ideal.span (Set.range x)).map (algebraMap A R0) := by
    intro y hy
    rw [Ideal.map_span, ← Set.range_comp]
    have h1 : algebraMap A R0 y ∈ (Ideal.span (Set.range fun i => algebraMap A R0 (x i)) : Set R0) := by
      rw [hrsop]; exact (mem_maximalIdeal _).1 hy
    exact h1
  have hgen : ∀ y ∈ Q0, ∃ v ∉ Q0, v * y ∈ Ideal.span (Set.range xS) := by
    intro y hy
    rw [hQ0def] at hy
    obtain ⟨⟨a, sp⟩, hya⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers h0) B0).1 hy
    have ha' := hspan a ((IsLocalization.AtPrime.to_map_mem_maximal_iff R0 q a).2 a.2)
    obtain ⟨⟨i0, u⟩, hua⟩ := (IsLocalization.mem_map_algebraMap_iff q.primeCompl R0).1 ha'
    have h0' : algebraMap A R0 ((a : A) * u - i0) = 0 := by rw [map_sub, map_mul, hua, sub_self]
    obtain ⟨m', hm0⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl R0 _).1 h0'
    have hMulMemSpan : ((m' : A) * u) * a ∈ Ideal.span (Set.range x) := by
      have : ((m' : A) * u) * a = (m' : A) * i0 := by linear_combination hm0
      rw [this]; exact Ideal.mul_mem_left _ _ i0.2
    have hmu : (m' : A) * u ∉ q := fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim m'.2 u.2
    refine ⟨algebraMap A B0 ((m' : A) * u), fun h => hmu ?_, ?_⟩
    · have h' : (m' : A) * u ∈ Q0.comap (algebraMap A B0) := h
      rwa [hQ0u] at h'
    · have hsu : IsUnit (algebraMap A B0 (sp : A)) := IsLocalization.map_units B0 sp
      have h1 : algebraMap A B0 ((m' : A) * u) * y * algebraMap A B0 (sp : A) ∈ Ideal.span (Set.range xS) := by
        rw [mul_assoc, hya, ← map_mul]
        have := Ideal.mem_map_of_mem (algebraMap A B0) hMulMemSpan
        rw [Ideal.map_span, ← Set.range_comp] at this
        exact this
      have h2 : algebraMap A B0 ((m' : A) * u) * y =
          algebraMap A B0 ((m' : A) * u) * y * algebraMap A B0 (sp : A) * ((hsu.unit⁻¹ : B0ˣ) : B0) := by
        rw [mul_assoc _ (algebraMap A B0 (sp : A)), IsUnit.mul_val_inv, mul_one]
      rw [h2]; exact Ideal.mul_mem_right _ _ h1
  obtain ⟨c, W, g, hg, hpb⟩ := exists_isPBasisOfRing_away_append p (hK2 p) (hN p) κ hκ xS α hα hreg Q0 hxQ hht hgen Rb X hXnzd
    (I := Ideal.span {algebraMap A B0 (monomial x α)}) (by rw [hxSm]) rfl eb0 (fun i => heb0 i)
  obtain ⟨a, ha, hE⟩ := exists_quotientEquiv_away h0 B0 (monomial x α) (monomial X α) eb0 g
  have haq : a ∉ q := fun h => hg (hQ0def ▸ ha q h)
  have hh0a : h0 * a ∉ q := fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hh0 haq
  refine ⟨h0 * a, hh0a, ?_⟩
  intro B _ _ _
  obtain ⟨E, hEp⟩ := hE B
  let Rb1 := Localization.Away g
  haveI : IsNoetherianRing Rb1 := IsLocalization.isNoetherianRing (Submonoid.powers g) Rb1 inferInstance
  haveI : IsNoetherianRing B := IsLocalization.isNoetherianRing (Submonoid.powers (h0 * a)) B inferInstance
  have hpowB : Submonoid.powers (h0 * a) ≤ nonZeroDivisors A :=
    powers_le_nonZeroDivisors_of_noZeroDivisors (fun h => hh0a (h ▸ q.zero_mem))
  haveI : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors B hpowB
  have hdisjB : Disjoint (Submonoid.powers (h0 * a) : Set A) q := by
    rw [Set.disjoint_left]; rintro _ ⟨k, rfl⟩ hk; exact hh0a (Ideal.IsPrime.mem_of_pow_mem ‹_› k hk)
  have hqB := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (h0 * a)) B q ‹_› hdisjB
  have hI1 : Ideal.span {algebraMap A B (monomial x α)} ≠ ⊤ := by
    intro htop
    apply hqB.ne_top
    rw [eq_top_iff, ← htop, Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ (monomial_mem x α hα q hxq)
  haveI : Nontrivial Rb1 := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    apply (Ideal.Quotient.zero_ne_one_iff.2 hI1)
    rw [← map_zero E, ← map_one E]; congr 1; exact Subsingleton.elim _ _
  haveI : CharP Rb1 p := charP_of_algebra p (R := κ)
  have hne : algebraMap A B (monomial x α) ≠ 0 := fun h => hxne ((IsLocalization.injective B hpowB) (by rw [h, map_zero]))
  choose wA hwA using fun j => Ideal.Quotient.mk_surjective (E (Ideal.Quotient.mk _ (algebraMap Rb Rb1 (W j))))
  let tA : Fin (r + c) → B := Fin.append (fun i => algebraMap A B (x i)) wA
  let α' : Fin (r + c) → ℕ := Fin.append α (fun _ => 0)
  let tb : Fin (r + c) → Rb1 := fun i => algebraMap Rb Rb1 (Fin.append X W i)
  have htA : monomial tA α' = algebraMap A B (monomial x α) := by
    rw [monomial_append_zero, map_monomial]
  have htb : monomial tb α' = algebraMap Rb Rb1 (monomial X α) := by
    have : tb = Fin.append (fun i => algebraMap Rb Rb1 (X i)) (fun j => algebraMap Rb Rb1 (W j)) := by
      funext i; refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp [tb]
    rw [this, monomial_append_zero, map_monomial]
  let ebF : Rb1 ⧸ Ideal.span {monomial tb α'} ≃+* B ⧸ Ideal.span {monomial tA α'} :=
    (Ideal.quotEquivOfEq (by rw [htb])).trans (E.trans (Ideal.quotEquivOfEq (by rw [htA])))
  have hpB : (p : B) = monomial tA α' * algebraMap A B g1 := by rw [htA, ← map_mul, ← hpg, map_natCast]
  refine ⟨r + c, α', tA, algebraMap A B g1, Rb1, inferInstance, inferInstance, inferInstance, tb, ebF, htA, hpB,
    ?_, hpb, ?_, ?_⟩
  · rw [htA]; intro y z hyz; exact mul_left_cancel₀ hne hyz
  · intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [ebF, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, tb, tA, Fin.append_left]
      rw [hEp (X i) (x i) (heb0 i), Ideal.quotEquivOfEq_mk]
    · simp only [ebF, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, tb, tA, Fin.append_right]
      rw [← hwA j, Ideal.quotEquivOfEq_mk]
  · intro Q _ hQ L _ _ _
    haveI hLloc : IsLocalRing L := IsLocalization.AtPrime.isLocalRing L Q
    have hfQ : algebraMap A B (monomial x α) ∈ Q := htA ▸ hQ
    have hIQ : Ideal.span {algebraMap A B (monomial x α)} ≤ Q := (Ideal.span_singleton_le_iff_mem _).2 hfQ
    haveI hQ' : (correspondingIdeal E.symm Q).IsPrime := isPrime_correspondingIdeal E.symm Q hIQ
    haveI : CharP (Localization.AtPrime (correspondingIdeal E.symm Q)) p := charP_of_algebra p (R := Rb1)
    haveI : CharP (ResidueField (Localization.AtPrime (correspondingIdeal E.symm Q))) p :=
      charP_of_algebra p (R := Localization.AtPrime (correspondingIdeal E.symm Q))
    obtain ⟨d, b', hb', hdim'⟩ := exists_isPBasis_residueField_ringKrullDim_add_eq p (hK2 p) (hReg p) κ hκ Rb1 tb hpb (correspondingIdeal E.symm Q)
    have hpQ : (p : B) ∈ Q := by rw [hpB]; exact Ideal.mul_mem_right _ _ hQ
    have hcharL : CharP (ResidueField L) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
      have h1 : algebraMap B L (p : B) ∈ maximalIdeal L := (IsLocalization.AtPrime.to_map_mem_maximal_iff L Q _).2 hpQ
      have h2 := (residue_eq_zero_iff _).2 h1
      rwa [map_natCast, map_natCast] at h2)
    let σ := residueFieldEquivOfQuotientEquiv E.symm Q hIQ L (Localization.AtPrime (correspondingIdeal E.symm Q))
    refine ⟨hLloc, hcharL, d, fun i => σ.symm (b' i), ?_, ?_⟩
    · rw [isPBasis_iff_isPBasisOfRing] at hb' ⊢
      exact isPBasisOfRing_of_ringEquiv (p := p) σ _ b' (fun i => by simp) hb'
    · have hf' : algebraMap Rb Rb1 (monomial X α) ∈ nonZeroDivisors Rb1 :=
        IsLocalization.map_nonZeroDivisors_le (Submonoid.powers g) Rb1 ⟨_, hXnzd, rfl⟩
      have hf : algebraMap A B (monomial x α) ∈ nonZeroDivisors B := mem_nonZeroDivisors_iff_ne_zero.2 hne
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q L, ← height_correspondingIdeal hf hf' E.symm Q hfQ,
        ← IsLocalization.AtPrime.ringKrullDim_eq_height (correspondingIdeal E.symm Q) (Localization.AtPrime (correspondingIdeal E.symm Q))]
      exact hdim'

end CompletedCoordinateChart
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

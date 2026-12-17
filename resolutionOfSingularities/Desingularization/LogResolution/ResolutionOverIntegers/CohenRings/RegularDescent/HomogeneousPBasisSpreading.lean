import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusClosureResidueImage
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.LogChartFromLocalTilt
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData
namespace HomogeneousPBasis

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.PBasisLocalization

def PBasisSpreadsHomogeneous : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] (C : Type u) [CommRing C] [Algebra κ C] [CharP C p]
    [IsNoetherianRing C], (frobenius C p).Finite → ∀ (j : ℕ) (ℬ : (Fin j → ℤ) → Submodule κ C) [GradedAlgebra ℬ]
    (P : Ideal C) [P.IsPrime] (D : ℕ) (t : Fin D → C) (w : Fin D → Fin j → ℤ), (∀ i, t i ∈ ℬ (w i)) →
    IsPBasisOfRing p (fun i => algebraMap C (Localization.AtPrime P) (t i)) →
    ∃ g : C, g ∉ P ∧ (∃ l, g ∈ ℬ l) ∧ IsPBasisOfRing p (fun i => algebraMap C (Localization.Away g) (t i))

theorem homogeneousLogChartExistsAtPrime_of_pBasisSpreads (hSp : PBasisSpreadsHomogeneous.{u}) {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] (hHomLocalTilt : HomogeneousLocalTiltExists Λ)
    (hK2 : ∀ (p : ℕ) [Fact p.Prime], PBasisOfRegularLocalRing.{u} p) (hReg : ∀ (p : ℕ) [Fact p.Prime], KunzRegularity.{u} p) :
    HomogeneousLogChartExistsAtPrime Λ := by
  intro p _ κ _ _ red e m s t φ hB A _ _ _ _ j 𝒜 _ q _ hqh R0 _ _ _ r x α g1 dx hxd hα hpg hsc hrsop hdimR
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
  obtain ⟨h0, dh0, hh0d, hh0, Rb, _, _, _, ℬ, _, X, eb0, hXr, hXd, heb0, hlift, hdeg⟩ :=
    hHomLocalTilt p κ red e m s t φ hB A j 𝒜 q hqh R0 r x α dx hxd hα hmΛ hrsop hdimR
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
  obtain ⟨hq', hnt, hXq, hregL, hdimL, hmaxL⟩ := isRegularLocalRing_localization_correspondingIdeal p κ hκ xS α hα hreg Q0 hxQ hht hgen Rb X hXnzd
    (I := Ideal.span {algebraMap A B0 (monomial x α)}) (by rw [hxSm]) rfl eb0 (fun i => heb0 i)
  set q' := correspondingIdeal eb0.symm Q0 with hq'def
  haveI := hq'
  haveI := hnt
  haveI : CharP Rb p := charP_of_algebra p (R := κ)
  have hFb : (frobenius Rb p).Finite :=
    LogRegularToricCharts.FlatRelativelyPerfectRecognition.frobenius_finite_of_finiteType (p := p) (algebraMap κ Rb) (RingHom.finiteType_algebraMap.2 inferInstance) hκ
  let L := Localization.AtPrime q'
  haveI : CharP L p := charP_of_algebra p (R := Rb)
  haveI : CharP (ResidueField L) p := charP_of_algebra p (R := L)
  have hfQ : algebraMap A B0 (monomial x α) ∈ Q0 := hxSm ▸ monomial_mem xS α hα Q0 hxQ
  have hIQ : Ideal.span {algebraMap A B0 (monomial x α)} ≤ Q0 := (Ideal.span_singleton_le_iff_mem _).2 hfQ
  have hmem' : ∀ y : Rb, y ∈ q' ↔ eb0 (Ideal.Quotient.mk _ y) ∈ Q0.map (Ideal.Quotient.mk _) := by
    intro y; rw [hq'def, mem_correspondingIdeal, RingEquiv.symm_symm]
  have hmemS : ∀ z : B0, Ideal.Quotient.mk (Ideal.span {algebraMap A B0 (monomial x α)}) z ∈
      Q0.map (Ideal.Quotient.mk _) ↔ z ∈ Q0 := fun z => Ideal.mem_quotient_iff_mem hIQ
  set H0 : Set Rb := {b | (∃ l, b ∈ ℬ l) ∧ ∃ (l' : Fin j → ℤ) (a : A), a ∈ 𝒜 l' ∧
    eb0 (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (algebraMap A B0 a)} with hH0def
  obtain ⟨bh, hbh, hbhe⟩ := hlift dh0 h0 hh0d
  have hbhH : bh ∈ H0 := ⟨⟨dh0, hbh⟩, dh0, h0, hh0d, hbhe⟩
  have hbhq : bh ∉ q' := by
    rw [hmem', hbhe, hmemS]
    intro hin
    exact hQ0.ne_top (Ideal.eq_top_of_isUnit_mem _ hin (IsLocalization.Away.algebraMap_isUnit h0))
  have hH : ∀ y : Rb, ∃ (u : Rb) (k : ℕ) (S : Finset (Fin j → ℤ)) (c : (Fin j → ℤ) → Rb), u ∈ H0 ∧ u ∉ q' ∧
      (∀ i ∈ S, c i ∈ H0) ∧ y * u ^ k - ∑ i ∈ S, c i ∈ q' := by
    intro y
    obtain ⟨b0, hb0⟩ := Ideal.Quotient.mk_surjective (eb0 (Ideal.Quotient.mk _ y))
    obtain ⟨k, a, hak⟩ := IsLocalization.Away.surj h0 b0
    choose cl hcl hcle using fun l => hlift l ((DirectSum.decompose 𝒜 a l : A)) (SetLike.coe_mem _)
    refine ⟨bh, k, DFinsupp.support (DirectSum.decompose 𝒜 a), cl, hbhH, hbhq,
      fun l _ => ⟨⟨l, hcl l⟩, l, _, SetLike.coe_mem _, hcle l⟩, ?_⟩
    have h0' : y * bh ^ k - ∑ i ∈ DFinsupp.support (DirectSum.decompose 𝒜 a), cl i ∈
        Ideal.span {monomial X α} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      apply eb0.injective
      rw [map_zero, map_sub, map_sub, map_mul, map_mul, map_pow, map_pow, map_sum, map_sum, hbhe, ← hb0]
      simp only [hcle]
      rw [← map_pow, ← map_pow, ← map_mul, map_pow, hak, ← map_sum, ← map_sum,
        DirectSum.sum_support_decompose 𝒜 a, sub_self]
    rw [hmem']
    rw [Ideal.Quotient.eq_zero_iff_mem.2 h0', map_zero]
    exact Ideal.zero_mem _
  obtain ⟨d, b, hb, hbH⟩ := exists_isPBasis_mem_of_closure_eq p (isFiniteOverPthPowers_residueField_of_frobenius_finite p hFb q' L) _
    (mem_closure_frobenius_range_union_residue_image p q' L (Fin j → ℤ) H0 hH)
  choose W hWH hWb using hbH
  choose lW hlW using fun i => (hWH i).1
  choose l'W aW haW haWe using fun i => (hWH i).2
  have hbR : RegularParametersPBasis.IsPBasisOverPthPowers p (fun i => residue L (algebraMap Rb L (W i))) := by
    have : (fun i => residue L (algebraMap Rb L (W i))) = b := funext hWb
    rw [this]
    exact isPBasisOverPthPowers_of_isPBasisOfRing (p := p) ((isPBasis_iff_isPBasisOfRing b).1 hb)
  have hdat : RegularParametersPBasis.RegularParametersAndResiduePBasis p κ L r d (fun i => algebraMap Rb L (X i)) (fun i => algebraMap Rb L (W i)) :=
    { ffin := hκ, eft := inferInstance, reg := hregL, dim := hdimL, rsop := hmaxL, pbasis := hbR }
  have h1 := hK2 p κ L r d _ _ hdat
  have h2 : IsPBasisOfRing p (fun i => algebraMap Rb L (Fin.append X W i)) := by
    have e : (fun i => algebraMap Rb L (Fin.append X W i)) =
        Fin.append (fun i => algebraMap Rb L (X i)) (fun i => algebraMap Rb L (W i)) := by
      funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
    rw [e]; exact h1
  have ht : ∀ i, Fin.append X W i ∈ ℬ (Fin.append dx lW i) := by
    intro i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]; exact hXd i
    · simp only [Fin.append_right]; exact hlW i
  obtain ⟨g, hgq, ⟨lg, hglg⟩, hpb⟩ := hSp p κ Rb hFb j ℬ q' (r + d) (Fin.append X W) (Fin.append dx lW) ht h2
  obtain ⟨k, a, ha𝒜, hak⟩ := hdeg lg g hglg
  obtain ⟨ha, hE⟩ := exists_quotient_ringEquiv_away_of_mul_pow_eq h0 B0 (monomial x α) (monomial X α) eb0 g k a hak
  have haq : a ∉ q := fun h => hgq (by rw [hq'def, hQ0def]; exact ha q h)
  have hh0a : h0 * a ∉ q := fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hh0 haq
  refine ⟨h0 * a, dh0 + (lg + k • dh0), SetLike.mul_mem_graded hh0d ha𝒜, hh0a, r + d, Fin.append α (fun _ => 0),
    Fin.append x aW, Fin.append dx l'W, ?_, monomial_append_zero x aW α, ?_⟩
  · intro i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]; exact hxd i
    · simp only [Fin.append_right]; exact haW i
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
  generalize hα' : (Fin.append α (fun _ => 0) : Fin (r + d) → ℕ) = α'
  obtain ⟨tb, htbdef⟩ : ∃ tb : Fin (r + d) → Rb1, tb = fun i => algebraMap Rb Rb1 (Fin.append X W i) := ⟨_, rfl⟩
  have hxm : monomial (Fin.append x aW) α' = monomial x α := by rw [← hα']; exact monomial_append_zero x aW α
  have htb : monomial tb α' = algebraMap Rb Rb1 (monomial X α) := by
    have : tb = Fin.append (fun i => algebraMap Rb Rb1 (X i)) (fun j => algebraMap Rb Rb1 (W j)) := by
      rw [htbdef]; funext i; refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp
    rw [this, ← hα', monomial_append_zero, map_monomial]
  have hpb' : IsPBasisOfRing p tb := by rw [htbdef]; exact hpb
  let ebF : Rb1 ⧸ Ideal.span {monomial tb α'} ≃+* B ⧸ Ideal.span {algebraMap A B (monomial (Fin.append x aW) α')} :=
    (Ideal.quotEquivOfEq (by rw [htb])).trans (E.trans (Ideal.quotEquivOfEq (by rw [hxm])))
  have hpB : (p : B) = algebraMap A B (monomial x α) * algebraMap A B g1 := by rw [← map_mul, ← hpg, map_natCast]
  refine ⟨Rb1, inferInstance, inferInstance, inferInstance, tb, ebF, ?_, hpb', ?_, ?_⟩
  · rw [hxm]; intro y z hyz; exact mul_left_cancel₀ hne hyz
  · intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [ebF, RingEquiv.trans_apply]
      rw [Ideal.quotEquivOfEq_mk, htbdef]
      simp only [Fin.append_left]
      rw [hEp (X i) (x i) (heb0 i), Ideal.quotEquivOfEq_mk]
    · simp only [ebF, RingEquiv.trans_apply]
      rw [Ideal.quotEquivOfEq_mk, htbdef]
      simp only [Fin.append_right]
      rw [hEp (W j) (aW j) (haWe j), Ideal.quotEquivOfEq_mk]
  · intro Q _ hQ L _ _ _
    haveI hLloc : IsLocalRing L := IsLocalization.AtPrime.isLocalRing L Q
    have hfQ : algebraMap A B (monomial x α) ∈ Q := by rw [← hxm]; exact hQ
    have hIQ : Ideal.span {algebraMap A B (monomial x α)} ≤ Q := (Ideal.span_singleton_le_iff_mem _).2 hfQ
    haveI hQ' : (correspondingIdeal E.symm Q).IsPrime := isPrime_correspondingIdeal E.symm Q hIQ
    haveI : CharP (Localization.AtPrime (correspondingIdeal E.symm Q)) p := charP_of_algebra p (R := Rb1)
    haveI : CharP (ResidueField (Localization.AtPrime (correspondingIdeal E.symm Q))) p :=
      charP_of_algebra p (R := Localization.AtPrime (correspondingIdeal E.symm Q))
    obtain ⟨d, b', hb', hdim'⟩ := exists_isPBasis_residueField_ringKrullDim_add_eq p (hK2 p) (hReg p) κ hκ Rb1 tb hpb' (correspondingIdeal E.symm Q)
    have hpQ : (p : B) ∈ Q := by rw [hpB]; exact Ideal.mul_mem_right _ _ hfQ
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

end HomogeneousPBasis
end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

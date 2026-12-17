import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.HomogeneousLogChartOfLocalTilt
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData
namespace HomogeneousOrbitCharts

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.PBasisLocalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HomogeneousChartData.HomogeneousPBasis

section
variable {S T : Type*} [CommRing S] [CommRing T] {I : Ideal S} {J : Ideal T}

theorem residueFieldEquivOfQuotientEquiv_residue (e : S ⧸ I ≃+* T ⧸ J) (P : Ideal S) [P.IsPrime] (hIP : I ≤ P)
    (L : Type*) [CommRing L] [Algebra S L] [IsLocalization.AtPrime L P] [IsLocalRing L]
    (L' : Type*) [CommRing L'] [Algebra T L'] [(correspondingIdeal e P).IsPrime] [IsLocalization.AtPrime L' (correspondingIdeal e P)]
    [IsLocalRing L'] (s : S) (t : T) (hst : e (Ideal.Quotient.mk I s) = Ideal.Quotient.mk J t) :
    residueFieldEquivOfQuotientEquiv e P hIP L L' (residue L (algebraMap S L s)) = residue L' (algebraMap T L' t) := by
  have hP1 := isPrime_map_quotient_mk hIP
  have hJP : J ≤ correspondingIdeal e P := le_correspondingIdeal e P
  have hP2 := isPrime_map_quotient_mk hJP
  haveI := isLocalization_atPrime_quotient hIP L
  haveI := isLocalization_atPrime_quotient hJP L'
  haveI : IsLocalRing (L ⧸ I.map (algebraMap S L)) :=
    IsLocalization.AtPrime.isLocalRing _ (P.map (Ideal.Quotient.mk I))
  haveI : IsLocalRing (L' ⧸ J.map (algebraMap T L')) :=
    IsLocalization.AtPrime.isLocalRing _ ((correspondingIdeal e P).map (Ideal.Quotient.mk J))
  haveI : IsLocalHom (Ideal.Quotient.mk (I.map (algebraMap S L))) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  haveI : IsLocalHom (Ideal.Quotient.mk (J.map (algebraMap T L'))) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  unfold residueFieldEquivOfQuotientEquiv
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply, RingEquiv.symm_apply_eq]
  show ResidueField.map _ (ResidueField.map _ (residue L (algebraMap S L s))) =
    ResidueField.map _ (residue L' (algebraMap T L' t))
  rw [ResidueField.map_residue, ResidueField.map_residue, ResidueField.map_residue]
  congr 1
  rw [← Ideal.Quotient.algebraMap_quotient_map_quotient, ← Ideal.Quotient.algebraMap_quotient_map_quotient,
    ← hst]
  exact IsLocalization.ringEquivOfRingEquiv_eq _ _
end

def HomogeneousLogChartWithResidueCoords (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) (e m : ℕ) (s : Fin e → Λ)
    (t : Fin m → Λ) (φ : Λ →+* Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (A : Type u) [CommRing A] [IsDomain A] [Algebra Λ A] [Algebra.FiniteType Λ A] (j : ℕ)
    (𝒜 : (Fin j → ℤ) → Submodule Λ A) [GradedAlgebra 𝒜] (q : Ideal A) [q.IsPrime], q.IsHomogeneous 𝒜 →
  ∀ (R0 : Type u) [CommRing R0] [Algebra A R0] [IsLocalization.AtPrime R0 q]
    (r : ℕ) (x : Fin r → A) (α : Fin r → ℕ) (g1 : A) (dx : Fin r → Fin j → ℤ),
    (∀ i, x i ∈ 𝒜 (dx i)) → (∃ i, α i ≠ 0) → (p : A) = monomial x α * g1 →
    (∀ i, algebraMap A R0 (algebraMap Λ A (t i)) ∈ Ideal.span {algebraMap A R0 (monomial x α)}) →
    (Ideal.span (Set.range fun i => algebraMap A R0 (x i)) : Set R0) = nonunits R0 →
    ringKrullDim R0 = r →
    ∀ (d : ℕ) (c : Fin d → A) (lc : Fin d → Fin j → ℤ), (∀ i, c i ∈ 𝒜 (lc i)) →
    (∀ (L : Type u) [CommRing L] [Algebra A L] [IsLocalization.AtPrime L q] [IsLocalRing L]
      [CharP (ResidueField L) p], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasis p (fun i => residue L (algebraMap A L (c i)))) →
    ∃ (h : A) (dh : Fin j → ℤ), h ∈ 𝒜 dh ∧ h ∉ q ∧
      ∀ (B : Type u) [CommRing B] [Algebra A B] [IsLocalization.Away h B],
      ∃ (Rb : Type u) (_ : CommRing Rb) (_ : CharP Rb p) (_ : IsNoetherianRing Rb) (tb : Fin (r + d) → Rb)
        (eb : Rb ⧸ Ideal.span {monomial tb (Fin.append α (fun _ => 0))} ≃+*
          B ⧸ Ideal.span {algebraMap A B (monomial (Fin.append x c) (Fin.append α (fun _ => 0)))}),
        IsSMulRegular B (algebraMap A B (monomial (Fin.append x c) (Fin.append α (fun _ => 0)))) ∧
        IsPBasisOfRing p tb ∧
        ∀ i, eb (Ideal.Quotient.mk _ (tb i)) = Ideal.Quotient.mk _ (algebraMap A B (Fin.append x c i))

theorem homogeneousLogChartWithResidueCoords_of_pBasisSpreads (hSp : PBasisSpreadsHomogeneous.{u}) {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] (hHomogeneousLocalTilt : HomogeneousLocalTiltExists Λ)
    (hK2 : ∀ (p : ℕ) [Fact p.Prime], PBasisOfRegularLocalRing.{u} p) (hReg : ∀ (p : ℕ) [Fact p.Prime], KunzRegularity.{u} p) :
    HomogeneousLogChartWithResidueCoords Λ := by
  intro p _ κ _ _ red e m s t φ hB A _ _ _ _ j 𝒜 _ q _ hqh R0 _ _ _ r x α g1 dx hxd hα hpg hsc hrsop hdimR d c lc hc hcb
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
    hHomogeneousLocalTilt p κ red e m s t φ hB A j 𝒜 q hqh R0 r x α dx hxd hα hmΛ hrsop hdimR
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
  choose W hWl hWe using fun i => hlift (lc i) (c i) (hc i)
  let L0 := Localization.AtPrime Q0
  haveI : IsLocalization.AtPrime L0 q := by
    have h := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (Submonoid.powers h0) (S := B0)
      L0 Q0
    have h' : IsLocalization (Ideal.comap (algebraMap A B0) Q0).primeCompl L0 := h
    have e : (Ideal.comap (algebraMap A B0) Q0).primeCompl = q.primeCompl :=
      Submonoid.ext fun z => by rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hQ0u]
    rw [e] at h'
    exact h'
  have hpQ0 : (p : B0) ∈ Q0 := by
    rw [show (p : B0) = algebraMap A B0 (p : A) from (map_natCast _ _).symm, hpg, map_mul]
    exact Ideal.mul_mem_right _ _ hfQ
  haveI : CharP (ResidueField L0) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    have h1 : algebraMap B0 L0 (p : B0) ∈ maximalIdeal L0 :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff L0 Q0 _).2 hpQ0
    have h2 := (residue_eq_zero_iff _).2 h1
    rwa [map_natCast, map_natCast] at h2)
  have hcp := hcb L0
  let σ := residueFieldEquivOfQuotientEquiv eb0.symm Q0 hIQ L0 L
  have hσ : ∀ i, σ (residue L0 (algebraMap A L0 (c i))) = residue L (algebraMap Rb L (W i)) := fun i => by
    rw [IsScalarTower.algebraMap_apply A B0 L0]
    exact residueFieldEquivOfQuotientEquiv_residue eb0.symm Q0 hIQ L0 L (algebraMap A B0 (c i)) (W i)
      (by rw [← hWe i, RingEquiv.symm_apply_apply])
  have hbR : RegularParametersPBasis.IsPBasisOverPthPowers p (fun i => residue L (algebraMap Rb L (W i))) := by
    have h1 : IsPBasisOfRing p (fun i => residue L0 (algebraMap A L0 (c i))) := (isPBasis_iff_isPBasisOfRing _).1 hcp
    have h2 : IsPBasisOfRing p (fun i => residue L (algebraMap Rb L (W i))) :=
      isPBasisOfRing_of_ringEquiv σ.symm _ _ (fun i => by rw [← hσ i, RingEquiv.symm_apply_apply]) h1
    exact isPBasisOverPthPowers_of_isPBasisOfRing (p := p) h2
  have hdat : RegularParametersPBasis.RegularParametersAndResiduePBasis p κ L r d (fun i => algebraMap Rb L (X i)) (fun i => algebraMap Rb L (W i)) :=
    { ffin := hκ, eft := inferInstance, reg := hregL, dim := hdimL, rsop := hmaxL, pbasis := hbR }
  have h1 := hK2 p κ L r d _ _ hdat
  have h2 : IsPBasisOfRing p (fun i => algebraMap Rb L (Fin.append X W i)) := by
    have e : (fun i => algebraMap Rb L (Fin.append X W i)) =
        Fin.append (fun i => algebraMap Rb L (X i)) (fun i => algebraMap Rb L (W i)) := by
      funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
    rw [e]; exact h1
  have ht : ∀ i, Fin.append X W i ∈ ℬ (Fin.append dx lc i) := by
    intro i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]; exact hXd i
    · simp only [Fin.append_right]; exact hWl i
  obtain ⟨g, hgq, ⟨lg, hglg⟩, hpb⟩ := hSp p κ Rb hFb j ℬ q' (r + d) (Fin.append X W) (Fin.append dx lc) ht h2
  obtain ⟨k, a, ha𝒜, hak⟩ := hdeg lg g hglg
  obtain ⟨ha, hE⟩ := exists_quotient_ringEquiv_away_of_mul_pow_eq h0 B0 (monomial x α) (monomial X α) eb0 g k a hak
  have haq : a ∉ q := fun h => hgq (by rw [hq'def, hQ0def]; exact ha q h)
  have hh0a : h0 * a ∉ q := fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hh0 haq
  refine ⟨h0 * a, dh0 + (lg + k • dh0), SetLike.mul_mem_graded hh0d ha𝒜, hh0a, ?_⟩
  intro B _ _ _
  obtain ⟨E, hEp⟩ := hE B
  let Rb1 := Localization.Away g
  haveI : IsNoetherianRing Rb1 := IsLocalization.isNoetherianRing (Submonoid.powers g) Rb1 inferInstance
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
  set α' : Fin (r + d) → ℕ := Fin.append α (fun _ => 0) with hα'
  obtain ⟨tb, htbdef⟩ : ∃ tb : Fin (r + d) → Rb1, tb = fun i => algebraMap Rb Rb1 (Fin.append X W i) := ⟨_, rfl⟩
  have hxm : monomial (Fin.append x c) α' = monomial x α := by rw [hα']; exact monomial_append_zero x c α
  have htb : monomial tb α' = algebraMap Rb Rb1 (monomial X α) := by
    have : tb = Fin.append (fun i => algebraMap Rb Rb1 (X i)) (fun j => algebraMap Rb Rb1 (W j)) := by
      rw [htbdef]; funext i; refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp
    rw [this, hα', monomial_append_zero, map_monomial]
  have hpb' : IsPBasisOfRing p tb := by rw [htbdef]; exact hpb
  let ebF : Rb1 ⧸ Ideal.span {monomial tb α'} ≃+* B ⧸ Ideal.span {algebraMap A B (monomial (Fin.append x c) α')} :=
    (Ideal.quotEquivOfEq (by rw [htb])).trans (E.trans (Ideal.quotEquivOfEq (by rw [hxm])))
  refine ⟨Rb1, inferInstance, inferInstance, inferInstance, tb, ebF, ?_, hpb', ?_⟩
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
      rw [hEp (W j) (c j) (hWe j), Ideal.quotEquivOfEq_mk]

theorem homogeneousLogChartWithResidueCoords_of_localTilt {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] (hHomogeneousLocalTilt : HomogeneousLocalTiltExists Λ)
    (hK2 : ∀ (p : ℕ) [Fact p.Prime], PBasisOfRegularLocalRing.{u} p) (hReg : ∀ (p : ℕ) [Fact p.Prime], KunzRegularity.{u} p) :
    HomogeneousLogChartWithResidueCoords Λ :=
  homogeneousLogChartWithResidueCoords_of_pBasisSpreads pBasisSpreadsHomogeneous hHomogeneousLocalTilt hK2 hReg

end HomogeneousOrbitCharts
end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

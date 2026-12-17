import Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup.IntegralRelations
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup

open nonZeroDivisors IsLocalRing

theorem isIntegral_of_algebraMap_comp {K B C : Type*} [CommRing K] [CommRing B] [CommRing C] [Algebra B K] [Algebra C K]
    (φ : B →+* C) (h : (algebraMap C K).comp φ = algebraMap B K) {z : K} (hz : IsIntegral B z) :
    IsIntegral C z := by
  obtain ⟨p, hp, hpz⟩ := hz
  refine ⟨p.map φ, hp.map φ, ?_⟩
  rw [Polynomial.eval₂_map, h]
  exact hpz

variable {A : Type u} [CommRing A] [IsDomain A]

theorem isRegularLocalRing_of_integral_sandwich (R' R₂ N' : Subalgebra A (FractionRing A)) (Q : Ideal N') [Q.IsPrime] (t : A)
    (u v : FractionRing A) (hu : u ∈ N') (huQ : (⟨u, hu⟩ : N') ∉ Q) (huv : u * v = 1)
    (h1 : ∀ r ∈ R', ∃ n ∈ N', ∃ k : ℕ, r * u ^ k = n)
    (h2 : R₂ ≤ Algebra.adjoin A (insert u {z | IsIntegral R' z}))
    (hv : IsIntegral R' v) (h3 : ∀ n ∈ N', IsIntegral R₂ n)
    (hreg : ∀ (𝔭 : Ideal R') [𝔭.IsPrime], algebraMap A R' t ∈ 𝔭 → IsRegularLocalRing (Localization.AtPrime 𝔭))
    (ht : algebraMap A N' t ∈ Q) : IsRegularLocalRing (Localization.AtPrime Q) := by
  classical
  have hNfr : IsFractionRing N' (FractionRing A) :=
    isFractionRing_subalgebra N' (fun a => N'.algebraMap_mem a)
  have hRfr : IsFractionRing R' (FractionRing A) :=
    isFractionRing_subalgebra R' (fun a => R'.algebraMap_mem a)
  
  let T : Subalgebra N' (FractionRing A) :=
    Localization.subalgebra.ofField (FractionRing A) Q.primeCompl (Ideal.primeCompl_le_nonZeroDivisors Q)
  have hTloc : IsLocalization Q.primeCompl T := Localization.subalgebra.isLocalization_ofField _ _ _
  have : IsLocalization.AtPrime T Q := hTloc
  have : IsLocalRing T := IsLocalization.AtPrime.isLocalRing T Q
  have hcoeT : ∀ s : N', ((algebraMap N' T s : T) : FractionRing A) = s := fun _ => rfl
  have hNT : ∀ n ∈ N', n ∈ T := fun n hn => T.algebraMap_mem (⟨n, hn⟩ : N')
  have hTinv : ∀ s : N', s ∉ Q → ((s : FractionRing A))⁻¹ ∈ T := by
    intro s hs
    obtain ⟨w, hw⟩ := (IsLocalization.map_units T (⟨s, hs⟩ : Q.primeCompl)).exists_right_inv
    have hsw : (s : FractionRing A) * (w : FractionRing A) = 1 := by
      have := congrArg (fun z : T => (z : FractionRing A)) hw
      simpa [hcoeT] using this
    rw [← eq_inv_of_mul_eq_one_right hsw]
    exact w.2
  have hTrep : ∀ z : T, ∃ n s : N', s ∉ Q ∧ (z : FractionRing A) * s = n := by
    intro z
    obtain ⟨⟨n, s⟩, hz⟩ := IsLocalization.surj Q.primeCompl z
    refine ⟨n, s, s.2, ?_⟩
    have := congrArg (fun z : T => (z : FractionRing A)) hz
    simpa [hcoeT] using this
  have hu0 : (u : FractionRing A) ≠ 0 := left_ne_zero_of_mul_eq_one huv
  have hRT : ∀ r ∈ R', r ∈ T := by
    intro r hr
    obtain ⟨n, hn, k, hk⟩ := h1 r hr
    have huk : ((⟨u, hu⟩ : N') ^ k) ∉ Q := fun hq => huQ (Ideal.IsPrime.mem_of_pow_mem ‹_› k hq)
    have hinv := hTinv _ huk
    have hr' : r = n * (((⟨u, hu⟩ : N') ^ k : N') : FractionRing A)⁻¹ := by
      rw [← hk]
      push_cast
      field_simp
    rw [hr']
    exact T.mul_mem (hNT n hn) hinv
  
  let ι : R' →+* T :=
    { toFun := fun r => ⟨r, hRT r r.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  have hcoeι : ∀ r : R', ((ι r : T) : FractionRing A) = r := fun _ => rfl
  let 𝔭 : Ideal R' := Ideal.comap ι (IsLocalRing.maximalIdeal T)
  have h𝔭 : 𝔭.IsPrime := Ideal.comap_isPrime ι _
  have hι_unit : ∀ r : R', r ∉ 𝔭 → IsUnit (ι r) := by
    intro r hr
    by_contra hn
    exact hr ((IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 hn))
  have ht𝔭 : algebraMap A R' t ∈ 𝔭 := by
    show ι (algebraMap A R' t) ∈ IsLocalRing.maximalIdeal T
    have he : ι (algebraMap A R' t) = algebraMap N' T (algebraMap A N' t) := Subtype.ext rfl
    rw [he, IsLocalization.AtPrime.to_map_mem_maximal_iff T Q]
    exact ht
  have : IsRegularLocalRing (Localization.AtPrime 𝔭) := hreg 𝔭 ht𝔭
  
  let U : Subalgebra R' (FractionRing A) :=
    Localization.subalgebra.ofField (FractionRing A) 𝔭.primeCompl (Ideal.primeCompl_le_nonZeroDivisors 𝔭)
  have hUloc : IsLocalization 𝔭.primeCompl U := Localization.subalgebra.isLocalization_ofField _ _ _
  have : IsLocalization.AtPrime U 𝔭 := hUloc
  have : IsLocalRing U := IsLocalization.AtPrime.isLocalRing U 𝔭
  have hUreg : IsRegularLocalRing U :=
    IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime 𝔭) (IsLocalization.algEquiv 𝔭.primeCompl (Localization.AtPrime 𝔭) U).toRingEquiv
  have : IsIntegrallyClosed U :=
    Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing U
  have hRU : ∀ r ∈ R', r ∈ U := fun r hr => U.algebraMap_mem (⟨r, hr⟩ : R')
  have hUfr : IsFractionRing U (FractionRing A) :=
    isFractionRing_subalgebra U (fun a => hRU _ (R'.algebraMap_mem a))
  have hcoeU : ∀ r : R', ((algebraMap R' U r : U) : FractionRing A) = r := fun _ => rfl
  have hUint : ∀ z : FractionRing A, IsIntegral U z → z ∈ U := by
    intro z hz
    obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := U) (K := FractionRing A)).1 hz
    exact y.2
  have hR'U : ∀ z : FractionRing A, IsIntegral R' z → z ∈ U := fun z hz =>
    hUint z (isIntegral_of_algebraMap_comp (algebraMap R' U) (RingHom.ext fun _ => rfl) hz)
  have hUrep : ∀ y : U, ∃ r s : R', s ∉ 𝔭 ∧ (y : FractionRing A) * s = r := by
    intro y
    obtain ⟨⟨r, s⟩, hz⟩ := IsLocalization.surj 𝔭.primeCompl y
    refine ⟨r, s, s.2, ?_⟩
    have := congrArg (fun z : U => (z : FractionRing A)) hz
    simpa [hcoeU] using this
  have hUT : ∀ x ∈ U, x ∈ T := by
    intro x hx
    obtain ⟨r, s, hs, hxs⟩ := hUrep ⟨x, hx⟩
    obtain ⟨hs0, hsinv⟩ := (isUnit_subalgebra_iff T (ι s)).1 (hι_unit s hs)
    rw [hcoeι] at hs0 hsinv
    have hx' : x = r * ((s : R') : FractionRing A)⁻¹ := (eq_mul_inv_iff_mul_eq₀ hs0).2 hxs
    rw [hx']
    exact T.mul_mem (hRT r r.2) hsinv
  have hinvU : ∀ y ∈ U, y ≠ 0 → y⁻¹ ∈ T → y⁻¹ ∈ U := by
    intro y hy hy0 hyT
    obtain ⟨r, s, hs, hys⟩ := hUrep ⟨y, hy⟩
    obtain ⟨hs0, hsinv⟩ := (isUnit_subalgebra_iff T (ι s)).1 (hι_unit s hs)
    rw [hcoeι] at hs0 hsinv
    have hys' : y * (s : FractionRing A) = r := hys
    have hr0 : ((r : R') : FractionRing A) ≠ 0 := by
      rw [← hys']; exact mul_ne_zero hy0 hs0
    have hrinv : ((r : R') : FractionRing A)⁻¹ ∈ T := by
      rw [← hys', mul_inv]
      exact T.mul_mem hyT hsinv
    have hrunit : IsUnit (ι r) := (isUnit_subalgebra_iff T (ι r)).2 ⟨by rw [hcoeι]; exact hr0, by rw [hcoeι]; exact hrinv⟩
    have hr𝔭 : r ∉ 𝔭 := fun hr => (IsLocalRing.mem_maximalIdeal _).1 hr hrunit
    have hrU := (isUnit_subalgebra_iff U (algebraMap R' U r)).1 (IsLocalization.map_units U (⟨r, hr𝔭⟩ : 𝔭.primeCompl))
    rw [hcoeU] at hrU
    have hy' : y⁻¹ = (s : FractionRing A) * ((r : R') : FractionRing A)⁻¹ := by
      rw [← hys', mul_inv, mul_comm y⁻¹, ← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
    rw [hy']
    exact U.mul_mem (hRU s s.2) hrU.2
  
  have hvU : v ∈ U := hR'U v hv
  have hv0 : v ≠ 0 := right_ne_zero_of_mul_eq_one huv
  have huU : u ∈ U := by
    have hvu : v⁻¹ = u := (eq_inv_of_mul_eq_one_left huv).symm
    have := hinvU v hvU hv0 (by rw [hvu]; exact hNT u hu)
    rwa [hvu] at this
  
  have hR2U : ∀ z ∈ R₂, z ∈ U := by
    intro z hz
    refine Algebra.adjoin_induction (p := fun z _ => z ∈ U) ?_ ?_ ?_ ?_ (h2 hz)
    · intro x hx
      rcases Set.mem_insert_iff.1 hx with rfl | hx
      · exact huU
      · exact hR'U x hx
    · intro a
      exact hRU _ (R'.algebraMap_mem a)
    · intro x y _ _ hx hy
      exact U.add_mem hx hy
    · intro x y _ _ hx hy
      exact U.mul_mem hx hy
  
  let φ : R₂ →+* U :=
    { toFun := fun r => ⟨r, hR2U r r.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  have hNU : ∀ n ∈ N', n ∈ U := fun n hn =>
    hUint n (isIntegral_of_algebraMap_comp φ (RingHom.ext fun _ => rfl) (h3 n hn))
  have hTU : ∀ x ∈ T, x ∈ U := by
    intro x hx
    obtain ⟨n, s, hs, hxs⟩ := hTrep ⟨x, hx⟩
    have hs0 : (s : FractionRing A) ≠ 0 := by
      intro h0
      apply hs
      have : s = 0 := Subtype.ext h0
      rw [this]
      exact Q.zero_mem
    have hsinvT := hTinv s hs
    have hsinvU := hinvU s (hNU s s.2) hs0 hsinvT
    have hx' : x = n * (s : FractionRing A)⁻¹ := (eq_mul_inv_iff_mul_eq₀ hs0).2 hxs
    rw [hx']
    exact U.mul_mem (hNU n n.2) hsinvU
  let e1 : Localization.AtPrime Q ≃+* T :=
    (IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q) T).toRingEquiv
  let e2 : T ≃+* U := subalgebraEquivOfMem T U (fun z => ⟨hTU z, hUT z⟩)
  have : IsRegularLocalRing T := IsRegularLocalRing.of_ringEquiv (R := U) e2.symm
  exact IsRegularLocalRing.of_ringEquiv (R := T) e1.symm

end Desingularization.FunctorialResolution.AdicRegularityDescent.NormalizedBlowup

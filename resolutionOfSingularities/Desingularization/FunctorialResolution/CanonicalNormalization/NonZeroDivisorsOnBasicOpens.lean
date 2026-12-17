import Desingularization.FunctorialResolution.IntegralClosurePowers.NormalSchemesAndIntegralEquations
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace Desingularization.FunctorialResolution.CanonicalNormalization

def basicOpenLeIdeal {S : Scheme.{u}} (U : S.Opens) (S' : S.Opens) : Ideal Γ(S, U) where
  carrier := {f | S.basicOpen f ≤ S'}
  add_mem' {f g} hf hg := fun x hx =>
    (S.basicOpen_add_le f g hx).elim (fun h => hf h) (fun h => hg h)
  zero_mem' := by
    show S.basicOpen (0 : Γ(S, U)) ≤ S'
    rw [Scheme.basicOpen_zero]; exact bot_le
  smul_mem' c f hf := by
    show S.basicOpen (c * f) ≤ S'
    rw [Scheme.basicOpen_mul]; exact inf_le_right.trans hf

theorem mem_basicOpenLeIdeal {S : Scheme.{u}} {U S' : S.Opens} (f : Γ(S, U)) :
    f ∈ basicOpenLeIdeal U S' ↔ S.basicOpen f ≤ S' := by
  exact Iff.rfl

private theorem mem_nonZeroDivisors_of_forall_not_mem_minimalPrimes {R : Type*} [CommRing R]
    [_root_.IsReduced R] (a : R) (ha : ∀ q ∈ minimalPrimes R, a ∉ q) :
    a ∈ nonZeroDivisors R := by
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  have hx' : x ∈ (⊥ : Ideal R).radical := by
    rw [← Ideal.sInf_minimalPrimes]
    refine Submodule.mem_sInf.mpr fun q hq => ?_
    have hqp : Ideal.IsPrime q := hq.1.1
    have hxa : x * a ∈ q := by rw [hx]; exact q.zero_mem
    exact (hqp.mem_or_mem hxa).resolve_right (ha q hq)
  obtain ⟨n, hn⟩ := hx'
  exact IsReduced.eq_zero x ⟨n, by simpa using hn⟩

private theorem mem_of_dense_of_mem_minimalPrimes {R : Type*} [CommRing R] [IsNoetherianRing R]
    {T : Set (PrimeSpectrum R)} (hTo : IsOpen T) (hTd : Dense T) (P : PrimeSpectrum R)
    (hP : P.asIdeal ∈ minimalPrimes R) : P ∈ T := by
  classical
  have hP' : Minimal (fun q : Ideal R => q.IsPrime ∧ ⊥ ≤ q) P.asIdeal := hP
  have hfin := minimalPrimes.finite_of_isNoetherianRing R
  let s := hfin.toFinset.erase P.asIdeal
  have hinf : ¬ s.inf id ≤ P.asIdeal := by
    rw [Ideal.IsPrime.inf_le' P.isPrime]
    rintro ⟨q, hq, hqP⟩
    rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hq
    exact hq.1 (hP'.eq_of_le hq.2.1 hqP)
  obtain ⟨h, hhs, hhP⟩ := SetLike.not_le_iff_exists.mp hinf
  obtain ⟨Q, hQh, hQT⟩ := hTd.inter_open_nonempty _ (PrimeSpectrum.basicOpen h).isOpen
    ⟨P, (PrimeSpectrum.mem_basicOpen _ _).mpr hhP⟩
  obtain ⟨q, hq, hqQ⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := Q.asIdeal) bot_le
  have hqP : q = P.asIdeal := by
    by_contra hne
    have hsq : s.inf id ≤ q :=
      Finset.inf_le (f := id) (by rw [Finset.mem_erase, Set.Finite.mem_toFinset]; exact ⟨hne, hq⟩)
    exact (PrimeSpectrum.mem_basicOpen _ _).mp hQh (hqQ (hsq hhs))
  have hle : P ≤ Q := by rw [← PrimeSpectrum.asIdeal_le_asIdeal, ← hqP]; exact hqQ
  exact ((PrimeSpectrum.le_iff_specializes P Q).mp hle).mem_open hTo hQT

theorem exists_nonZeroDivisor_basicOpen_le {S : Scheme.{u}} [IsNoetherian S] [IsReduced S] (U : S.affineOpens) (S' : S.Opens)
    (hS' : Dense (S' : Set S)) :
    ∃ a ∈ nonZeroDivisors Γ(S, U.1), S.basicOpen a ≤ S' := by
  classical
  have hU : IsAffineOpen U.1 := U.2
  haveI := IsLocallyNoetherian.component_noetherian U
  let T : Set (PrimeSpectrum Γ(S, U.1)) := hU.fromSpec ⁻¹' (S' : Set S)
  have hTo : IsOpen T := S'.isOpen.preimage hU.fromSpec.continuous
  have hTd : Dense T := hS'.preimage hU.fromSpec.isOpenEmbedding.isOpenMap
  let I := PrimeSpectrum.vanishingIdeal Tᶜ
  have hfin := minimalPrimes.finite_of_isNoetherianRing Γ(S, U.1)
  have hnot : ¬ ((I : Set Γ(S, U.1)) ⊆ ⋃ q ∈ (hfin.toFinset : Set (Ideal Γ(S, U.1))), ((id q : Ideal Γ(S, U.1)) : Set Γ(S, U.1))) := by
    rw [Ideal.subset_union_prime (f := id) ⊥ ⊥
      (fun q hq _ _ => ((Set.Finite.mem_toFinset hfin).mp hq).1.1)]
    rintro ⟨q, hq, hIq⟩
    rw [Set.Finite.mem_toFinset] at hq
    have hmem := mem_of_dense_of_mem_minimalPrimes hTo hTd ⟨q, hq.1.1⟩ hq
    have hc : (⟨q, hq.1.1⟩ : PrimeSpectrum Γ(S, U.1)) ∈ Tᶜ := by
      rw [← hTo.isClosed_compl.closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
      exact (PrimeSpectrum.mem_zeroLocus _ _).mpr hIq
    exact hc hmem
  obtain ⟨a, haI, haq⟩ := Set.not_subset.mp hnot
  simp only [Set.mem_iUnion, not_exists] at haq
  refine ⟨a, mem_nonZeroDivisors_of_forall_not_mem_minimalPrimes a fun q hq h => haq q ?_ h, ?_⟩
  · simpa using hq
  · intro y hy
    have hyU : y ∈ U.1 := S.basicOpen_le a hy
    have hyr : y ∈ Set.range hU.fromSpec := by rw [hU.range_fromSpec]; exact hyU
    obtain ⟨Q, rfl⟩ := hyr
    have hQ : Q ∈ hU.fromSpec ⁻¹ᵁ S.basicOpen a := hy
    rw [hU.fromSpec_preimage_basicOpen] at hQ
    by_contra hQT
    exact (PrimeSpectrum.mem_basicOpen _ _).mp hQ
      ((PrimeSpectrum.mem_vanishingIdeal _ _).mp haI Q hQT)

theorem appLE_mem_nonZeroDivisors {S X : Scheme.{u}} [IsReduced X] (π : X ⟶ S) (S' : S.Opens)
    (hXd : Dense ((π ⁻¹ᵁ S' : X.Opens) : Set X)) (hst : ∀ x : X, π x ∈ S' → IsIso (π.stalkMap x))
    (U : S.affineOpens) (V : X.Opens) (hV : V ≤ π ⁻¹ᵁ U.1) (a : Γ(S, U.1))
    (ha : a ∈ nonZeroDivisors Γ(S, U.1)) :
    π.appLE U.1 V hV a ∈ nonZeroDivisors Γ(X, V) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro b hb
  rw [← basicOpen_eq_bot_iff]
  by_contra hne
  have hne' : (X.basicOpen b : Set X).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    exact hne (TopologicalSpace.Opens.ext h)
  obtain ⟨x, hxb, hxS⟩ := hXd.inter_open_nonempty _ (X.basicOpen b).isOpen hne'
  have hxV : x ∈ V := X.basicOpen_le b hxb
  have hxU : π x ∈ U.1 := hV hxV
  haveI := hst x hxS
  have hga : X.presheaf.germ V x hxV (π.appLE U.1 V hV a) =
      π.stalkMap x (S.presheaf.germ U.1 (π x) hxU a) := by
    rw [Scheme.Hom.germ_stalkMap_apply, ← X.presheaf.germ_res_apply (homOfLE hV) x hxV]
    rfl
  have hnzd : S.presheaf.germ U.1 (π x) hxU a ∈ nonZeroDivisors (S.presheaf.stalk (π x)) := by
    letI := TopCat.Presheaf.algebra_section_stalk S.presheaf (⟨π x, hxU⟩ : U.1)
    haveI := U.2.isLocalization_stalk ⟨π x, hxU⟩
    exact IsLocalization.map_nonZeroDivisors_le
      (U.2.primeIdealOf ⟨π x, hxU⟩).asIdeal.primeCompl _ ⟨a, ha, rfl⟩
  have hunit := (X.mem_basicOpen b x hxV).mp hxb
  have h0 : X.presheaf.germ V x hxV (π.appLE U.1 V hV a) = 0 := by
    have hb' := congrArg (fun t => X.presheaf.germ V x hxV t) hb
    simp only [map_mul, map_zero] at hb'
    exact hunit.mul_right_eq_zero.mp hb'
  rw [hga] at h0
  have hinj := (ConcreteCategory.bijective_of_isIso (π.stalkMap x)).1
  have hz : S.presheaf.germ U.1 (π x) hxU a = 0 := hinj (by rw [h0, map_zero])
  exact nonZeroDivisors.ne_zero hnzd hz

end Desingularization.FunctorialResolution.CanonicalNormalization

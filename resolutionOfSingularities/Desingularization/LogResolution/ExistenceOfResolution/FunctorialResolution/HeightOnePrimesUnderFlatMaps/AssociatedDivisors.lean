import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.DivisibilityInImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.FlatRelations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.KrullAndNormalityConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.MinimalPrimesOfHeightOne
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.Uniformizers
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.AssociatedDivisors
universe u

section

open IsLocalRing

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.dvdIdealAtPrime {A : Type u} [CommRing A] (p : Ideal A) (hp : p.IsPrime) (r : A) : Ideal A where
  carrier := {a | ∃ s ∉ p, r ∣ s * a}
  add_mem' := by
    rintro a a' ⟨s, hs, d, hd⟩ ⟨s', hs', d', hd'⟩
    refine ⟨s * s', fun h => (hp.mem_or_mem h).elim hs hs', s' * d + s * d', ?_⟩
    linear_combination s' * hd + s * hd'
  zero_mem' := ⟨1, fun h => hp.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one), by simp⟩
  smul_mem' := by
    rintro x a ⟨s, hs, d, hd⟩
    refine ⟨s, hs, x * d, ?_⟩
    simp only [smul_eq_mul]
    linear_combination x * hd

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.mem_map_biInf_of_flat [Module.Flat A B] {ι : Type*} (I : ι → Ideal A) (y : B) :
    ∀ T : Finset ι, (∀ i ∈ T, y ∈ (I i).map (algebraMap A B)) → y ∈ (⨅ i ∈ T, I i).map (algebraMap A B) := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty => intro _; simp only [Finset.notMem_empty, iInf_false, iInf_top, Ideal.map_top]; exact Submodule.mem_top
  | insert a T haT ih =>
    intro h
    rw [Finset.iInf_insert]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.map_inf_le_map_inf_of_flat _ _ ⟨h a (Finset.mem_insert_self a T),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.exists_isUnit_of_sum_eq_one [IsLocalRing B] {n : ℕ} (x : Fin n → B) (h : ∑ k, x k = 1) :
    ∃ k, IsUnit (x k) := by
  by_contra! hall
  have : ∑ k, x k ∈ maximalIdeal B := Ideal.sum_mem _ fun k _ => (mem_maximalIdeal _).mpr (hall k)
  rw [h] at this
  exact (maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).mpr this)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.exists_associated_divisor_of_dvd_pow (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.DvdOfDvdAtHeightOnePrimes.{u}) [IsDomain A] [IsDomain B] [IsNoetherianRing A] [IsNoetherianRing B]
    [IsIntegrallyClosed A] [IsIntegrallyClosed B] [IsLocalRing B] [Module.FaithfullyFlat A B]
    {f : A} (hf : f ≠ 0) (hmap : ∀ p ∈ (Ideal.span {f}).minimalPrimes, (p.map (algebraMap A B)).IsPrime)
    {b : B} {N : ℕ} (hbN : b ∣ algebraMap A B f ^ N) :
    ∃ m : A, m ∣ f ^ N ∧ Associated b (algebraMap A B m) := by
  classical
  set S := (Ideal.span {f}).minimalPrimes with hSdef
  have hfin : S.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing A _
  have hφf : algebraMap A B f ≠ 0 := fun h => hf (FaithfulSMul.algebraMap_injective A B (by rw [h, map_zero]))
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact pow_ne_zero N hφf (zero_dvd_iff.mp hbN)
  have hunif : ∀ p ∈ S, ∃ π ∈ p, π ≠ 0 ∧ ∀ x ∈ p, ∃ s ∉ p, π ∣ s * x := by
    intro p hp
    have := hp.isPrime
    obtain ⟨h0, h1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.ne_bot_and_height_le_one_of_mem_minimalPrimes hf hp
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.exists_uniformizer_of_height_le_one p h0 h1
  choose! π hπp hπ0 hπ using hunif
  have hord : ∀ p ∈ S, ∃ (c : ℕ) (s0 : A) (w : B), s0 ∉ p ∧ w ∉ p.map (algebraMap A B) ∧
      algebraMap A B s0 * b = algebraMap A B (π p) ^ c * w := by
    intro p hp
    have := hp.isPrime
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.exists_eq_uniformizer_pow_mul (hmap p hp) (hπp p hp) (hπ p hp) hb0
  choose! c s0 w hs0 hw hcw using hord
  let I : Ideal A → Ideal A := fun p => if hp : p ∈ S then _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.dvdIdealAtPrime p hp.isPrime (π p ^ c p) else ⊤
  let J : Ideal A := ⨅ p ∈ hfin.toFinset, I p
  have hbJ : b ∈ J.map (algebraMap A B) := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.mem_map_biInf_of_flat I b _ fun p hpT => ?_
    have hp : p ∈ S := hfin.mem_toFinset.mp hpT
    have hIp : I p = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.dvdIdealAtPrime p hp.isPrime (π p ^ c p) := dif_pos hp
    rw [hIp]
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.mem_map_of_flat_of_relation _ (s0 p) (π p ^ c p) (fun a z h => show ∃ s ∉ p, π p ^ c p ∣ s * a from ⟨s0 p, hs0 p hp, z, h⟩) b (w p) ?_
    rw [map_pow]; exact hcw p hp
  have hJb : ∀ a ∈ J, b ∣ algebraMap A B a := by
    intro a ha
    refine hK B b (algebraMap A B a) hb0 fun Q hQp hQ1 => ?_
    by_cases hfQ : algebraMap A B f ∈ Q
    · obtain ⟨p, hp, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.exists_minimalPrime_map_eq_of_height_one hf hmap Q hQ1 hfQ
      have hpT : p ∈ hfin.toFinset := hfin.mem_toFinset.mpr hp
      have haI : a ∈ I p := Ideal.mem_iInf.mp (Ideal.mem_iInf.mp ha p) hpT
      have hIp : I p = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.dvdIdealAtPrime p hp.isPrime (π p ^ c p) := dif_pos hp
      rw [hIp] at haI
      obtain ⟨s, hs, z, hz⟩ := haI
      have e1 : algebraMap A B s * algebraMap A B a = algebraMap A B (π p) ^ c p * algebraMap A B z := by
        rw [← map_mul, hz, map_mul, map_pow]
      refine ⟨w p * algebraMap A B s, fun h => ?_, algebraMap A B (s0 p) * algebraMap A B z, ?_⟩
      · rcases hQp.mem_or_mem h with h' | h'
        · exact hw p hp h'
        · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.algebraMap_notMem_map_of_notMem hs h'
      · linear_combination w p * e1 - algebraMap A B z * hcw p hp
    · refine ⟨b, fun hbQ => hfQ ?_, algebraMap A B a, by ring⟩
      exact hQp.mem_of_pow_mem N (Ideal.mem_of_dvd _ hbN hbQ)
  obtain ⟨n, cc, a, ha, hsum⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.mem_map_algebraMap_iff_sum J b).mp hbJ
  choose z hz using fun k => hJb (a k) (ha k)
  have h1 : ∑ k, cc k * z k = 1 := by
    apply mul_left_cancel₀ hb0
    rw [mul_one, Finset.mul_sum]
    conv_rhs => rw [← hsum]
    exact Finset.sum_congr rfl fun k _ => by rw [hz k]; ring
  obtain ⟨k, hk⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.exists_isUnit_of_sum_eq_one _ h1
  have hzu : IsUnit (z k) := isUnit_of_mul_isUnit_right hk
  have hass : Associated b (algebraMap A B (a k)) := ⟨hzu.unit, by rw [hz k, IsUnit.unit_spec]⟩
  refine ⟨a k, ?_, hass⟩
  have hd : algebraMap A B (a k) ∣ algebraMap A B (f ^ N) := by
    rw [map_pow]; exact hass.symm.dvd.trans hbN
  have hmem : f ^ N ∈ ((Ideal.span {a k}).map (algebraMap A B)).comap (algebraMap A B) := by
    rw [Ideal.mem_comap, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]; exact hd
  rw [Ideal.comap_map_eq_self_of_faithfullyFlat, Ideal.mem_span_singleton] at hmem
  exact hmem

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.AssociatedDivisors

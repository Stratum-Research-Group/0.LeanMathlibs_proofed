import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.DimensionFormulaOverDVR

namespace Desingularization.SemistableReduction.LevelIdeals.DimensionOverDVR

theorem add_one_le_of_forall_natCast_le {a b : ℕ∞} (h : ∀ k : ℕ, (k : ℕ∞) ≤ a → (k : ℕ∞) + 1 ≤ b) :
    a + 1 ≤ b := by
  induction a using ENat.recTopCoe with
  | top =>
    have : b = ⊤ := by
      rw [ENat.eq_top_iff_forall_ge]
      intro k
      exact le_trans le_self_add (h k le_top)
    simp [this]
  | coe n => exact h n le_rfl

theorem height_add_one_le_height_comap {R S : Type*} [CommRing R] [CommRing S] [IsDomain R] (g : R →+* S)
    (hg : RingHom.ker g ≠ ⊥) (P : Ideal S) [P.IsPrime]
    (hmono : ∀ P1 P2 : Ideal S, P1.IsPrime → P2.IsPrime → P1 < P2 → P2 ≤ P → P1.comap g < P2.comap g) :
    P.height + 1 ≤ (P.comap g).height := by
  have key : ∀ k : ℕ, ∀ P' : Ideal S, P'.IsPrime → P' ≤ P → (k : ℕ∞) ≤ P'.height →
      (k : ℕ∞) + 1 ≤ (P'.comap g).height := by
    intro k
    induction k with
    | zero =>
      intro P' hP' _ _
      have hlt : (⊥ : Ideal R) < P'.comap g := by
        refine lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hg) ?_
        exact Ideal.comap_mono bot_le
      have := Ideal.height_add_one_le_of_lt_of_isPrime hlt
      simpa using le_trans (by simp) this
    | succ k ih =>
      intro P' hP' hle hk
      have hnot : ¬ P'.height ≤ (k : ℕ) := by
        intro hc
        have := le_trans hk hc
        norm_cast at this
        omega
      rw [Ideal.height_le_iff] at hnot
      push Not at hnot
      obtain ⟨q, hq, hqP, hkq⟩ := hnot
      have h1 := ih q hq (hqP.le.trans hle) hkq
      have h2 := hmono q P' hq hP' hqP hle
      have h3 := Ideal.height_add_one_le_of_lt_of_isPrime h2
      push_cast
      exact le_trans (by gcongr) h3
  exact add_one_le_of_forall_natCast_le fun k hk => key k P inferInstance le_rfl hk

theorem comap_lt_comap_of_isIntegral_pow_mul {B A : Type*} [CommRing B] [CommRing A] [Algebra B A] {r : A}
    (hr : ∀ x, ∃ m, IsIntegral B (r ^ m * x)) {P : Ideal A} (hrP : r ∉ P)
    (P1 P2 : Ideal A) (hP1 : P1.IsPrime) (h12 : P1 < P2) (h2 : P2 ≤ P) :
    P1.comap (algebraMap B A) < P2.comap (algebraMap B A) := by
  obtain ⟨a, ha2, ha1⟩ := SetLike.exists_of_lt h12
  obtain ⟨m, hm⟩ := hr a
  refine Ideal.comap_lt_comap_of_integral_mem_sdiff h12.le ⟨P2.mul_mem_left _ ha2, ?_⟩ hm
  intro hmem
  rcases hP1.mem_or_mem hmem with h | h
  · exact hrP (h2 (h12.le (hP1.mem_of_pow_mem _ h)))
  · exact ha1 h

theorem mem_minimalPrimes_of_le_of_le {A : Type*} [CommRing A] {J1 J2 P : Ideal A} (h : P ∈ J1.minimalPrimes)
    (h12 : J1 ≤ J2) (h2 : J2 ≤ P) : P ∈ J2.minimalPrimes :=
  ⟨⟨h.1.1, h2⟩, fun _ hq hle => h.2 ⟨hq.1, h12.trans hq.2⟩ hle⟩

theorem quasiFiniteAt_of_mem_minimalPrimes_map_comap {B A : Type*} [CommRing B] [CommRing A] [Algebra B A]
    [Algebra.FiniteType B A] [IsNoetherianRing A] (P : Ideal A) [hP : P.IsPrime]
    (h1 : P ∈ ((P.comap (algebraMap B A)).map (algebraMap B A)).minimalPrimes)
    (h2 : ∀ P' : Ideal A, P'.IsPrime → P ≤ P' → P'.comap (algebraMap B A) = P.comap (algebraMap B A) → P' ≤ P) :
    Algebra.QuasiFiniteAt B P := by
  classical
  set J := (P.comap (algebraMap B A)).map (algebraMap B A) with hJ
  have hfin : J.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing A J
  obtain ⟨f, hf, hfP⟩ : ∃ f : A, (∀ Q ∈ J.minimalPrimes, Q ≠ P → f ∈ Q) ∧ f ∉ P := by
    by_contra hcon
    push Not at hcon
    have hle : (hfin.toFinset.erase P).inf id ≤ P := by
      intro f hf
      refine hcon f fun Q hQ hQP => ?_
      have : (hfin.toFinset.erase P).inf id ≤ id Q := Finset.inf_le (by simp [hQ, hQP])
      exact this hf
    obtain ⟨Q, hQ, hQP⟩ := (Ideal.IsPrime.inf_le' hP).mp hle
    simp only [Finset.mem_erase, Set.Finite.mem_toFinset] at hQ
    exact hQ.1 (le_antisymm hQP (h1.2 hQ.2.1 hQP))
  refine Algebra.QuasiFiniteAt.of_isOpen_singleton_fiber (R := B) (⟨P, hP⟩ : PrimeSpectrum A) ?_
  rw [isOpen_induced_iff]
  refine ⟨PrimeSpectrum.basicOpen f, (PrimeSpectrum.basicOpen f).isOpen, ?_⟩
  ext ⟨x, hx⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · intro hfx
    have hx' : x.asIdeal.comap (algebraMap B A) = P.comap (algebraMap B A) := by
      have := congrArg PrimeSpectrum.asIdeal hx
      simpa using this
    have hJx : J ≤ x.asIdeal := by
      rw [hJ, Ideal.map_le_iff_le_comap, hx']
    obtain ⟨Q, hQ, hQx⟩ := Ideal.exists_minimalPrimes_le hJx
    have hQP : Q = P := by
      by_contra hne
      exact hfx (hQx (hf Q hQ hne))
    subst hQP
    exact Subtype.ext (PrimeSpectrum.ext (le_antisymm (h2 _ x.isPrime hQx hx') hQx))
  · intro hxe
    have hxe' : x = ⟨P, hP⟩ := congrArg Subtype.val hxe
    subst hxe'
    exact hfP

end Desingularization.SemistableReduction.LevelIdeals.DimensionOverDVR

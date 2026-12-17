import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.HeightUnderIntegralExtension

namespace Desingularization.SemistableReduction.LevelIdeals.DimensionOverDVR

theorem withBot_eq_natCast_of_add_one_eq {X : WithBot ℕ∞} {h : ℕ} (H : X + 1 = (((h : ℕ∞) + 1 : ℕ∞) : WithBot ℕ∞)) :
    X = (h : ℕ) := by
  induction X using WithBot.recBotCoe with
  | bot =>
    rw [WithBot.bot_add] at H
    exact absurd H WithBot.bot_ne_coe
  | coe e =>
    have h1 : e + 1 = (h : ℕ∞) + 1 := by exact_mod_cast H
    have h2 : e = (h : ℕ∞) := (ENat.add_left_injective_of_ne_top ENat.one_ne_top) h1
    rw [h2]
    rfl

theorem exists_mem_minimalPrimes_span_insert_height_eq {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] (a : A) (ha : a ≠ 0)
    (𝔭 : Ideal A) [h𝔭 : 𝔭.IsPrime] (hmem : a ∈ 𝔭) :
    ∃ (h : ℕ) (s : Fin h → A), (∀ i, s i ∈ 𝔭) ∧
      𝔭 ∈ (Ideal.span (insert a (Set.range s))).minimalPrimes ∧ 𝔭.height = (h : ℕ∞) + 1 ∧
      ringKrullDim (Localization.AtPrime 𝔭 ⧸
        Ideal.span {algebraMap A (Localization.AtPrime 𝔭) a}) = (h : ℕ) := by
  classical
  set I : Ideal A := Ideal.span {a} with hI
  have hIp : I ≤ 𝔭 := by rw [hI, Ideal.span_le, Set.singleton_subset_iff]; exact hmem
  have hsurj : Function.Surjective (Ideal.Quotient.mk I) := Ideal.Quotient.mk_surjective
  have hPb : (𝔭.map (Ideal.Quotient.mk I)).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hIp
  have hcm : (𝔭.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = 𝔭 := by
    rw [Ideal.comap_map_of_surjective _ hsurj, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      sup_eq_left.mpr hIp]
  obtain ⟨S, hS, hcard⟩ :=
    Ideal.exists_finset_card_eq_height_of_isNoetherianRing (𝔭.map (Ideal.Quotient.mk I))
  choose s hs using fun i : Fin S.card => hsurj ((S.equivFin.symm i : S) : A ⧸ I)
  have himg : (Ideal.Quotient.mk I) '' (Set.range s) = (S : Set (A ⧸ I)) := by
    ext y
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [hs]
      exact (S.equivFin.symm i).2
    · intro hy
      refine ⟨s (S.equivFin ⟨y, hy⟩), ⟨_, rfl⟩, ?_⟩
      rw [hs]
      simp
  have hspan : (Ideal.span (S : Set (A ⧸ I))).comap (Ideal.Quotient.mk I) =
      Ideal.span (insert a (Set.range s)) := by
    rw [← himg, ← Ideal.map_span, Ideal.comap_map_of_surjective _ hsurj,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, Ideal.span_insert, sup_comm]
  have hmin : 𝔭 ∈ (Ideal.span (insert a (Set.range s))).minimalPrimes := by
    rw [← hspan, Ideal.comap_minimalPrimes_eq_of_surjective hsurj]
    exact ⟨_, hS, hcm⟩
  have hht1 : 𝔭.height ≤ (𝔭.map (Ideal.Quotient.mk I)).height + 1 :=
    Ideal.height_le_height_add_one_of_mem hmem
  have hht2 : (𝔭.map (Ideal.Quotient.mk I)).height + 1 ≤ 𝔭.height := by
    have := height_add_one_le_height_comap (Ideal.Quotient.mk I)
      (by rw [Ideal.mk_ker, hI]; simpa using ha) (𝔭.map (Ideal.Quotient.mk I))
      (fun P1 P2 _ _ h12 _ => lt_of_le_of_ne (Ideal.comap_mono h12.le)
        (fun h => h12.ne (Ideal.comap_injective_of_surjective _ hsurj h)))
    rwa [hcm] at this
  have hht : 𝔭.height = (S.card : ℕ∞) + 1 := by rw [hcard]; exact le_antisymm hht1 hht2
  refine ⟨S.card, s, ?_, hmin, hht, ?_⟩
  · intro i
    exact hmin.1.2 (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  · apply withBot_eq_natCast_of_add_one_eq
    have hinj : Function.Injective (algebraMap A (Localization.AtPrime 𝔭)) :=
      IsLocalization.injective _ 𝔭.primeCompl_le_nonZeroDivisors
    have hx0 : algebraMap A (Localization.AtPrime 𝔭) a ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ hinj]; exact ha
    rw [ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hx0)
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ 𝔭 a).mpr hmem),
      IsLocalization.AtPrime.ringKrullDim_eq_height 𝔭, hht]

end Desingularization.SemistableReduction.LevelIdeals.DimensionOverDVR

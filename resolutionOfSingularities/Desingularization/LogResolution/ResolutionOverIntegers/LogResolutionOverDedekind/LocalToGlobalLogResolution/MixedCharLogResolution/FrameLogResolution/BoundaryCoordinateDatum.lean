import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.MonomialCoordinateDatum
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.UnitMulMonomialOfVanishingLocus
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.StrictNormalCrossingsStalk
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.RegularParameterSystems
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UnitMultipleCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.OpenSncLocus Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RegularParameterSystemExtension

section
variable {T : Type u} [CommRing T] [IsLocalRing T]

theorem not_dvd_of_isPartOfRegularSystemOfParameters [IsRegularLocalRing T] {n : ℕ} (w : Fin n → T) (hw : IsPartOfRegularSystemOfParameters T w) {a b : Fin n}
    (hab : a ≠ b) : ¬ w a ∣ w b := by
  rintro ⟨d, hd⟩
  obtain ⟨k, t, ht⟩ := hw
  have hI := independentInCotangent_of_isRegularParameterSystem _ ht
  have hne : Fin.castAdd k b ≠ Fin.castAdd k a := fun h => hab (Fin.castAdd_injective _ _ h).symm
  have hsum : ∑ i, (Pi.single (Fin.castAdd k a) d - Pi.single (Fin.castAdd k b) 1 : Fin (n + k) → T) i *
      Fin.append w t i = 0 := by
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul, one_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Fin.append_left]
    rw [hd]; ring
  have h1 := hI.2 _ (by rw [hsum]; exact Submodule.zero_mem _) (Fin.castAdd k b)
  have h2 : (-1 : T) ∈ maximalIdeal T := by
    simp [hne] at h1
  exact (maximalIdeal.isMaximal T).ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using neg_mem h2))

theorem one_le_exponent_of_prime_dvd_unit_mul_prod {n : ℕ} (x : Fin n → T) (hpr : ∀ l, Prime (x l)) (hnd : ∀ a b, a ≠ b → ¬ x a ∣ x b)
    (e : Fin n → ℕ) (c : Tˣ) {a : Fin n} (hdvd : x a ∣ (c : T) * ∏ k, x k ^ e k) : 1 ≤ e a := by
  by_contra h0
  have he : e a = 0 := by omega
  have hp := hpr a
  rcases hp.dvd_or_dvd hdvd with hc | hprod
  · exact hp.not_isUnit (isUnit_of_dvd_unit hc c.isUnit)
  · obtain ⟨k, -, hk⟩ := (hp.dvd_finsetProd_iff _).1 hprod
    by_cases hka : k = a
    · subst hka
      rw [he, pow_zero] at hk
      exact hp.not_isUnit (isUnit_of_dvd_one hk)
    · exact hnd a k (Ne.symm hka) (hp.dvd_of_dvd_pow hk)

theorem isPartOfRegularSystemOfParameters_of_append_left {r s : ℕ} (x : Fin r → T) (z : Fin s → T) (h : IsPartOfRegularSystemOfParameters T (Fin.append x z)) :
    IsPartOfRegularSystemOfParameters T x := by
  obtain ⟨n, t, ht⟩ := h
  exact ⟨s + n, Fin.append z t, isRegularParameterSystem_of_range_eq ht
    (by simp only [range_append, Set.union_assoc]) (by omega)⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UnitMultipleCoordinates

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

def IsBoundaryCoordinateDatum {k KH : Type u} [CommRing k] [Field KH] [Algebra k KH] (T : Subalgebra k KH) [IsLocalRing T]
    {m : ℕ} (πT : T) (fT : Fin m → T) {r s : ℕ} (x : Fin r → T) (y : Fin m → T) (σ : Fin s ↪ Fin m) : Prop :=
  (∀ i, i ∉ Set.range σ → y i = 1) ∧ IsRegularLocalRing T ∧ IsPartOfRegularSystemOfParameters T (Fin.append x (fun j => y (σ j))) ∧
    πT ≠ 0 ∧ (∀ l, x l ∣ πT) ∧ (∏ l, x l) ∈ (Ideal.span {πT}).radical ∧
    ∀ i, fT i ≠ 0 ∧ (∏ l, x l) * y i ∈ (Ideal.span {fT i}).radical ∧ y i ∣ fT i ∧
      (i ∈ Set.range σ → ¬ y i ^ 2 ∣ fT i)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UnitMultipleCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

set_option maxHeartbeats 1000000 in
theorem exists_isMonomialCoordinateDatum_of_isBoundaryCoordinateDatum {k KH : Type u} [CommRing k] [Field KH] [Algebra k KH] (T : Subalgebra k KH)
    [IsLocalRing T] {m : ℕ} (gT πT : T) (fT : Fin m → T) {r s : ℕ} (x : Fin r → T) (y : Fin m → T)
    (σ : Fin s ↪ Fin m) (hG : IsBoundaryCoordinateDatum T πT fT x y σ) (hg0 : gT ≠ 0)
    (hgπ : gT ∈ (Ideal.span {πT}).radical) (hπg : πT ∈ (Ideal.span {gT}).radical) :
    ∃ (γ α : Fin r → ℕ) (b : Fin m → Fin r → ℕ), IsMonomialCoordinateDatum T gT πT fT x y σ γ α b := by
  obtain ⟨hy1, hreg, hw, hπ0, hxπ, hxrad, hf⟩ := hG
  have := hreg
  set w : Fin (r + s) → T := Fin.append x (fun j => y (σ j)) with hwdef
  have hx : IsPartOfRegularSystemOfParameters T x := isPartOfRegularSystemOfParameters_of_append_left x _ hw
  have hpw : ∀ k, Prime (w k) := PrimeRegularParameters.prime_of_isPartOfRegularSystemOfParameters w hw
  have hndw : ∀ a b, a ≠ b → ¬ w a ∣ w b := fun a b hab => not_dvd_of_isPartOfRegularSystemOfParameters w hw hab
  have hpx : ∀ l, Prime (x l) := fun l => by simpa [w, Fin.append_left] using hpw (Fin.castAdd s l)
  have hndx : ∀ a b, a ≠ b → ¬ x a ∣ x b := fun a b hab => by
    simpa [w, Fin.append_left] using hndw (Fin.castAdd s a) (Fin.castAdd s b)
      (fun h => hab (Fin.castAdd_injective _ _ h))
  obtain ⟨α, cα, hαeq⟩ := NormalizedBlowupProperties.unitMulMonomialOfVanishingLocusInParameters T hreg x hx πT hπ0 hxrad
  have hxg : (∏ l, x l) ∈ (Ideal.span {gT}).radical := by
    have h1 : Ideal.span {πT} ≤ (Ideal.span {gT}).radical := (Ideal.span_singleton_le_iff_mem _).2 hπg
    have := Ideal.radical_mono h1 hxrad
    rwa [Ideal.radical_idem] at this
  obtain ⟨γ, cγ, hγeq⟩ := NormalizedBlowupProperties.unitMulMonomialOfVanishingLocusInParameters T hreg x hx gT hg0 hxg
  have hα1 : ∀ l, 1 ≤ α l := fun l => one_le_exponent_of_prime_dvd_unit_mul_prod x hpx hndx α cα (hαeq ▸ hxπ l)
  have hγ1 : ∀ l, 1 ≤ γ l := fun l => by
    obtain ⟨n, hn⟩ := hgπ
    have h1 : x l ∣ gT ^ n := (hxπ l).trans (Ideal.mem_span_singleton.1 hn)
    exact one_le_exponent_of_prime_dvd_unit_mul_prod x hpx hndx γ cγ (hγeq ▸ (hpx l).dvd_of_dvd_pow h1)
  have hfi : ∀ i, ∃ bi : Fin r → ℕ, Ideal.span {fT i} = Ideal.span {(∏ l, x l ^ bi l) * y i} := by
    intro i
    obtain ⟨hf0, hfrad, hyd, hy2⟩ := hf i
    have hwrad : (∏ k, w k) ∈ (Ideal.span {fT i}).radical := by
      have hdv : (∏ l, x l) * y i ∣ ∏ k, w k := by
        rw [Fin.prod_univ_add]
        simp only [w, Fin.append_left, Fin.append_right]
        refine mul_dvd_mul_left _ ?_
        by_cases hi : i ∈ Set.range σ
        · obtain ⟨j0, rfl⟩ := hi
          exact Finset.dvd_prod_of_mem (fun j => y (σ j)) (Finset.mem_univ j0)
        · rw [hy1 i hi]; exact one_dvd _
      obtain ⟨q, hq⟩ := hdv
      rw [hq]
      exact Ideal.mul_mem_right _ _ hfrad
    obtain ⟨β, cβ, hβ⟩ := NormalizedBlowupProperties.unitMulMonomialOfVanishingLocusInParameters T hreg w hw (fT i) hf0 hwrad
    have hexp : ∀ j, β (Fin.natAdd r j) = if σ j = i then 1 else 0 := by
      intro j
      have hdvj : 1 ≤ β (Fin.natAdd r j) → y (σ j) ∣ fT i := fun h1 => by
        rw [hβ]
        refine Dvd.dvd.mul_left ?_ _
        have : w (Fin.natAdd r j) ∣ w (Fin.natAdd r j) ^ β (Fin.natAdd r j) := dvd_pow_self _ (by omega)
        simpa [w, Fin.append_right] using
          this.trans (Finset.dvd_prod_of_mem (fun k => w k ^ β k) (Finset.mem_univ (Fin.natAdd r j)))
      split_ifs with hji
      · subst hji
        have h1 : 1 ≤ β (Fin.natAdd r j) :=
          one_le_exponent_of_prime_dvd_unit_mul_prod w hpw hndw β cβ (by rw [← hβ]; simpa [w, Fin.append_right] using hyd)
        by_contra hne
        apply hy2 ⟨j, rfl⟩
        rw [hβ]
        refine Dvd.dvd.mul_left ?_ _
        have h2 : w (Fin.natAdd r j) ^ 2 ∣ w (Fin.natAdd r j) ^ β (Fin.natAdd r j) := pow_dvd_pow _ (by omega)
        simpa [w, Fin.append_right] using
          h2.trans (Finset.dvd_prod_of_mem (fun k => w k ^ β k) (Finset.mem_univ (Fin.natAdd r j)))
      · by_contra hne
        have hd := hdvj (by omega)
        have hp : Prime (y (σ j)) := by simpa [w, Fin.append_right] using hpw (Fin.natAdd r j)
        obtain ⟨n, hn⟩ := hfrad
        have h3 : y (σ j) ∣ ((∏ l, x l) * y i) := hp.dvd_of_dvd_pow (hd.trans (Ideal.mem_span_singleton.1 hn))
        rcases hp.dvd_or_dvd h3 with hx' | hy'
        · obtain ⟨l, -, hl⟩ := (hp.dvd_finsetProd_iff _).1 hx'
          exact hndw (Fin.natAdd r j) (Fin.castAdd s l) (Fin.ne_of_lt (by simp [Fin.lt_def]; omega)).symm
            (by simpa [w, Fin.append_left, Fin.append_right] using hl)
        · by_cases hi : i ∈ Set.range σ
          · obtain ⟨j1, rfl⟩ := hi
            have hj : j ≠ j1 := fun h => hji (h ▸ rfl)
            exact hndw (Fin.natAdd r j) (Fin.natAdd r j1) (fun h => hj (Fin.natAdd_injective _ _ h))
              (by simpa [w, Fin.append_right] using hy')
          · rw [hy1 i hi] at hy'
            exact hp.not_isUnit (isUnit_of_dvd_one hy')
    have hprod : ∏ j, y (σ j) ^ β (Fin.natAdd r j) = y i := by
      simp_rw [hexp, pow_ite, pow_one, pow_zero]
      by_cases hi : i ∈ Set.range σ
      · obtain ⟨j0, rfl⟩ := hi
        rw [Finset.prod_eq_single j0]
        · simp
        · intro j _ hj; rw [if_neg (fun h => hj (σ.injective h))]
        · simp
      · rw [Finset.prod_eq_one (fun j _ => if_neg (fun h => hi ⟨j, h⟩)), hy1 i hi]
    refine ⟨fun l => β (Fin.castAdd s l), ?_⟩
    rw [hβ, Fin.prod_univ_add]
    simp only [w, Fin.append_left, Fin.append_right]
    rw [hprod, Ideal.span_singleton_mul_left_unit cβ.isUnit]
  choose b hb using hfi
  refine ⟨γ, α, b, hy1, hα1, hγ1, hreg, hw, ?_, ?_, hb⟩
  · rw [hγeq, Ideal.span_singleton_mul_left_unit cγ.isUnit]
  · rw [hαeq, Ideal.span_singleton_mul_left_unit cα.isUnit]

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UnitMultipleCoordinates

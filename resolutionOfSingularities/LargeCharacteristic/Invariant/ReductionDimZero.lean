import LargeCharacteristic.Invariant.ReductionConst
import LargeCharacteristic.Invariant.ReductionStepsDefs
import LargeCharacteristic.Invariant.TranslationAdmissible

noncomputable section

namespace LargeCharacteristic

open Polynomial LimitLemma

theorem reductionDimZero_eq_C {R : Type*} [CommRing R] (g : MvPowerSeries (Fin 0) R) :
    g = MvPowerSeries.C (MvPowerSeries.constantCoeff g) := by
  ext b
  rw [Subsingleton.elim b 0, MvPowerSeries.coeff_C, if_pos rfl,
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply]

variable {p : ℕ} {ι : Type*}

theorem reductionDimZero_exists_const [Fact p.Prime] (S : Setting p 0) (F : MonicSystem S.Lam ι)
    (hW : (F.map S.red).IsWeierstrass) (c : ι → S.BB)
    (hadm : (F.map S.io).Admissible c S.centre) (i : ι) :
    ∃ w : PowerSeries S.k, PowerSeries.constantCoeff w = 0 ∧
      algebraMap (PowerSeries S.k) S.K' w = MvPowerSeries.constantCoeff (c i) := by
  classical
  set c₀ := MvPowerSeries.constantCoeff (c i)
  have hQ := reductionConst_map_eq_pow S.centre ((F.map S.io).monic i)
    ((F.map S.io).natDegree_eq i) (c i) (fun l h1 h2 => hadm.2 i l h1 h2)
  set g₀ : (PowerSeries S.k)[X] := (F.f i).map MvPowerSeries.constantCoeff
  have hg₀ : g₀.Monic := (F.monic i).map _
  have hev : ∀ g : S.Lam, MvPowerSeries.constantCoeff (S.io g) =
      algebraMap (PowerSeries S.k) S.K' (MvPowerSeries.constantCoeff g) := by
    intro g
    conv_lhs => rw [reductionDimZero_eq_C g, S.io_isExpansion.apply_C]
    simp
  have hQ' : g₀.map (algebraMap (PowerSeries S.k) S.K') = (X - C c₀) ^ F.deg := by
    have h := hQ
    simp only [MonicSystem.map_f, MonicSystem.map_deg, Polynomial.map_map] at h
    rw [← h]
    simp only [g₀, Polynomial.map_map]
    congr 1
    ext g
    exact (hev g).symm

  set K := LaurentSeries S.k
  have hsep : IsSeparable K c₀ := Algebra.IsSeparable.isSeparable K c₀
  have hint : IsIntegral K c₀ := hsep.isIntegral
  have hdvd : (minpoly K c₀).map (algebraMap K S.K') ∣ (X - C c₀) ^ F.deg := by
    rw [← hQ', IsScalarTower.algebraMap_eq (PowerSeries S.k) K S.K', ← Polynomial.map_map]
    refine Polynomial.map_dvd _ (minpoly.dvd K c₀ ?_)
    rw [aeval_def, eval₂_eq_eval_map, Polynomial.map_map, ← IsScalarTower.algebraMap_eq, hQ']
    simp [F.deg_pos.ne']
  obtain ⟨d, hd, hassoc⟩ := (dvd_prime_pow (prime_X_sub_C c₀) _).1 hdvd
  have hmon : ((minpoly K c₀).map (algebraMap K S.K')).Monic := (minpoly.monic hint).map _
  have heq : (minpoly K c₀).map (algebraMap K S.K') = (X - C c₀) ^ d :=
    eq_of_monic_of_associated hmon ((monic_X_sub_C c₀).pow d) hassoc
  have hsep' : ((X - C c₀) ^ d).Separable := heq ▸ Polynomial.Separable.map hsep
  have hd1 : d = 1 := by
    have hnd := nodup_roots hsep'
    rw [roots_pow, roots_X_sub_C, Multiset.nsmul_singleton] at hnd
    have hc := (Multiset.nodup_iff_count_le_one.1 hnd) c₀
    rw [Multiset.count_replicate_self] at hc
    have hdeg : 0 < d := by
      have := congrArg natDegree heq
      rw [natDegree_map, natDegree_pow, natDegree_X_sub_C, mul_one] at this
      rw [← this]
      exact minpoly.natDegree_pos hint
    omega
  have hmem : c₀ ∈ (algebraMap K S.K').range := by
    rw [← minpoly.natDegree_eq_one_iff]
    have := congrArg natDegree heq
    rwa [natDegree_map, hd1, pow_one, natDegree_X_sub_C] at this
  obtain ⟨z, hz⟩ := hmem
  have hzint : IsIntegral (PowerSeries S.k) z := by
    rw [← isIntegral_algebraMap_iff (B := S.K'), hz]
    exact reductionConst_isIntegral S F c hadm i
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 hzint
  have hwK : algebraMap (PowerSeries S.k) S.K' w = c₀ := by
    rw [IsScalarTower.algebraMap_apply (PowerSeries S.k) K S.K', hw, hz]
  refine ⟨w, ?_, hwK⟩
  by_contra hw0
  have hu : IsUnit w := PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 hw0)
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  apply reductionConst_nonunit S F hW c hadm i (algebraMap (PowerSeries S.k) S.K' v)
    isIntegral_algebraMap
  show c₀ * _ = 1
  rw [← hwK, ← map_mul, hv, map_one]

theorem reductionDimZero_hasGoodReductionTranslation [Fact p.Prime] (S : Setting p 0)
    (F : MonicSystem S.Lam ι) (hW : (F.map S.red).IsWeierstrass) (c : ι → S.BB)
    (hadm : (F.map S.io).Admissible c S.centre) :
    MonicSystem.HasGoodReductionTranslation S F c := by
  classical
  choose w hw0 hwc using reductionDimZero_exists_const S F hW c hadm
  let Xc : Fin 0 → S.Lam := Fin.elim0
  have hX : S.IsCoordinates Xc := ⟨fun s => s.elim0, linearIndependent_empty_type⟩
  have hY : S.centre.Y = S.recentred Xc := funext fun s => s.elim0
  let ĉ : ι → S.Lam := fun i => MvPowerSeries.C (w i)
  have hĉ0 : ∀ i, PowerSeries.constantCoeff (R := S.k) (MvPowerSeries.constantCoeff (ĉ i)) = 0 :=
    fun i => by simp [ĉ, hw0 i]
  have hĉ : ∀ i, S.io (ĉ i) - c i ∈ S.centre.ideal 1 := fun i => by
    have hio : S.io (ĉ i) = c i := by
      rw [reductionDimZero_eq_C (c i), ← hwc i]
      simp [ĉ, S.io_isExpansion.apply_C]
    rw [hio, sub_self]
    exact Ideal.zero_mem _
  exact ⟨Xc, hX, fun s => s.elim0, ⟨S.centre, hY, rfl, Centre.Equiv.refl _⟩, ĉ, hĉ0, hĉ,
    MonicSystem.translationAdmissible_of_goodReduction S F c hadm Xc hX (fun s => s.elim0)
      S.centre hY rfl (Centre.Equiv.refl _) ĉ hĉ0 hĉ⟩

end LargeCharacteristic

end

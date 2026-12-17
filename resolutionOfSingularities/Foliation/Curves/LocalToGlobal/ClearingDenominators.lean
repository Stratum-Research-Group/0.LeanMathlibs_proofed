import Foliation.Curves.LocalToGlobal.KummerCoverAsLocalisation

universe u

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal StrictHenselianSetting

open Local.Derivations Local.ThickTowers Local.BoundedCase IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

def awaySubalgebra (A : Subalgebra k E) (Q : E) (hQ : Q ∈ A) : Subalgebra k E where
  carrier := {z | ∃ N : ℕ, Q ^ N * z ∈ A}
  mul_mem' := by
    rintro a b ⟨N, hN⟩ ⟨N', hN'⟩
    exact ⟨N + N', by rw [pow_add]; convert A.mul_mem hN hN' using 1; ring⟩
  add_mem' := by
    rintro a b ⟨N, hN⟩ ⟨N', hN'⟩
    refine ⟨N + N', ?_⟩
    rw [pow_add, mul_add]
    exact A.add_mem (by convert A.mul_mem (A.pow_mem hQ N') hN using 1; ring)
      (by convert A.mul_mem (A.pow_mem hQ N) hN' using 1; ring)
  algebraMap_mem' r := ⟨0, by simpa using A.algebraMap_mem r⟩

theorem mem_awaySubalgebra_of_mem (A : Subalgebra k E) {Q : E} (hQ : Q ∈ A) {z : E} (hz : z ∈ A) : z ∈ awaySubalgebra A Q hQ :=
  ⟨0, by simpa using hz⟩

theorem exists_pow_mul_isIntegral_of_monic_root (A : Subalgebra k E) {Q : E} (hQ : Q ∈ A) (hQ0 : Q ≠ 0) {z : E} (p : Polynomial E)
    (hp : p.Monic) (hcoef : ∀ j, p.coeff j ∈ awaySubalgebra A Q hQ) (hz : p.eval z = 0) :
    ∃ N : ℕ, IsIntegral A (Q ^ N * z) := by
  classical
  let q : A := ⟨Q, hQ⟩
  let Mo := Submonoid.powers q
  have hunit : ∀ y : Mo, IsUnit (algebraMap A E y) := by
    rintro ⟨y, n, rfl⟩
    refine isUnit_iff_ne_zero.2 ?_
    show ((q ^ n : A) : E) ≠ 0
    rw [SubmonoidClass.coe_pow]
    exact pow_ne_zero _ hQ0
  letI : Algebra (Localization Mo) E := (IsLocalization.lift (M := Mo) (S := Localization Mo) hunit).toAlgebra
  haveI : IsScalarTower A (Localization Mo) E :=
    IsScalarTower.of_algebraMap_eq (fun x => (IsLocalization.lift_eq hunit x).symm)
  have hint : IsIntegral (Localization Mo) z := by
    have hl : p ∈ Polynomial.lifts (algebraMap (Localization Mo) E) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro j
      obtain ⟨N, hN⟩ := hcoef j
      refine ⟨IsLocalization.mk' (Localization Mo) (⟨_, hN⟩ : A) (⟨q ^ N, N, rfl⟩ : Mo), ?_⟩
      show IsLocalization.lift hunit (IsLocalization.mk' (Localization Mo) _ _) = _
      rw [IsLocalization.lift_mk'_spec]
      show Q ^ N * p.coeff j = ((q ^ N : A) : E) * p.coeff j
      rw [SubmonoidClass.coe_pow]
    obtain ⟨r, hr, -, hrm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hp
    exact ⟨r, hrm, by rw [← Polynomial.eval_map, hr]; exact hz⟩
  obtain ⟨⟨m, n, rfl⟩, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization Mo z hint
  refine ⟨n, ?_⟩
  have e : ((⟨q ^ n, n, rfl⟩ : Mo) • z) = Q ^ n * z := by
    show ((q ^ n : A) : E) * z = _
    rw [SubmonoidClass.coe_pow]
  rw [← e]; exact hm

theorem exists_pow_mul_isIntegral_of_pow_mem (A : Subalgebra k E) {Q : E} (hQ : Q ∈ A) (hQ0 : Q ≠ 0) {z : E} {N : ℕ} (hN : 0 < N)
    (hg : z ^ N ∈ awaySubalgebra A Q hQ) : ∃ M : ℕ, IsIntegral A (Q ^ M * z) := by
  refine exists_pow_mul_isIntegral_of_monic_root A hQ hQ0 (Polynomial.X ^ N - Polynomial.C (z ^ N)) (Polynomial.monic_X_pow_sub_C _ hN.ne')
    (fun j => ?_) (by simp)
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
  refine sub_mem ?_ ?_
  · split_ifs <;> simp [(awaySubalgebra A Q hQ).one_mem, (awaySubalgebra A Q hQ).zero_mem]
  · split_ifs
    · exact hg
    · exact (awaySubalgebra A Q hQ).zero_mem

end Foliation.Curves.LocalToGlobal

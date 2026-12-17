import Foliation.AllRanks.Local.Uniformization.NormalisationLocalisation

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open Statement.RationalCharts

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem comap_eq_minimalPrime_of_height_one (K : IntermediateField k E) (O : Subalgebra k E) (hOK : ∀ z ∈ O, z ∈ K)
    [IsIntegrallyClosed O] {r m : ℕ} (n : Fin r → E) (P : Ideal (kummerNormalization K O n m)) (hP : P.IsPrime)
    (hP1 : P.height = 1) (x : kummerNormalization K O n m) (hxP : x ∈ P) (hx0 : (x : E) ≠ 0) (g : O)
    (hxg : (x : E) ^ m = g) (q' : Ideal O) (hq' : q'.IsPrime) (hgq : g ∈ q')
    (hle : q' ≤ P.comap (Subalgebra.inclusion (Local.Uniformization.le_onor K O hOK n m))) :
    q' = P.comap (Subalgebra.inclusion (Local.Uniformization.le_onor K O hOK n m)) := by
  set hle' := Local.Uniformization.le_onor K O hOK n m
  letI : Algebra O (kummerNormalization K O n m) := (Subalgebra.inclusion hle').toRingHom.toAlgebra
  haveI : Algebra.IsIntegral O (kummerNormalization K O n m) := Local.Uniformization.onor_isIntegral K O n m hle'
  haveI : FaithfulSMul O (kummerNormalization K O n m) :=
    (faithfulSMul_iff_algebraMap_injective O (kummerNormalization K O n m)).2 (Subalgebra.inclusion_injective hle')
  haveI := hP
  haveI := hq'
  haveI : (P.comap (algebraMap O (kummerNormalization K O n m))).IsPrime := Ideal.comap_isPrime _ _
  haveI : P.LiesOver (P.comap (algebraMap O (kummerNormalization K O n m))) := ⟨rfl⟩
  obtain ⟨Q, hQP, hQ, hQlo⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := q')
    (q := P.comap (algebraMap O (kummerNormalization K O n m))) P hle
  have hover : q' = Q.under O := Ideal.over_def Q q'
  have hgQ : algebraMap O (kummerNormalization K O n m) g ∈ Q := by
    have : g ∈ Q.under O := hover ▸ hgq
    exact this
  have hxm : algebraMap O (kummerNormalization K O n m) g = x ^ m := by
    apply Subtype.ext
    show (g : E) = ((x ^ m : kummerNormalization K O n m) : E)
    rw [SubmonoidClass.coe_pow, hxg]
  rw [hxm] at hgQ
  have hxQ : x ∈ Q := hQ.mem_of_pow_mem m hgQ
  have hQeq : Q = P := by
    by_contra hne
    have hlt : Q < P := lt_of_le_of_ne hQP hne
    have hPle : P.height ≤ ((1 : ℕ) : ℕ∞) := by rw [hP1]; rfl
    have hQh := (Ideal.height_le_iff.1 hPle) Q hQ hlt
    have hQ0 : Q = ⊥ := by
      rw [← Ideal.height_eq_zero_iff_eq_bot]
      exact ENat.lt_one_iff_eq_zero.1 (by exact_mod_cast hQh)
    rw [hQ0] at hxQ
    exact hx0 (by rw [(Submodule.mem_bot _).1 hxQ]; rfl)
  rw [hover, hQeq]
  rfl

end Foliation.AllRanks.Global.EtaleSpreading

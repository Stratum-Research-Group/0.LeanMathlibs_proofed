import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.UnitMonomial
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.ToricChartComponents

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnitIn_pow {R : Subalgebra k K} {x : K} (hx : IsUnitIn R x) (m : ℕ) : IsUnitIn R (x ^ m) :=
  ⟨R.pow_mem hx.1 m, pow_ne_zero m hx.2.1, by rw [← inv_pow]; exact R.pow_mem hx.2.2 m⟩

theorem one_le_coeff_of_isInterior {R : Subalgebra k K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {β : Fin r → ℤ}
    {n : ℕ} {t : Fin n → Fin r → ℤ} (hβ : IsInterior Q β) (hF : IsFreeModuloUnits R Q e t) (b : Fin r → ℤ)
    (hb : IsUnitIn R (unitMonomial e b)) (c : Fin n → ℕ) (hβeq : β = b + ∑ i, c i • t i) : ∀ i, 1 ≤ c i := by
  obtain ⟨ht, -, hdec, huniq⟩ := hF
  intro i
  obtain ⟨m, hm⟩ := hβ.2 (t i) (ht i)
  obtain ⟨b', hb', d, hd⟩ := hdec _ hm
  have hs1 : ∑ j, (Pi.single i 1 : Fin n → ℕ) j • t j = t i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  have hs2 : ∑ j, ((d + Pi.single i 1 : Fin n → ℕ)) j • t j = ∑ j, d j • t j + t i := by
    rw [← hs1, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by rw [Pi.add_apply, add_smul])
  have hsum : m • β = b' + ∑ j, ((d + Pi.single i 1 : Fin n → ℕ)) j • t j := by
    rw [hs2, ← add_assoc, ← hd]; abel
  have h2 : m • β = m • b + ∑ j, (fun j => m * c j) j • t j := by
    rw [hβeq, smul_add, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => by rw [mul_smul])
  have hmb : IsUnitIn R (unitMonomial e (m • b)) := by rw [unitMonomial_nsmul]; exact isUnitIn_pow hb m
  have hc := congrFun (huniq (fun j => m * c j) (d + Pi.single i 1 : Fin n → ℕ) (m • b) b' hmb hb'
    (h2.symm.trans hsum)) i
  simp only [Pi.add_apply, Pi.single_eq_same] at hc
  rcases Nat.eq_zero_or_pos (c i) with h0 | h0
  · rw [h0, mul_zero] at hc; omega
  · exact h0

theorem radicalIn_unitMonomial_eq_of_isFreeModuloUnits {R : Subalgebra k K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {β : Fin r → ℤ}
    {n : ℕ} {t : Fin n → Fin r → ℤ} (hQR : ∀ q ∈ Q, unitMonomial e q ∈ R) (hβ : IsInterior Q β)
    (hF : IsFreeModuloUnits R Q e t) : radicalIn R {unitMonomial e β} = radicalIn R {unitMonomial e (∑ i, t i)} := by
  obtain ⟨b, hb, c, hβeq⟩ := hF.2.2.1 β hβ.1
  have hc := one_le_coeff_of_isInterior hβ hF b hb c hβeq
  have ht := hF.1
  have hmemQ : ∀ f : Fin n → ℕ, ∑ i, f i • t i ∈ Q := fun f =>
    AddSubmonoid.sum_mem _ (fun i _ => AddSubmonoid.nsmul_mem _ (ht i) _)
  apply Set.Subset.antisymm
  · refine radicalIn_singleton_subset_of_pow_eq_mul 1 (unitMonomial e (b + ∑ i, (c i - 1) • t i)) ?_ ?_
    · rw [unitMonomial_add]; exact R.mul_mem hb.1 (hQR _ (hmemQ _))
    · rw [pow_one, ← unitMonomial_add, hβeq]
      congr 1
      have : ∑ i, c i • t i = ∑ i, (c i - 1) • t i + ∑ i, t i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        conv_lhs => rw [← Nat.sub_add_cancel (hc i)]
        rw [succ_nsmul]
      rw [this]; abel
  · set N := ∑ i, c i
    have hle : ∀ i, c i ≤ N := fun i =>
      Finset.single_le_sum (fun j _ => Nat.zero_le (c j)) (Finset.mem_univ i)
    refine radicalIn_singleton_subset_of_pow_eq_mul N (unitMonomial e (-b + ∑ i, (N - c i) • t i)) ?_ ?_
    · rw [unitMonomial_add, unitMonomial_neg]; exact R.mul_mem hb.2.2 (hQR _ (hmemQ _))
    · rw [← unitMonomial_nsmul, ← unitMonomial_add, hβeq, Finset.smul_sum]
      congr 1
      have : ∑ i, N • t i = ∑ i, (N - c i) • t i + ∑ i, c i • t i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← add_smul, Nat.sub_add_cancel (hle i)]
      rw [this]; abel

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.ToricChartComponents

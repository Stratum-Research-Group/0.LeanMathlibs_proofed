import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.FaceLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.FaceLogCoordinates

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K}

theorem isUnitIn_div_of_isPrimeElementIn_of_mem_spanIn {p q : K} (hq : IsPrimeElementIn R q) (hq0 : q ≠ 0) (hp : p ∈ nonUnitsIn R) (h : q ∈ spanIn R {p}) :
    IsUnitIn R (q / p) := by
  obtain ⟨c, hc, e1⟩ := mem_spanIn_singleton_iff.1 h
  have hp0 : p ≠ 0 := by rintro rfl; rw [mul_zero] at e1; exact hq0 e1
  have hcq : c * p ∈ spanIn R {q} := e1 ▸ mem_spanIn_singleton_self q
  rcases hq c p hc hp.1 hcq with h1 | h1
  · obtain ⟨d, hd, e2⟩ := mem_spanIn_singleton_iff.1 h1
    exfalso
    apply hp.2
    refine ⟨hp.1, hp0, ?_⟩
    have hdp : d * p = 1 := by
      have e3 : (d * p) * q = 1 * q := by
        calc (d * p) * q = (d * q) * p := by ring
          _ = c * p := by rw [← e2]
          _ = q := e1.symm
          _ = 1 * q := (one_mul q).symm
      exact mul_right_cancel₀ hq0 e3
    rw [eq_inv_of_mul_eq_one_left hdp] at hd
    exact hd
  · obtain ⟨d, hd, e2⟩ := mem_spanIn_singleton_iff.1 h1
    have hcd : c * d = 1 := by
      have e3 : (c * d) * q = 1 * q := by
        calc (c * d) * q = c * (d * q) := by ring
          _ = c * p := by rw [← e2]
          _ = q := e1.symm
          _ = 1 * q := (one_mul q).symm
      exact mul_right_cancel₀ hq0 e3
    have hc0 : c ≠ 0 := left_ne_zero_of_mul_eq_one hcd
    have hqc : q / p = c := by rw [e1]; field_simp
    rw [hqc]
    exact ⟨hc, hc0, by rw [eq_inv_of_mul_eq_one_right hcd] at hd; exact hd⟩

theorem isUnitIn_div_symm {a b : K} (h : IsUnitIn R (a / b)) : IsUnitIn R (b / a) := by
  have h' := isUnitIn_inv h; rwa [inv_div] at h'

theorem mem_spanIn_of_isUnitIn_div {a b : K} (h : IsUnitIn R (a / b)) (hb : b ≠ 0) : a ∈ spanIn R {b} :=
  mem_spanIn_singleton_iff.2 ⟨a / b, h.1, by field_simp⟩

theorem exists_mem_spanIn_of_prod_mem_spanIn {p : K} (hp : IsPrimeElementIn R p) (hpn : p ∈ nonUnitsIn R) {n : ℕ} (f : Fin n → K)
    (hf : ∀ j, f j ∈ R) (h : ∏ j, f j ∈ spanIn R {p}) : ∃ j, f j ∈ spanIn R {p} := by
  by_contra hn
  push Not at hn
  exact prod_notMem_spanIn_singleton hp hpn Finset.univ f (fun j _ => hf j) (fun j _ => hn j) h

theorem exists_equiv_isUnitIn_div_of_isPrimeElementIn {n m : ℕ} (x : Fin n → K) (y : Fin m → K) (hxp : ∀ i, IsPrimeElementIn R (x i)) (hx0 : ∀ i, x i ≠ 0)
    (hxn : ∀ i, x i ∈ nonUnitsIn R) (hyp : ∀ j, IsPrimeElementIn R (y j)) (hy0 : ∀ j, y j ≠ 0) (hyn : ∀ j, y j ∈ nonUnitsIn R)
    (hxa : ∀ i i', i ≠ i' → x i ∉ spanIn R {x i'}) (hya : ∀ j j', j ≠ j' → y j ∉ spanIn R {y j'})
    (hxy : ∀ i, ∃ j, y j ∈ spanIn R {x i}) (hyx : ∀ j, ∃ i, x i ∈ spanIn R {y j}) :
    ∃ σ : Fin m ≃ Fin n, ∀ j, IsUnitIn R (y j / x (σ j)) := by
  choose s hs using hyx
  have hu : ∀ j, IsUnitIn R (y j / x (s j)) := fun j => isUnitIn_div_symm (isUnitIn_div_of_isPrimeElementIn_of_mem_spanIn (hxp _) (hx0 _) (hyn j) (hs j))
  have hinj : Function.Injective s := by
    intro j j' hjj
    by_contra hne
    apply hya j j' hne
    have h1 : IsUnitIn R (y j / y j') := by
      have e1 : y j / y j' = (y j / x (s j)) * (y j' / x (s j'))⁻¹ := by
        rw [hjj]; field_simp [hx0 (s j'), hy0 j']
      rw [e1]
      exact ⟨R.mul_mem (hu j).1 (hu j').2.2, mul_ne_zero (hu j).2.1 (inv_ne_zero (hu j').2.1),
        by rw [mul_inv, inv_inv]; exact R.mul_mem (hu j).2.2 (hu j').1⟩
    exact mem_spanIn_of_isUnitIn_div h1 (hy0 j')
  have hsurj : Function.Surjective s := by
    intro i
    obtain ⟨j, hj⟩ := hxy i
    have h1 : IsUnitIn R (y j / x i) := isUnitIn_div_of_isPrimeElementIn_of_mem_spanIn (hyp j) (hy0 j) (hxn i) hj
    refine ⟨j, ?_⟩
    by_contra hne
    apply hxa (s j) i hne
    have h2 : IsUnitIn R (x (s j) / x i) := by
      have e1 : x (s j) / x i = (y j / x (s j))⁻¹ * (y j / x i) := by field_simp [hx0 (s j), hy0 j, hx0 i]
      rw [e1]
      exact ⟨R.mul_mem (hu j).2.2 h1.1, mul_ne_zero (inv_ne_zero (hu j).2.1) h1.2.1,
        by rw [mul_inv, inv_inv]; exact R.mul_mem (hu j).1 h1.2.2⟩
    exact mem_spanIn_of_isUnitIn_div h2 (hx0 i)
  exact ⟨Equiv.ofBijective s ⟨hinj, hsurj⟩, fun j => hu j⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.FaceLogCoordinates

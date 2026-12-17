import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveOpenModel
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToClosedSubspace
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToOpenModel Polynomial
universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem isIntegral_of_le {B C : Subalgebra k L} (h : B ≤ C) {x : L} (hx : IsIntegral B x) : IsIntegral C x := by
  obtain ⟨P, hP, hPx⟩ := hx
  refine ⟨P.map (Subalgebra.inclusion h).toRingHom, hP.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hPx

theorem le_normalization (A : Subalgebra k L) : A ≤ normalization A := fun x hx =>
  Algebra.subset_adjoin (show IsIntegral A x from isIntegral_algebraMap (x := (⟨x, hx⟩ : A)))

theorem normalization_mono {C C' : Subalgebra k L} (h : C ≤ C') : normalization C ≤ normalization C' :=
  Algebra.adjoin_mono (fun _ hx => isIntegral_of_le h hx)

theorem isIntegral_mul_of_monic_coeff_mul_mem {D E : Subalgebra k L} (hDE : D ≤ E) {x s : L} (hsD : s ∈ D) (p : E[X]) (hpm : p.Monic)
    (hp : p.eval₂ (algebraMap E L) x = 0) (hc : ∀ i < p.natDegree, s * ((p.coeff i : E) : L) ∈ D) :
    IsIntegral D (s * x) := by
  let sE : E := ⟨s, hDE hsD⟩
  have hqm : (p.scaleRoots sE).Monic := (monic_scaleRoots_iff sE).2 hpm
  have hqc : ∀ i, (((p.scaleRoots sE).coeff i : E) : L) ∈ D := by
    intro i
    rw [coeff_scaleRoots]
    rcases lt_trichotomy i p.natDegree with h | h | h
    · obtain ⟨m, hm⟩ : ∃ m, p.natDegree - i = m + 1 := ⟨p.natDegree - i - 1, by omega⟩
      rw [hm, pow_succ]
      show ((p.coeff i : E) : L) * (s ^ m * s) ∈ D
      rw [show ((p.coeff i : E) : L) * (s ^ m * s) = s ^ m * (s * ((p.coeff i : E) : L)) by ring]
      exact D.mul_mem (D.pow_mem hsD m) (hc i h)
    · subst h
      rw [hpm.coeff_natDegree, tsub_self, pow_zero, one_mul]
      exact D.one_mem
    · rw [coeff_eq_zero_of_natDegree_lt h, zero_mul]
      exact D.zero_mem
  have hl : p.scaleRoots sE ∈ lifts (Subalgebra.inclusion hDE).toRingHom := by
    rw [lifts_iff_coeff_lifts]
    intro i
    exact ⟨⟨_, hqc i⟩, rfl⟩
  obtain ⟨q', hq'map, -, hq'm⟩ := lifts_and_natDegree_eq_and_monic hl hqm
  refine ⟨q', hq'm, ?_⟩
  have h0 : (p.scaleRoots sE).eval₂ (algebraMap E L) (algebraMap E L sE * x) = 0 :=
    scaleRoots_eval₂_eq_zero _ hp
  rw [← hq'map, eval₂_map] at h0
  exact h0

theorem exists_mul_mem_normalization_of_le {D E : Subalgebra k L} (hDE : D ≤ E) (P : L → Prop) (hP1 : P 1)
    (hPm : ∀ a b, P a → P b → P (a * b)) (hPD : ∀ a, P a → a ∈ D) (hE : ∀ y ∈ E, ∃ d, P d ∧ d * y ∈ D) :
    ∀ x ∈ normalization E, ∃ d, P d ∧ d * x ∈ normalization D := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨p, hpm, hp⟩ := hx
    have hc : ∀ i, ∃ d, P d ∧ d * ((p.coeff i : E) : L) ∈ D := fun i => hE _ (p.coeff i).2
    choose d hdP hdD using hc
    have hsP : ∀ n, P (∏ i ∈ Finset.range n, d i) := by
      intro n
      induction n with
      | zero => simpa using hP1
      | succ n ih =>
        rw [Finset.prod_range_succ]
        exact hPm _ _ ih (hdP n)
    have hsc : ∀ i < p.natDegree, (∏ j ∈ Finset.range p.natDegree, d j) * ((p.coeff i : E) : L) ∈ D := by
      intro i hi
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_range.2 hi), mul_assoc]
      exact D.mul_mem (D.prod_mem fun j _ => hPD _ (hdP j)) (hdD i)
    exact ⟨_, hsP _, Algebra.subset_adjoin (isIntegral_mul_of_monic_coeff_mul_mem hDE (hPD _ (hsP _)) p hpm hp hsc)⟩
  | algebraMap r =>
    exact ⟨1, hP1, by rw [one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨d₁, h₁, hx⟩ := hx
    obtain ⟨d₂, h₂, hy⟩ := hy
    refine ⟨d₁ * d₂, hPm _ _ h₁ h₂, ?_⟩
    have e : d₁ * d₂ * (x + y) = d₂ * (d₁ * x) + d₁ * (d₂ * y) := by ring
    rw [e]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ (le_normalization _ (hPD _ h₂)) hx)
      (Subalgebra.mul_mem _ (le_normalization _ (hPD _ h₁)) hy)
  | mul x y _ _ hx hy =>
    obtain ⟨d₁, h₁, hx⟩ := hx
    obtain ⟨d₂, h₂, hy⟩ := hy
    refine ⟨d₁ * d₂, hPm _ _ h₁ h₂, ?_⟩
    have e : d₁ * d₂ * (x * y) = (d₁ * x) * (d₂ * y) := by ring
    rw [e]
    exact Subalgebra.mul_mem _ hx hy

theorem isUnitIn_mul {R : Subalgebra k L} {a b : L} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_pow {R : Subalgebra k L} {a : L} (ha : IsUnitIn R a) (n : ℕ) : IsUnitIn R (a ^ n) := by
  induction n with
  | zero =>
    exact ⟨by rw [pow_zero]; exact R.one_mem, by simp, by rw [pow_zero, inv_one]; exact R.one_mem⟩
  | succ n ih =>
    rw [pow_succ]
    exact isUnitIn_mul ih ha

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PassesToClosedSubspace

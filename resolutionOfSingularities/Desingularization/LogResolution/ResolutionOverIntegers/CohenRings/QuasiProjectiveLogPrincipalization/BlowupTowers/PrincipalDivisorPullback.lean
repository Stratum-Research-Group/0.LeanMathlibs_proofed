import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.MonomialFactorOfDvdPow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.MonomialDivisibility
universe u

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SncPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal in
theorem principalDivisorPullback_of_frobeniusLiftBase (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ]
    [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.ExistsMonomialFactorOfDvdPow Λ := by
  intro K _ _ _ π x hxpt hsnc f h D hD hfx hf0 hh hfD
  obtain ⟨C, hS⟩ := hsnc
  have hm0 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.monomialIdealIntersectColonPrime Λ hB
  obtain ⟨M1, -, M3⟩ := hm0 K π x C hxpt hS
  have hπ : π x ⊆ x := fun g hg => (hh.2.2 hg).1
  have hxi : ∀ i, C.boundaryEquation i ∈ x := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal.boundaryEquation_mem C hS
  have hxi0 : ∀ i, C.boundaryEquation i ≠ 0 := fun i => Units.ne_zero _
  obtain ⟨a, haQ, u, hu, hhu⟩ := C.mono h hh.1 hh.2.1 hh.2.2
  have ha0 : ∀ i, 0 ≤ a i := (hS a).1 haQ
  set μ : Fin C.r → ℕ := fun i => (a i).toNat with hμ
  have hxμ : h = u * Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial C.boundaryEquation μ := by
    rw [hhu, monomial_eq_monomialUnit]
    congr 2
    unfold monomialUnit
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hμ]; simp only [Int.toNat_of_nonneg (ha0 i)]
  obtain ⟨d, rfl⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
  set c : Fin C.r → ℕ := fun i => (μ i + d) / (d + 1) with hc
  have fact1 : ∀ i, μ i ≤ (d + 1) * c i := by
    intro i
    have e := Nat.div_add_mod (μ i + d) (d + 1)
    have hr := Nat.mod_lt (μ i + d) (by omega : 0 < d + 1)
    show μ i ≤ (d + 1) * ((μ i + d) / (d + 1))
    generalize (d + 1) * ((μ i + d) / (d + 1)) = t at e ⊢
    omega
  have fact2 : ∀ i k, k < c i → k * (d + 1) < μ i := by
    intro i k hk
    have e := Nat.div_add_mod (μ i + d) (d + 1)
    have h1 : (k + 1) * (d + 1) ≤ c i * (d + 1) := Nat.mul_le_mul_right _ hk
    have h3 : c i * (d + 1) = (d + 1) * ((μ i + d) / (d + 1)) := by rw [hc, mul_comm]
    rw [h3] at h1
    have h2 : (k + 1) * (d + 1) = k * (d + 1) + (d + 1) := by ring
    rw [h2] at h1
    generalize (d + 1) * ((μ i + d) / (d + 1)) = B at e h1
    generalize k * (d + 1) = A at h1 ⊢
    omega
  obtain ⟨r0, hr0⟩ := MonomialDivisibility.mem_spanIn_singleton_iff.1 hfD
  have hMemSpanBoundaryPow : ∀ i, ∀ k ≤ c i, f ∈ spanIn x {C.boundaryEquation i ^ k} := by
    intro i k
    induction k with
    | zero => intro _; rw [pow_zero]; exact MonomialDivisibility.mem_spanIn_singleton_iff.2 ⟨⟨f, hfx⟩, mul_one f⟩
    | succ k ih =>
      intro hk
      obtain ⟨g, hg⟩ := MonomialDivisibility.mem_spanIn_singleton_iff.1 (ih (by omega))
      have hkd := fact2 i k (by omega)
      obtain ⟨e, he⟩ : ∃ e, μ i = k * (d + 1) + e + 1 := ⟨μ i - k * (d + 1) - 1, by omega⟩
      have hgP : (g : K) ^ (d + 1) ∈ boundaryStratumIdeal x C.boundaryEquation {i} := by
        unfold boundaryStratumIdeal; rw [Set.image_singleton]
        refine MonomialDivisibility.mem_spanIn_singleton_iff.2 ⟨⟨(r0 : K) * u * C.boundaryEquation i ^ e * Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial C.boundaryEquation (Function.update μ i 0), ?_⟩, ?_⟩
        · exact mul_mem (mul_mem (mul_mem r0.2 hu.1) (pow_mem (hxi i) e)) (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SncPrincipalization.monomial_mem hxi _)
        · show (r0 : K) * u * C.boundaryEquation i ^ e * Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial C.boundaryEquation (Function.update μ i 0) * C.boundaryEquation i = (g : K) ^ (d + 1)
          have hne : C.boundaryEquation i ^ (k * (d + 1)) ≠ 0 := pow_ne_zero _ (hxi0 i)
          apply mul_right_cancel₀ hne
          have : (g : K) ^ (d + 1) * C.boundaryEquation i ^ (k * (d + 1)) = f ^ (d + 1) := by rw [← hg, mul_pow, pow_mul]
          rw [this, ← hr0, hxμ, MonomialDivisibility.monomial_eq_pow_mul_update_zero C.boundaryEquation μ i, he]
          ring
      have hgi := MonomialDivisibility.mem_of_pow_mem_of_prime (M3 {i}).2 g.2 (d + 1) (Nat.succ_pos d) hgP
      unfold boundaryStratumIdeal at hgi; rw [Set.image_singleton] at hgi
      obtain ⟨g2, hg2⟩ := MonomialDivisibility.mem_spanIn_singleton_iff.1 hgi
      refine MonomialDivisibility.mem_spanIn_singleton_iff.2 ⟨g2, ?_⟩
      rw [← hg, ← hg2, pow_succ]; ring
  have hMemMonomialIdeal : ∀ s : Finset (Fin C.r), f ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialIdeal x C.boundaryEquation {b | ∀ i ∈ s, c i ≤ b i} := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial C.boundaryEquation 0 ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialIdeal x C.boundaryEquation {b : Fin C.r → ℕ | ∀ i ∈ (∅ : Finset (Fin C.r)), c i ≤ b i} :=
        Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull.monomial_mem_monomialIdeal (by simp)
      rw [show Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial C.boundaryEquation 0 = 1 by simp [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial]] at h1
      have := Submodule.smul_mem _ (⟨f, hfx⟩ : x) h1
      rwa [Subalgebra.smul_def, smul_eq_mul, mul_one] at this
    | insert j s hj ih =>
      have hE : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUpperSet {b : Fin C.r → ℕ | ∀ i ∈ s, c i ≤ b i} := fun a ha b hab i hi => le_trans (ha i hi) (hab i)
      have hE' : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUpperSet {b : Fin C.r → ℕ | c j ≤ b j} := fun a ha b hab => le_trans ha (hab j)
      have hf' : f ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialIdeal x C.boundaryEquation {b : Fin C.r → ℕ | c j ≤ b j} := by
        have hm : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial C.boundaryEquation (Pi.single j (c j)) ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialIdeal x C.boundaryEquation {b : Fin C.r → ℕ | c j ≤ b j} :=
          Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull.monomial_mem_monomialIdeal (by simp)
        rw [MonomialDivisibility.monomial_single] at hm
        have key : Submodule.span x ({C.boundaryEquation j ^ c j} : Set K) ≤
            Submodule.span x {g | ∃ a ∈ {b : Fin C.r → ℕ | c j ≤ b j}, g = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial C.boundaryEquation a} :=
          Submodule.span_le.2 (Set.singleton_subset_iff.2 hm)
        exact key (hMemSpanBoundaryPow j (c j) le_rfl)
      have hset : {b : Fin C.r → ℕ | ∀ i ∈ insert j s, c i ≤ b i} =
          {b : Fin C.r → ℕ | ∀ i ∈ s, c i ≤ b i} ∩ {b | c j ≤ b j} := by
        ext b
        simp only [Finset.mem_insert, Set.mem_ofPred_eq, Set.mem_inter_iff, forall_eq_or_imp]
        tauto
      rw [hset, ← M1 _ _ hE hE']
      exact ⟨ih, hf'⟩
  have hfc : f ∈ spanIn x {Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial C.boundaryEquation c} := by
    have hB := hMemMonomialIdeal Finset.univ
    refine monomialIdeal_subset_spanIn (fun b hb => monomial_mem_spanIn_monomial_of_le hxi (fun i => ?_)) hB
    exact (show ∀ i ∈ Finset.univ, c i ≤ b i from hb) i (Finset.mem_univ i)
  obtain ⟨f', hf'⟩ := MonomialDivisibility.mem_spanIn_singleton_iff.1 hfc
  refine ⟨Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial C.boundaryEquation c, monomial_mem_boundaryMonoid C hS hπ c, f', f'.2, by rw [← hf', mul_comm], ?_⟩
  have hpow : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial C.boundaryEquation c ^ (d + 1) = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial C.boundaryEquation μ * Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial C.boundaryEquation (fun i => (d + 1) * c i - μ i) := by
    rw [← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull.monomial_add]
    unfold Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul]
    congr 1
    simp only [Pi.add_apply]
    have := fact1 i
    rw [mul_comm]
    omega
  refine MonomialDivisibility.mem_spanIn_singleton_iff.2 ⟨⟨u⁻¹ * Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial C.boundaryEquation (fun i => (d + 1) * c i - μ i), mul_mem hu.2.2 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SncPrincipalization.monomial_mem hxi _)⟩, ?_⟩
  show u⁻¹ * Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial C.boundaryEquation (fun i => (d + 1) * c i - μ i) * h = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial C.boundaryEquation c ^ (d + 1)
  rw [hpow, hxμ]
  field_simp [hu.2.1]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls

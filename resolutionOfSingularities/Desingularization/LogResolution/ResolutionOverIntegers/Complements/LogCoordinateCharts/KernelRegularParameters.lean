import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.KernelInMaximalIdealSquare
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.RegularQuotientKernel
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.MaximalIdealSquare
open IsLocalRing
universe u

theorem map_maximalIdeal_quotient_mk {R : Type*} [CommRing R] [IsLocalRing R] (I : Ideal R) [IsLocalRing (R ⧸ I)] :
    (maximalIdeal R).map (Ideal.Quotient.mk I) = maximalIdeal (R ⧸ I) := by
  rw [← comap_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective,
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]

theorem exists_minimal_ker_generators_of_spanFinrank_eq (n : ℕ) : ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R] (R' : Type u) [CommRing R']
    [IsRegularLocalRing R'] (f : R →+* R'), Function.Surjective f → (maximalIdeal R).spanFinrank = n →
    ∃ c : ℕ, ∃ g : Fin c → R, Ideal.span (Set.range g) = RingHom.ker f ∧
      ∀ l : Fin c → R, ∑ k, l k * g k ∈ maximalIdeal R ^ 2 → ∀ k, l k ∈ maximalIdeal R := by
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro R _ _ R' _ _ f hf hn
  by_cases hk : RingHom.ker f ≤ maximalIdeal R ^ 2
  · refine ⟨0, Fin.elim0, ?_, fun _ _ k => k.elim0⟩
    rw [ker_eq_bot_of_le_maximalIdeal_sq f hf hk, Set.range_eq_empty, Ideal.span_empty]
  obtain ⟨x, hx, hx2⟩ := Set.not_subset.1 hk
  have hxm : x ∈ maximalIdeal R := ker_le_maximalIdeal_of_surjective f hf hx
  have hreg1 := Desingularization.LocalCoordinates.RegularAndNormalCrossings.RegularLocalRing.isRegularLocalRing_quotient_span_singleton hxm hx2
  have hd := Desingularization.LocalCoordinates.RegularAndNormalCrossings.RegularLocalRing.ringKrullDim_quotient_span_singleton_add_one hxm hx2
  set I := Ideal.span ({x} : Set R) with hI
  set q := Ideal.Quotient.mk I
  have hlt : (maximalIdeal (R ⧸ I)).spanFinrank < n := by
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R),
      ← IsRegularLocalRing.spanFinrank_maximalIdeal (R := R ⧸ I), hn] at hd
    have : (maximalIdeal (R ⧸ I)).spanFinrank + 1 = n := by exact_mod_cast hd
    omega
  have hsp : I ≤ RingHom.ker f := by rw [hI, Ideal.span_le, Set.singleton_subset_iff]; exact hx
  set f1 := Ideal.Quotient.lift I f hsp
  have hf1 : Function.Surjective f1 := Ideal.Quotient.lift_surjective_of_surjective _ hsp hf
  obtain ⟨c, g1, hg1, hind1⟩ := IH _ hlt (R ⧸ I) R' f1 hf1 rfl
  set G : Fin c → R := fun k => Function.surjInv (Ideal.Quotient.mk_surjective (I := I)) (g1 k)
  have hG : ∀ k, q (G k) = g1 k := fun k => Function.surjInv_eq _ _
  have hGk : ∀ k, f (G k) = 0 := fun k => by
    have : f1 (q (G k)) = 0 := by rw [hG, ← RingHom.mem_ker, ← hg1]; exact Ideal.subset_span ⟨k, rfl⟩
    rwa [show f1 (q (G k)) = f (G k) from Ideal.Quotient.lift_mk _ _ _] at this
  have hGm : ∀ k, G k ∈ maximalIdeal R := fun k => ker_le_maximalIdeal_of_surjective f hf ((RingHom.mem_ker).2 (hGk k))
  refine ⟨c + 1, Fin.cons x G, le_antisymm ?_ ?_, ?_⟩
  · rw [Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    refine Fin.cases ?_ (fun k => ?_) k
    · simpa using hx
    · simpa using hGk k
  · intro y hy
    have hqy : q y ∈ RingHom.ker f1 := by
      rw [RingHom.mem_ker, show f1 (q y) = f y from Ideal.Quotient.lift_mk _ _ _]; exact hy
    have hmap : Ideal.span (Set.range g1) = (Ideal.span (Set.range G)).map q := by
      rw [Ideal.map_span, ← Set.range_comp]; congr 1; ext k; simp [hG]
    rw [← hg1, hmap, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hqy
    obtain ⟨b, hb, hby⟩ := hqy
    have hyb : y - b ∈ I := by rw [← Ideal.Quotient.eq]; exact hby.symm
    have e : y = b + (y - b) := by ring
    rw [e]
    refine Ideal.add_mem _ (Ideal.span_mono ?_ hb) (Ideal.span_mono ?_ hyb)
    · rintro _ ⟨k, rfl⟩; exact ⟨k.succ, by simp⟩
    · rintro _ rfl; exact ⟨0, by simp⟩
  · intro l hl
    rw [Fin.sum_univ_succ] at hl
    simp only [Fin.cons_zero, Fin.cons_succ] at hl
    have hq0 : q x = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
    have hl1 : ∑ k : Fin c, q (l k.succ) * g1 k ∈ maximalIdeal (R ⧸ I) ^ 2 := by
      have : q (l 0 * x + ∑ k : Fin c, l k.succ * G k) = ∑ k : Fin c, q (l k.succ) * g1 k := by
        simp [map_sum, hq0, hG, q]
      rw [← this, ← map_maximalIdeal_quotient_mk, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hl
    have hsucc : ∀ k : Fin c, l k.succ ∈ maximalIdeal R := fun k => by
      rw [← comap_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective]; exact hind1 _ hl1 k
    have hS : ∑ k : Fin c, l k.succ * G k ∈ maximalIdeal R ^ 2 := Ideal.sum_mem _ fun k _ => by
      rw [pow_two]; exact Ideal.mul_mem_mul (hsucc k) (hGm k)
    have h0 : l 0 * x ∈ maximalIdeal R ^ 2 := by
      have := Ideal.sub_mem _ hl hS
      rwa [add_sub_cancel_right] at this
    intro k
    refine Fin.cases ?_ (fun k => hsucc k) k
    by_contra hn0
    have hu : IsUnit (l 0) := by
      by_contra hu; exact hn0 ((IsLocalRing.mem_maximalIdeal _).2 hu)
    apply hx2
    have : x = ↑hu.unit⁻¹ * (l 0 * x) := by rw [← mul_assoc, IsUnit.val_inv_mul, one_mul]
    rw [this]; exact Ideal.mul_mem_left _ _ h0

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.MaximalIdealSquare

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
universe u

theorem ker_generated_by_part_of_regular_system_of_parameters : KerOfRegularQuotientSpannedByParameters.{u} := fun R R' _ _ _ _ f hf =>
  MaximalIdealSquare.exists_minimal_ker_generators_of_spanFinrank_eq _ R R' f hf rfl

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction

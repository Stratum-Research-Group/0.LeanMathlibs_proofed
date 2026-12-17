import Mathlib
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.FiniteConeMembership

namespace Desingularization.SemistableReduction.RationalConeComplexes

theorem finiteCone_subset_finiteCone_of_forall_mem {r : ℕ} {S T : Finset (RatVec r)} (h : ∀ v ∈ S, v ∈ finiteCone T) : finiteCone S ⊆ finiteCone T := by
  rintro x ⟨a, ha, rfl⟩
  exact sum_smul_mem_finiteCone S T (fun v => v) h a ha

theorem finiteCone_image_pos_smul {r : ℕ} (S : Finset (RatVec r)) (f : RatVec r → ℚ) (hf : ∀ v ∈ S, 0 < f v) :
    finiteCone (S.image (fun v => f v • v)) = finiteCone S := by
  apply Set.Subset.antisymm
  · apply finiteCone_subset_finiteCone_of_forall_mem
    intro a ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
    exact smul_mem_finiteCone (hf v hv).le (self_mem_finiteCone_of_mem hv)
  · apply finiteCone_subset_finiteCone_of_forall_mem
    intro v hv
    have h := smul_mem_finiteCone (inv_nonneg.2 (hf v hv).le)
      (self_mem_finiteCone_of_mem (Finset.mem_image_of_mem (fun v => f v • v) hv))
    rwa [smul_smul, inv_mul_cancel₀ (hf v hv).ne', one_smul] at h

theorem heightForm_vertices_eq_pos_nat {n : ℕ} {r : Fin n → ℕ} {X : RationalConeComplex n r} (hX : X.IsAdmissible) (i : Fin n) (v : RatVec (r i))
    (hv : v ∈ X.V i) : 0 < (⌊X.l i v⌋).toNat ∧ (((⌊X.l i v⌋).toNat : ℕ) : ℚ) = X.l i v := by
  obtain ⟨k, hk⟩ := hX.lint i v (hX.vint i v hv)
  have hpos := hX.pos i v hv
  rw [hk] at hpos ⊢
  have hk0 : 0 < k := by exact_mod_cast hpos
  rw [Int.floor_intCast]
  refine ⟨by omega, ?_⟩
  have : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk0.le
  exact_mod_cast this

theorem existsWeightedPointConfig : ExistsWeightedPointConfig := by
  classical
  intro n r X hX
  set c : ℕ := ∏ i, ∏ v ∈ X.V i, (⌊X.l i v⌋).toNat with hcdef
  have hdiv : ∀ i, ∀ v ∈ X.V i, (⌊X.l i v⌋).toNat ∣ c := fun i v hv =>
    (Finset.dvd_prod_of_mem (fun v => (⌊X.l i v⌋).toNat) hv).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ v ∈ X.V i, (⌊X.l i v⌋).toNat) (Finset.mem_univ i))
  have hc : 1 ≤ c := Finset.prod_pos (fun i _ => Finset.prod_pos (fun v hv => (heightForm_vertices_eq_pos_nat hX i v hv).1))
  have hcq : (0 : ℚ) < c := by exact_mod_cast hc
  have ht : ∀ i, ∀ v ∈ X.V i, (c : ℚ) / X.l i v = ((c / (⌊X.l i v⌋).toNat : ℕ) : ℚ) := by
    intro i v hv
    rw [Nat.cast_div (hdiv i v hv) (by exact_mod_cast (heightForm_vertices_eq_pos_nat hX i v hv).1.ne'), (heightForm_vertices_eq_pos_nat hX i v hv).2]
  have htpos : ∀ i, ∀ v ∈ X.V i, 0 < (c : ℚ) / X.l i v := fun i v hv => div_pos hcq (hX.pos i v hv)
  refine ⟨⟨c, fun i => (X.V i).image (fun v => ((c : ℚ) / X.l i v) • v), fun _ _ => 0⟩,
    ⟨hc, ?_, ?_, ?_, fun _ _ _ _ _ => rfl⟩⟩
  · intro i a ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
    refine ⟨fun k => ?_, smul_mem_finiteCone (htpos i v hv).le (self_mem_finiteCone_of_mem hv), ?_⟩
    · obtain ⟨z, hz⟩ := hX.vint i v hv k
      refine ⟨((c / (⌊X.l i v⌋).toNat : ℕ) : ℤ) * z, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, hz, ht i v hv]
      rw [Int.cast_mul, Int.cast_natCast]
    · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (hX.pos i v hv).ne']
  · intro i
    exact finiteCone_image_pos_smul (X.V i) (fun v => (c : ℚ) / X.l i v) (htpos i)
  · intro j i hji p
    dsimp only
    have hl : ∀ v ∈ X.V j, X.l i (X.g j i v) = X.l j v := fun v hv =>
      hX.hl j i hji v (Submodule.subset_span hv)
    constructor
    · intro hp
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
      have hgv : X.g j i v ∈ X.V i := ((hX.vface j i hji _).1 (Finset.mem_image_of_mem _ hv)).1
      refine ⟨Finset.mem_image.2 ⟨X.g j i v, hgv, ?_⟩,
        ⟨_, smul_mem_finiteCone (htpos j v hv).le (self_mem_finiteCone_of_mem hv), rfl⟩⟩
      rw [map_smul, hl v hv]
    · rintro ⟨hp, ⟨q, hq, rfl⟩⟩
      obtain ⟨w, hw, hwq⟩ := Finset.mem_image.1 hp
      have hwσ : w ∈ X.faceCone j i := by
        refine ⟨(X.l i w / c) • q, smul_mem_finiteCone (div_nonneg (hX.pos i w hw).le hcq.le) hq, ?_⟩
        have h1 : X.l i w / c * (c / X.l i w) = 1 := by
          have := (hX.pos i w hw).ne'
          field_simp
        rw [map_smul, ← hwq, smul_smul, h1, one_smul]
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ((hX.vface j i hji w).2 ⟨hw, hwσ⟩)
      refine Finset.mem_image.2 ⟨(c / X.l j v) • v, Finset.mem_image_of_mem _ hv, ?_⟩
      rw [map_smul, ← hl v hv]
      exact hwq

end Desingularization.SemistableReduction.RationalConeComplexes

import Foliation.Curves.GaloisCharts.GoodnessSaturationCoarseModel

open Foliation.Statement.CompleteModels

universe u

namespace Foliation.Curves.GaloisCharts

section Loc
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def localizationSubalgebra' (A : Subalgebra k K) (P : Ideal A) (hP : P.IsPrime) : Subalgebra k K where
  carrier := localizationSet k A P
  mul_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
    refine ⟨a * c, b * d, fun h => ?_, ?_⟩
    · rcases hP.mem_or_mem h with h | h
      · exact hb h
      · exact hd h
    · push_cast; rw [div_mul_div_comm]
  add_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
    have hb0 : (b : K) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact P.zero_mem)
    have hd0 : (d : K) ≠ 0 := fun h => hd (by rw [show d = 0 from Subtype.ext h]; exact P.zero_mem)
    refine ⟨a * d + b * c, b * d, fun h => ?_, ?_⟩
    · rcases hP.mem_or_mem h with h | h
      · exact hb h
      · exact hd h
    · push_cast; rw [div_add_div _ _ hb0 hd0]
  algebraMap_mem' := by
    intro c
    refine ⟨algebraMap k A c, 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one P).2 h), ?_⟩
    simp

theorem coe_localizationSubalgebra' (A : Subalgebra k K) (P : Ideal A) (hP : P.IsPrime) :
    ((localizationSubalgebra' A P hP : Subalgebra k K) : Set K) = localizationSet k A P := rfl

theorem coe_ne_zero_of_notMem {A : Subalgebra k K} {P : Ideal A} {s : A} (hs : s ∉ P) : (s : K) ≠ 0 := by
  intro h
  apply hs
  rw [show s = 0 from Subtype.ext h]; exact P.zero_mem

theorem subalgebra_coe_mem_localizationSet {A : Subalgebra k K} {P : Ideal A} (hP : P.IsPrime) (a : A) : (a : K) ∈ localizationSet k A P :=
  ⟨a, 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one P).2 h), by simp⟩

end Loc

section Res
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

theorem mem_comapBaseField' {O : Subalgebra k L} {x : K} : x ∈ comapBaseField k K O ↔ algebraMap K L x ∈ O := by
  show IsScalarTower.toAlgHom k K L x ∈ O ↔ _
  rw [IsScalarTower.coe_toAlgHom']

def comapBaseFieldToSubalgebra (B : Subalgebra k L) : comapBaseField k K B →+* B :=
  ((algebraMap K L).comp (comapBaseField k K B).val.toRingHom).codRestrict B (fun c => mem_comapBaseField'.1 c.2)

theorem comapBaseFieldToSubalgebra_coe (B : Subalgebra k L) (c : comapBaseField k K B) : ((comapBaseFieldToSubalgebra B c : B) : L) = algebraMap K L (c : K) := rfl

end Res

section Gal
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L] [FiniteDimensional K L] [IsGalois K L] (B : Subalgebra k L)
  (hB : ∀ σ : L ≃ₐ[K] L, B.map (σ.restrictScalars k).toAlgHom = B)
include hB

theorem galois_apply_mem_of_stable (σ : L ≃ₐ[K] L) {b : L} (hb : b ∈ B) : σ b ∈ B := by
  rw [← hB σ]; exact Subalgebra.mem_map.2 ⟨b, hb, rfl⟩

theorem algebraMap_norm_mem {c : L} (hc : c ∈ B) : algebraMap K L (Algebra.norm K c) ∈ B := by
  rw [Algebra.norm_eq_prod_automorphisms]
  exact prod_mem fun σ _ => galois_apply_mem_of_stable B hB σ hc

theorem algebraMap_norm_mul_mem {c : L} (hc : c ∈ B) (x : K) (hcx : c * algebraMap K L x ∈ B) :
    algebraMap K L (Algebra.norm K c * x) ∈ B := by
  classical
  rw [map_mul, Algebra.norm_eq_prod_automorphisms,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ (1 : L ≃ₐ[K] L)), mul_assoc]
  refine mul_mem (prod_mem fun σ _ => galois_apply_mem_of_stable B hB σ hc) ?_
  simpa using hcx

theorem hasFractionField_comapBaseField (hF : HasFractionField k B) : HasFractionField k (comapBaseField k K B) := by
  intro x
  obtain ⟨a, ha, b, hb, hb0, hx⟩ := hF (algebraMap K L x)
  have hbx : b * algebraMap K L x ∈ B := by
    rw [hx, mul_div_cancel₀ _ hb0]; exact ha
  have hN0 : Algebra.norm K b ≠ 0 := Algebra.norm_ne_zero_iff.2 hb0
  refine ⟨Algebra.norm K b * x, mem_comapBaseField'.2 (algebraMap_norm_mul_mem B hB hb x hbx), Algebra.norm K b,
    mem_comapBaseField'.2 (algebraMap_norm_mem B hB hb), hN0, ?_⟩
  field_simp

def galoisRestrictSubalgebra (σ : L ≃ₐ[K] L) : B →+* B :=
  ((σ : L →+* L).comp B.val.toRingHom).codRestrict B (fun b => galois_apply_mem_of_stable B hB σ b.2)

theorem galoisRestrictSubalgebra_coe (σ : L ≃ₐ[K] L) (b : B) : ((galoisRestrictSubalgebra B hB σ b : B) : L) = σ b := rfl

theorem algebraMap_mem_localizationSet_iff_comapBaseField (Q : Ideal B) (hQ : Q.IsPrime) (x : K) :
    algebraMap K L x ∈ localizationSet k B Q ↔ x ∈ localizationSet k (comapBaseField k K B) (Q.comap (comapBaseFieldToSubalgebra B)) := by
  constructor
  · rintro ⟨a, b, hb, hx⟩
    have hb0 : (b : L) ≠ 0 := coe_ne_zero_of_notMem hb

    let I : Ideal B :=
      { carrier := {c | (c : L) * algebraMap K L x ∈ B}
        add_mem' := fun {c d} hc hd => by
          show ((c + d : B) : L) * _ ∈ B
          rw [Subalgebra.coe_add, add_mul]; exact add_mem hc hd
        zero_mem' := by show ((0 : B) : L) * _ ∈ B; simp
        smul_mem' := fun c d hd => by
          show ((c * d : B) : L) * _ ∈ B
          rw [Subalgebra.coe_mul, mul_assoc]; exact mul_mem c.2 hd }
    have hbI : b ∈ I := by
      show (b : L) * _ ∈ B
      rw [hx, mul_div_cancel₀ _ hb0]; exact a.2
    let f : (L ≃ₐ[K] L) → Ideal B := fun σ => Q.comap (galoisRestrictSubalgebra B hB σ)
    have hnot : ¬ ((I : Set B) ⊆ ⋃ σ ∈ ((Finset.univ : Finset (L ≃ₐ[K] L)) : Set (L ≃ₐ[K] L)), f σ) := by
      rw [Ideal.subset_union_prime 1 1 (fun σ _ _ _ => Ideal.comap_isPrime _ _)]
      rintro ⟨σ, -, hσ⟩
      let c : B := ⟨σ.symm b, galois_apply_mem_of_stable B hB σ.symm b.2⟩
      have hcI : c ∈ I := by
        show σ.symm (b : L) * algebraMap K L x ∈ B
        rw [← AlgEquiv.commutes σ.symm x, ← map_mul]
        exact galois_apply_mem_of_stable B hB σ.symm hbI
      have := hσ hcI
      apply hb
      have h2 : galoisRestrictSubalgebra B hB σ c = b := Subtype.ext (by rw [galoisRestrictSubalgebra_coe]; exact σ.apply_symm_apply _)
      rw [← h2]; exact this
    obtain ⟨c, hcI, hcU⟩ := Set.not_subset.1 hnot
    simp only [Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion, not_exists] at hcU
    have hcQ : ∀ σ, galoisRestrictSubalgebra B hB σ c ∉ Q := fun σ h => hcU σ h

    let N : B := ∏ σ : L ≃ₐ[K] L, galoisRestrictSubalgebra B hB σ c
    have hNL : (N : L) = algebraMap K L (Algebra.norm K (c : L)) := by
      rw [Algebra.norm_eq_prod_automorphisms]
      show ((∏ σ : L ≃ₐ[K] L, galoisRestrictSubalgebra B hB σ c : B) : L) = _
      rw [SubmonoidClass.coe_finsetProd]
      rfl
    have hNQ : N ∉ Q := by
      intro h
      rw [hQ.prod_mem_iff] at h
      obtain ⟨σ, -, hσ⟩ := h
      exact hcQ σ hσ
    have hc0 : (c : L) ≠ 0 := by
      intro h
      apply hcQ 1
      have : galoisRestrictSubalgebra B hB 1 c = 0 := Subtype.ext (by rw [galoisRestrictSubalgebra_coe]; simpa using h)
      rw [this]; exact Q.zero_mem
    have hN0 : Algebra.norm K (c : L) ≠ 0 := Algebra.norm_ne_zero_iff.2 hc0
    refine ⟨⟨Algebra.norm K (c : L) * x, mem_comapBaseField'.2 (algebraMap_norm_mul_mem B hB c.2 x hcI)⟩,
      ⟨Algebra.norm K (c : L), mem_comapBaseField'.2 (algebraMap_norm_mem B hB c.2)⟩, ?_, ?_⟩
    · show comapBaseFieldToSubalgebra B _ ∉ Q
      have : comapBaseFieldToSubalgebra B ⟨Algebra.norm K (c : L), mem_comapBaseField'.2 (algebraMap_norm_mem B hB c.2)⟩ = N :=
        Subtype.ext (by rw [comapBaseFieldToSubalgebra_coe, hNL])
      rw [this]; exact hNQ
    · show x = Algebra.norm K (c : L) * x / Algebra.norm K (c : L)
      field_simp
  · rintro ⟨a, b, hb, rfl⟩
    refine ⟨comapBaseFieldToSubalgebra B a, comapBaseFieldToSubalgebra B b, hb, ?_⟩
    rw [comapBaseFieldToSubalgebra_coe, comapBaseFieldToSubalgebra_coe, map_div₀]

end Gal

end Foliation.Curves.GaloisCharts

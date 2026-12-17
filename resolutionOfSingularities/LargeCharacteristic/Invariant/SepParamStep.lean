import LargeCharacteristic.Invariant.SepParamFinDim
import LargeCharacteristic.Invariant.SepParamIndependence
import LargeCharacteristic.Invariant.SepParamTower
import LargeCharacteristic.Invariant.SepParamLaurent

noncomputable section

namespace LargeCharacteristic

open IsLocalRing

private theorem sepStep_finrank_le {A K L τ : Type*} [Field A] [Field K] [Field L] [Algebra A K]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L] [FiniteDimensional A K]
    [FiniteDimensional K L] [Fintype τ] (M : IntermediateField A L) (v : τ → L)
    (hvM : ∀ t, v t ∈ M) (hv : ∀ c : τ → A, ∑ t, c t • v t = 0 → ∀ t, c t = 0)
    (hcard : Fintype.card τ = Module.finrank K L) :
    FiniteDimensional M.toSubfield L ∧ Module.finrank M.toSubfield L ≤ Module.finrank A K := by
  have : FiniteDimensional A L := Module.Finite.trans K L
  have hli : LinearIndependent A (fun t => (⟨v t, hvM t⟩ : M)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg t
    refine hv g ?_ t
    have h1 := congrArg (fun y : M => (y : L)) hg
    simpa using h1
  have h1 := hli.fintype_card_le_finrank
  rw [hcard] at h1
  have h2 := Module.finrank_mul_finrank A M L
  have h3 := Module.finrank_mul_finrank A K L
  have hpos : 0 < Module.finrank K L := Module.finrank_pos
  have hfd : FiniteDimensional M L := FiniteDimensional.right A M L
  refine ⟨inferInstanceAs (FiniteDimensional M L), ?_⟩
  change Module.finrank M L ≤ Module.finrank A K
  have h4 : Module.finrank K L * Module.finrank M L ≤ Module.finrank K L * Module.finrank A K := by
    calc Module.finrank K L * Module.finrank M L
        ≤ Module.finrank A M * Module.finrank M L := Nat.mul_le_mul_right _ h1
      _ = Module.finrank A K * Module.finrank K L := by rw [h2, h3]
      _ = Module.finrank K L * Module.finrank A K := Nat.mul_comm _ _
  exact Nat.le_of_mul_le_mul_left h4 hpos

theorem sepStep_exists {p : ℕ} [Fact p.Prime] {k C : Type*} [Field k] [CharP k p] [CommRing C]
    [IsDomain C] [IsLocalRing C] [CharP C p] (hm : maximalIdeal C ≠ ⊥)
    (Φ₁ : PowerSeries k →+* C) (hfin : Φ₁.Finite) (hinj : Function.Injective Φ₁)
    (ρ : LaurentSeries k →+* FractionRing C)
    (hρ : ∀ a, ρ (algebraMap (PowerSeries k) (LaurentSeries k) a) =
      algebraMap C (FractionRing C) (Φ₁ a))
    {B : Set k} (hB : IsPBasis p (Subtype.val : B → k)) (j₀ : k →+* C) :
    ∃ S : Finset k, (S : Set k) ⊆ B ∧ ∃ z ∈ maximalIdeal C, z ≠ 0 ∧
      ∃ θ : Fin S.card → C, (∀ i, θ i ∈ maximalIdeal C) ∧
        Subfield.closure ((Set.range fun x : FractionRing C => x ^ p) ∪ ρ '' (sepLaurentField p B S) ∪
          insert (algebraMap C (FractionRing C) z)
            (Set.range fun i => algebraMap C (FractionRing C) (j₀ (S.equivFin.symm i) + θ i))) = ⊤ := by
  classical
  have hp := (Fact.out : p.Prime)
  letI := ρ.toAlgebra
  have hKL : FiniteDimensional (LaurentSeries k) (FractionRing C) :=
    sepCore_finiteDimensional Φ₁ hfin ρ hρ
  have : CharP (LaurentSeries k) p :=
    charP_of_injective_algebraMap (algebraMap k (LaurentSeries k)).injective p
  have : CharP (FractionRing C) p :=
    charP_of_injective_algebraMap (IsFractionRing.injective C (FractionRing C)) p
  have : ExpChar (LaurentSeries k) p := ExpChar.prime hp
  set d := Module.finrank (LaurentSeries k) (FractionRing C) with hd_def
  let e := Module.finBasis (LaurentSeries k) (FractionRing C)

  let ι := {S : Finset k // (S : Set k) ⊆ B}
  have : Nonempty ι := ⟨⟨∅, by simp⟩⟩
  let F : ι → Subfield (LaurentSeries k) := fun S => sepLaurentField p B (S.1 : Set k)
  have hdir : ∀ i j : ι, ∃ l : ι, F l ≤ F i ∧ F l ≤ F j := by
    intro i j
    refine ⟨⟨i.1 ∪ j.1, by rw [Finset.coe_union]; exact Set.union_subset i.2 j.2⟩, ?_, ?_⟩
    · exact sepLaurentField_antitone (Finset.coe_subset.mpr Finset.subset_union_left)
    · exact sepLaurentField_antitone (Finset.coe_subset.mpr Finset.subset_union_right)
  have hP : ∀ x, (∀ i, x ∈ F i) → x ∈ (frobenius (LaurentSeries k) p).fieldRange := by
    intro x hx
    obtain ⟨h, hh⟩ := sepLaurentField_iInf hB x (fun S hS => hx ⟨S, hS⟩)
    exact RingHom.mem_fieldRange.mpr ⟨h, by rw [frobenius_def]; exact hh⟩
  have hv : ∀ c : Fin d → LaurentSeries k, (∀ t, c t ∈ (frobenius (LaurentSeries k) p).fieldRange) →
      ∑ t, c t • e t ^ p = 0 → ∀ t, c t = 0 := by
    intro c hc hsum t
    choose y hy using fun t => RingHom.mem_fieldRange.mp (hc t)
    have hpow : (∑ t, y t • e t) ^ p = ∑ t, c t • e t ^ p := by
      rw [sum_pow_char]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow, ← hy t, frobenius_def]
    rw [hsum] at hpow
    have h0 : ∑ t, y t • e t = 0 := pow_eq_zero_iff hp.ne_zero |>.mp hpow
    have hyt := Fintype.linearIndependent_iff.mp e.linearIndependent y h0 t
    rw [← hy t, hyt, map_zero]
  obtain ⟨⟨S, hSB⟩, hind⟩ := sepIndep_exists F (frobenius (LaurentSeries k) p).fieldRange hdir hP
    (fun t => e t ^ p) hv

  obtain ⟨hAfd, hAdeg⟩ := sepLaurentField_finrank hB S hSB
  let M' : IntermediateField (sepLaurentField p B (S : Set k)) (FractionRing C) :=
    IntermediateField.adjoin (sepLaurentField p B (S : Set k)) (Set.range fun x : FractionRing C => x ^ p)
  have hmem : ∀ t, e t ^ p ∈ M' := fun t => IntermediateField.subset_adjoin _ _ ⟨e t, rfl⟩
  have hv' : ∀ c : Fin d → sepLaurentField p B (S : Set k), ∑ t, c t • e t ^ p = 0 →
      ∀ t, c t = 0 := by
    intro c hc t
    have hs : ∀ t, c t • e t ^ p = (c t : LaurentSeries k) • e t ^ p := fun t => by
      rw [Algebra.smul_def, Algebra.smul_def,
        IsScalarTower.algebraMap_apply (sepLaurentField p B (S : Set k)) (LaurentSeries k)]
      rfl
    simp only [hs] at hc
    exact Subtype.ext (hind (fun t => (c t : LaurentSeries k)) (fun t => (c t).2) hc t)
  obtain ⟨hfdM, hdeg0⟩ := sepStep_finrank_le M' (fun t => e t ^ p) hmem hv' (Fintype.card_fin _)
  have hdeg : Module.finrank M'.toSubfield (FractionRing C) ≤ p ^ (S.card + 1) := hdeg0.trans hAdeg
  have hMp : ∀ x : FractionRing C, x ^ p ∈ M'.toSubfield :=
    fun x => IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩
  obtain ⟨z, hzm, hz0, θ, hθm, htop⟩ := sepTower_exists (maximalIdeal C) hm M'.toSubfield hMp hdeg
    (fun i => j₀ (S.equivFin.symm i))
  refine ⟨S, hSB, z, hzm, hz0, θ, hθm, ?_⟩
  rw [eq_top_iff, ← htop, Subfield.closure_le]
  rintro y (hy | hy)
  · have hle : M'.toSubfield ≤ Subfield.closure ((Set.range fun x : FractionRing C => x ^ p) ∪
        ρ '' (sepLaurentField p B S) ∪ insert (algebraMap C (FractionRing C) z)
          (Set.range fun i => algebraMap C (FractionRing C) (j₀ (S.equivFin.symm i) + θ i))) := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro w (⟨a, rfl⟩ | ⟨x, rfl⟩)
      · exact Subfield.subset_closure (Or.inl (Or.inr ⟨(a : LaurentSeries k), a.2, rfl⟩))
      · exact Subfield.subset_closure (Or.inl (Or.inl ⟨x, rfl⟩))
    exact hle hy
  · exact Subfield.subset_closure (Or.inr hy)

end LargeCharacteristic

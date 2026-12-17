import Mathlib
import Foliation.CodimOne.ClosedForms.TorusAndWeightStatements
import Foliation.CodimOne.ClosedForms.MaximalIdealPowersAndLimits
import Foliation.CodimOne.ClosedForms.JointEigenvectorLifting
import Foliation.CodimOne.ClosedForms.CotangentJointEigenvectors

universe u v w

open MvPowerSeries Foliation.CodimOne.PowerSeries

namespace Foliation.CodimOne.ClosedForms

variable (K : Type u) [Field K] (σ : Type v) [Fintype σ] [DecidableEq σ]

theorem exists_eigencoordinates_of_commute_isAdicSemisimple [IsAlgClosed K] [CharZero K] (ι : Type w) [Fintype ι]
    (S : ι → Derivation K (MvPowerSeries σ K) (MvPowerSeries σ K)) (B : Finset σ)
    (hS : ∀ j, IsAdicSemisimple K (S j)) (hc : ∀ i j, ⁅S i, S j⁆ = 0) :
      ∃ (z : σ → MvPowerSeries σ K) (w : ι → σ → K), IsFormalCoordinateSystem z ∧
        (∀ j i, S j (z i) = algebraMap K (MvPowerSeries σ K) (w j i) * z i) ∧
        ((∀ j, ∀ b ∈ B, S j (X b) ∈ Ideal.span {(X b : MvPowerSeries σ K)}) →
          ∀ b ∈ B, z b ∈ Ideal.span {(X b : MvPowerSeries σ K)}) := by
  classical
  set m := IsLocalRing.maximalIdeal (MvPowerSeries σ K) with hm
  let T : ι → Module.End K (MvPowerSeries σ K) := fun j => (S j).toLinearMap
  have hTS : ∀ j f, T j f = S j f := fun j f => rfl
  have hτ : ∀ j n, ∃ τ : Module.End K (MvPowerSeries σ K ⧸ m ^ n),
      InducesOnQuotient K σ (m ^ n) (T j) τ ∧ τ.IsSemisimple := fun j n => (hS j).2 n
  have hcomm : ∀ i j, Commute (T i) (T j) := by
    intro i j
    refine LinearMap.ext fun f => ?_
    rw [Module.End.mul_apply, Module.End.mul_apply, hTS, hTS, hTS, hTS]
    have := congrArg (fun D => D f) (hc i j)
    simp only [Derivation.commutator_apply, Derivation.zero_apply] at this
    exact sub_eq_zero.1 this
  have hmS : ∀ j, ∀ f ∈ m, S j f ∈ m := fun j => (hS j).1
  have hm2 : ∀ j, ∀ f ∈ m ^ 2, T j f ∈ m ^ 2 := fun j => by
    obtain ⟨τ, hind, -⟩ := hτ j 2; exact apply_mem_of_inducesOnQuotient _ τ hind

  let B' : Finset σ := if (∀ j, ∀ b ∈ B, S j (X b) ∈ Ideal.span {(X b : MvPowerSeries σ K)}) then B else ∅
  have hB' : ∀ j, ∀ b ∈ B', S j (X b) ∈ Ideal.span {(X b : MvPowerSeries σ K)} := by
    intro j b hb
    by_cases h : ∀ j, ∀ b ∈ B, S j (X b) ∈ Ideal.span {(X b : MvPowerSeries σ K)}
    · simp only [B', if_pos h] at hb; exact h j b hb
    · simp [B', if_neg h] at hb

  let A : ι → Module.End K (σ → K) := fun j => linearCoeffs ∘ₗ T j ∘ₗ linearSeries
  have hA : ∀ j v, A j v = linearCoeffs (T j (linearSeries v)) := fun j v => rfl
  have hkey : ∀ j, ∀ f ∈ m, linearCoeffs (T j f) = A j (linearCoeffs f) := by
    intro j f hf
    rw [hA, ← sub_eq_zero, ← map_sub, ← map_sub]
    exact linearCoeffs_eq_zero_of_mem_maximalIdeal_sq _ (hm2 j _ (sub_linearSeries_linearCoeffs_mem_sq f hf))
  have hAss : ∀ j, (A j).IsSemisimple := by
    intro j
    obtain ⟨τ, hind, hss⟩ := hτ j 2
    haveI := finiteDimensional_quotient_maximalIdeal_pow (K := K) (σ := σ) 2
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hss.minpoly_squarefree ?_
    refine LinearMap.ext fun v => ?_
    have h := map_aeval_apply_of_intertwines_on (T j) (A j) linearCoeffs (m.restrictScalars K) (fun f hf => hmS j f hf) (hkey j)
      (minpoly K τ) (linearSeries v) (linearSeries_mem_maximalIdeal v)
    rw [linearCoeffs_linearSeries] at h
    rw [LinearMap.zero_apply, ← h]
    apply linearCoeffs_eq_zero_of_mem_maximalIdeal_sq
    rw [← Submodule.Quotient.mk_eq_zero, mk_aeval_eq_aeval_of_inducesOnQuotient (T j) τ hind, minpoly.aeval, LinearMap.zero_apply]
  have hAc : ∀ i j, Commute (A i) (A j) := by
    intro i j
    refine LinearMap.ext fun v => ?_
    rw [Module.End.mul_apply, Module.End.mul_apply]
    have e1 : A i (A j v) = linearCoeffs (T i (T j (linearSeries v))) := by
      rw [hA j]; exact (hkey i _ (hmS j _ (linearSeries_mem_maximalIdeal v))).symm
    have e2 : A j (A i v) = linearCoeffs (T j (T i (linearSeries v))) := by
      rw [hA i]; exact (hkey j _ (hmS i _ (linearSeries_mem_maximalIdeal v))).symm
    rw [e1, e2, ← Module.End.mul_apply, (hcomm i j).eq, Module.End.mul_apply]

  set E : Set (σ → K) := {v | ∃ w : ι → K, ∀ j, A j v = w j • v} with hEdef
  have hE : Submodule.span K E = ⊤ := span_jointEigenvectors_eq_top A hAss hAc
  have h0E : (0 : σ → K) ∈ E := ⟨0, fun j => by simp⟩
  have hstd : Submodule.span K (Set.range (fun i : σ => (Pi.single i 1 : σ → K))) = ⊤ := by
    have e : (fun i : σ => (Pi.single i 1 : σ → K)) = ⇑(Pi.basisFun K σ) :=
      funext fun i => (Pi.basisFun_apply K σ i).symm
    rw [e]; exact (Pi.basisFun K σ).span_eq
  obtain ⟨v', hv'E, hv'B, hv'span⟩ := exists_replace_on_finset_span_eq_top E hE h0E _ hstd (Finset.univ.filter (· ∉ B'))
  have hvE : ∀ i, v' i ∈ E := by
    intro i
    by_cases hi : i ∈ B'
    · rw [hv'B i (by simp [hi])]
      have : ∀ j, ∃ c : K, A j (Pi.single i 1) = c • (Pi.single i 1 : σ → K) := by
        intro j
        obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 (hB' j i hi)
        refine ⟨constantCoeff g, ?_⟩
        rw [hA, linearSeries_single, hTS, ← hg]
        have hsplit : g * X i = (constantCoeff g) • (X i : MvPowerSeries σ K) +
            (g - C (constantCoeff g)) * X i := by
          rw [MvPowerSeries.smul_eq_C_mul]; ring
        rw [hsplit, map_add, map_smul, linearCoeffs_eq_zero_of_mem_maximalIdeal_sq ((g - C (constantCoeff g)) * X i), add_zero]
        · rw [← linearSeries_single, linearCoeffs_linearSeries]
        · rw [pow_two]
          exact Ideal.mul_mem_mul (by rw [mem_maximalIdeal_iff_constantCoeff_eq_zero]; simp) (by rw [mem_maximalIdeal_iff_constantCoeff_eq_zero]; simp)
      choose c hc using this
      exact ⟨c, hc⟩
    · exact hv'E i (by simp [hi])
  choose W hW using hvE

  let J : σ → Submodule K (MvPowerSeries σ K) := fun i =>
    if i ∈ B' then (Ideal.span {(X i : MvPowerSeries σ K)}).restrictScalars K else m.restrictScalars K
  have hXm : ∀ i, (X i : MvPowerSeries σ K) ∈ m := fun i => by rw [hm, mem_maximalIdeal_iff_constantCoeff_eq_zero]; simp
  have hJm : ∀ i, ∀ f ∈ J i, f ∈ m := by
    intro i f hf
    by_cases hi : i ∈ B'
    · simp only [J, if_pos hi, Submodule.restrictScalars_mem] at hf
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hf
      exact Ideal.mul_mem_left _ _ (hXm i)
    · simpa only [J, if_neg hi, Submodule.restrictScalars_mem] using hf
  have hJst : ∀ i j, ∀ f ∈ J i, T j f ∈ J i := by
    intro i j f hf
    by_cases hi : i ∈ B'
    · simp only [J, if_pos hi, Submodule.restrictScalars_mem] at hf ⊢
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hf
      rw [hTS, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hB' j i hi))
        (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
    · simp only [J, if_neg hi, Submodule.restrictScalars_mem] at hf ⊢
      exact hmS j f hf
  have hJc : ∀ i (z : MvPowerSeries σ K), (∀ k, ∃ y ∈ J i, z - y ∈ m ^ k) → z ∈ J i := by
    intro i z h
    by_cases hi : i ∈ B'
    · simp only [J, if_pos hi, Submodule.restrictScalars_mem] at h ⊢
      rw [Ideal.mem_span_singleton, X_dvd_iff]
      intro e he
      obtain ⟨y, hy, hzy⟩ := h (e.degree + 1)
      have h1 : coeff e y = 0 := X_dvd_iff.1 (Ideal.mem_span_singleton.1 hy) e he
      have h2 : coeff e (z - y) = 0 := coeff_eq_zero_of_mem_maximalIdeal_pow _ _ hzy e (by omega)
      rw [map_sub, h1, sub_zero] at h2
      exact h2
    · simp only [J, if_neg hi, Submodule.restrictScalars_mem] at h ⊢
      obtain ⟨y, hy, hzy⟩ := h 1
      rw [pow_one] at hzy
      have : z = y + (z - y) := by abel
      rw [this]; exact add_mem hy hzy
  have hu : ∀ i, ∀ j, T j (linearSeries (v' i)) - W i j • linearSeries (v' i) ∈ m ^ 2 := by
    intro i j
    apply mem_maximalIdeal_sq_of_linearCoeffs_eq_zero
    · exact sub_mem (hmS j _ (linearSeries_mem_maximalIdeal _)) (Submodule.smul_of_tower_mem _ _ (linearSeries_mem_maximalIdeal _))
    · rw [map_sub, map_smul, ← hA, linearCoeffs_linearSeries, hW, sub_self]
  have huJ : ∀ i, linearSeries (v' i) ∈ J i := by
    intro i
    by_cases hi : i ∈ B'
    · simp only [J, if_pos hi, Submodule.restrictScalars_mem]
      rw [hv'B i (by simp [hi]), linearSeries_single]
      exact Ideal.mem_span_singleton_self _
    · simp only [J, if_neg hi, Submodule.restrictScalars_mem]; exact linearSeries_mem_maximalIdeal _
  have hlift : ∀ i, ∃ z ∈ J i, z - linearSeries (v' i) ∈ m ^ 2 ∧ ∀ j, T j z = W i j • z :=
    fun i => exists_jointEigenvector_of_mod_sq T hτ hcomm (J i) (hJst i) (hJc i) (W i) (linearSeries (v' i)) (huJ i) (hu i)
  choose z hzJ hzu hzeig using hlift
  refine ⟨z, fun j i => W i j, ?_, ?_, ?_⟩
  · show Ideal.span (Set.range z) = IsLocalRing.maximalIdeal (MvPowerSeries σ K)
    apply le_antisymm
    · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact hJm i _ (hzJ i)
    · have hLz : ∀ i, linearCoeffs (z i) = v' i := by
        intro i
        have := linearCoeffs_eq_zero_of_mem_maximalIdeal_sq _ (hzu i)
        rw [map_sub, linearCoeffs_linearSeries, sub_eq_zero] at this; exact this
      have hfg : m.FG := by
        rw [hm, maximalIdeal_eq_span_range_X]; exact Submodule.fg_span (Set.finite_range _)
      refine Submodule.le_of_le_smul_of_le_jacobson_bot hfg
        (le_of_eq (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm) ?_
      intro f hf
      have hLf : linearCoeffs f ∈ Submodule.span K (Set.range v') := by rw [hv'span]; exact Submodule.mem_top
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hLf
      have hg : ∑ i, c i • z i ∈ Ideal.span (Set.range z) :=
        Ideal.sum_mem _ fun i _ => Submodule.smul_of_tower_mem _ _ (Ideal.subset_span ⟨i, rfl⟩)
      have hrest : f - ∑ i, c i • z i ∈ m ^ 2 := by
        apply mem_maximalIdeal_sq_of_linearCoeffs_eq_zero
        · exact sub_mem hf (Ideal.sum_mem _ fun i _ => Submodule.smul_of_tower_mem _ _ (hJm i _ (hzJ i)))
        · rw [map_sub, map_sum]; simp_rw [map_smul, hLz]; rw [hc, sub_self]
      have : f = ∑ i, c i • z i + (f - ∑ i, c i • z i) := by abel
      rw [this]
      refine Submodule.add_mem_sup hg ?_
      rw [Ideal.smul_eq_mul, ← pow_two]; exact hrest
  · intro j i
    rw [← hTS, hzeig i j, Algebra.smul_def]
  · intro hB b hb
    have hbB' : b ∈ B' := by simp only [B', if_pos hB]; exact hb
    have := hzJ b
    simp only [J, if_pos hbB', Submodule.restrictScalars_mem] at this
    exact this

end Foliation.CodimOne.ClosedForms

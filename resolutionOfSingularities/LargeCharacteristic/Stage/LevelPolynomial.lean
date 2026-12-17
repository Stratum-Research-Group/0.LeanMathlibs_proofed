import LargeCharacteristic.Stage.LevelSuccessor
import LargeCharacteristic.Stage.StageComponent

noncomputable section

namespace LargeCharacteristic

open Polynomial

variable {R : Type*} [CommRing R] {r : ℕ}
variable {st : AffineStage R r} {FF : ℤ → Ideal st.algebra} {e : Fin r → ℕ}
  {st' : AffineStage R (r + 1)}

section
variable (hst' : IsLevelSuccessor st FF e st') (hhom : ∀ i, IsHomogeneousIdealOf (FF i))
  (h0 : FF 0 = ⊤)

def levelPoly : Polynomial st.algebra →+* st'.algebra :=
  Polynomial.eval₂RingHom (levelBase hst' hhom h0).toRingHom (st'.tauElem (Fin.last r))

theorem levelPoly_C (b : st.algebra) : levelPoly hst' hhom h0 (C b) = levelBase hst' hhom h0 b := by
  simp [levelPoly]

theorem levelPoly_X : levelPoly hst' hhom h0 X = st'.tauElem (Fin.last r) := by
  simp [levelPoly]

theorem levelPoly_coe (f : Polynomial st.algebra) :
    (levelPoly hst' hhom h0 f : Laurent R (r + 1)) =
      ∑ n ∈ f.support, levelShift e (-(n : ℤ)) ((f.coeff n : st.algebra) : Laurent R r) := by
  rw [levelPoly, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
    AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Subalgebra.coe_mul, levelSucc_tau_last_pow_coe]
  change ((levelBase hst' hhom h0 (f.coeff n) : st'.algebra) : Laurent R (r + 1)) * _ = _
  rw [levelBase_coe, levelShift_mul_levelT, zero_sub]

theorem levelPoly_coeff (f : Polynomial st.algebra) (l : Fin r → ℤ) (n : ℕ) :
    (levelPoly hst' hhom h0 f : Laurent R (r + 1)).coeff (Fin.snoc l (∑ j, (e j : ℤ) * l j + n)) =
      ((f.coeff n : st.algebra) : Laurent R r).coeff l := by
  classical
  rw [levelPoly_coe, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [levelShift_coeff]
  rw [Finset.sum_eq_single n]
  · simp
  · intro m _ hm
    rw [if_neg]
    intro h
    apply hm
    omega
  · intro hn
    rw [Polynomial.notMem_support_iff] at hn
    simp [hn]

theorem levelPoly_injective : Function.Injective (levelPoly hst' hhom h0) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  apply Polynomial.ext
  intro n
  apply Subtype.ext
  rw [← AddMonoidAlgebra.coeff_inj]
  ext l
  rw [← levelPoly_coeff hst' hhom h0 f l n, hf]
  simp

theorem levelPoly_exists_mul (x : st'.algebra) : ∃ (K : ℕ) (f : Polynomial st.algebra),
    x * st'.tauElem (Fin.last r) ^ K = levelPoly hst' hhom h0 f := by
  classical
  have hhomog : ∀ (y : st'.algebra) (v : Fin (r + 1) → ℤ),
      (y : Laurent R (r + 1)).IsHomogeneousOfDegree v →
      ∃ (K : ℕ) (f : Polynomial st.algebra), y * st'.tauElem (Fin.last r) ^ K = levelPoly hst' hhom h0 f := by
    intro y v hy
    rw [← Fin.snoc_init_self v] at hy
    obtain ⟨h, hF, heq⟩ := levelSucc_eq_levelShift hst' hy
    set i := ∑ j, (e j : ℤ) * Fin.init v j - v (Fin.last r) with hi
    have h1 : (0 : ℤ) ≤ (i.toNat : ℤ) - i := by
      have := Int.self_le_toNat i
      omega
    refine ⟨i.toNat, C ⟨_, h⟩ * X ^ ((i.toNat : ℤ) - i).toNat, ?_⟩
    apply Subtype.ext
    rw [map_mul, map_pow, levelPoly_C, levelPoly_X, Subalgebra.coe_mul, Subalgebra.coe_mul,
      levelSucc_tau_last_pow_coe, levelSucc_tau_last_pow_coe, levelBase_coe]
    nth_rw 1 [heq]
    rw [levelShift_mul_levelT, levelShift_mul_levelT, Int.toNat_of_nonneg h1]
    congr 1
    ring
  have hadd : ∀ y z : st'.algebra,
      (∃ (K : ℕ) (f : Polynomial st.algebra), y * st'.tauElem (Fin.last r) ^ K = levelPoly hst' hhom h0 f) →
      (∃ (K : ℕ) (f : Polynomial st.algebra), z * st'.tauElem (Fin.last r) ^ K = levelPoly hst' hhom h0 f) →
      ∃ (K : ℕ) (f : Polynomial st.algebra), (y + z) * st'.tauElem (Fin.last r) ^ K =
        levelPoly hst' hhom h0 f := by
    rintro y z ⟨K, f, hf⟩ ⟨K', g, hg⟩
    refine ⟨K + K', f * X ^ K' + g * X ^ K, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, levelPoly_X, ← hf, ← hg, pow_add]
    ring
  rw [stage_eq_sum_stageComponent x]
  induction (x : Laurent R (r + 1)).coeff.support using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp⟩
  | insert v s hv ih =>
    rw [Finset.sum_insert hv]
    exact hadd _ _ (hhomog _ v (stageComponent_isHomogeneousOfDegree x v)) ih

theorem levelPoly_comap_eq {q' : Ideal st'.algebra} [q'.IsPrime] (hq' : IsHomogeneousIdealOf q')
    (hT : st'.tauElem (Fin.last r) ∉ q') :
    q'.comap (levelPoly hst' hhom h0) = (q'.comap (levelBase hst' hhom h0)).map C := by
  apply le_antisymm
  · intro f hf
    rw [Ideal.mem_map_C_iff]
    intro n
    rw [Ideal.mem_comap] at hf ⊢
    rw [stage_eq_sum_stageComponent (f.coeff n), map_sum]
    refine Ideal.sum_mem _ fun l _ => ?_
    have hc := hq' _ hf (Fin.snoc l (∑ j, (e j : ℤ) * l j + n))
      (st'.algebra_isGraded _ (levelPoly hst' hhom h0 f).2 _)
    have heq : (⟨_, st'.algebra_isGraded _ (levelPoly hst' hhom h0 f).2
        (Fin.snoc l (∑ j, (e j : ℤ) * l j + n))⟩ : st'.algebra) =
        levelBase hst' hhom h0 (st.stageComponent (f.coeff n) l) * st'.tauElem (Fin.last r) ^ n := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, levelSucc_tau_last_pow_coe, levelBase_coe, levelShift_mul_levelT,
        stageComponent_coe, levelShift_monomial]
      change Laurent.monomial _ ((levelPoly hst' hhom h0 f : Laurent R (r + 1)).coeff _) = _
      rw [levelPoly_coeff]
      congr 2
      ring
    rw [heq] at hc
    exact (Ideal.IsPrime.mem_or_mem ‹_› hc).resolve_right
      (fun h => hT (Ideal.IsPrime.mem_of_pow_mem ‹_› _ h))
  · rw [Ideal.map_le_iff_le_comap]
    intro b hb
    rw [Ideal.mem_comap, Ideal.mem_comap, levelPoly_C]
    exact hb

end

end LargeCharacteristic

end

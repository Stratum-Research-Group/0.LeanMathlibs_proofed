import Foliation.AllRanks.Local.IndEtale.ClosedSubmodulesFreeModulesNakayama

universe u v w

namespace Foliation.AllRanks.Local.IndEtale

open IsLocalRing

theorem completeLocalRingAdicComplete : CompleteLocalRingAdicComplete.{u} := by
  intro R _ _ _ hc I hI
  have hIm : I ≤ maximalIdeal R := le_maximalIdeal hI
  have hle : ∀ n : ℕ, I ^ n • (⊤ : Submodule R R) ≤ (maximalIdeal R) ^ n • ⊤ := fun n =>
    Submodule.smul_mono_left (Ideal.pow_right_mono hIm n)
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    exact hc.haus' x (fun n => (hx n).mono (hle n))
  · intro f hf
    obtain ⟨L, hL⟩ := hc.prec' f (fun h => (hf h).mono (hle _))
    refine ⟨L, fun n => ?_⟩
    rw [SModEq.sub_mem]
    have key : f n - L ∈ ⨅ k : ℕ, ((I ^ n • ⊤ : Submodule R R) ⊔ (maximalIdeal R) ^ k • ⊤) := by
      rw [Submodule.mem_iInf]; intro k
      have h1 : f n - f (max n k) ∈ I ^ n • (⊤ : Submodule R R) :=
        SModEq.sub_mem.1 (hf (le_max_left n k))
      have h2 : f (max n k) - L ∈ (maximalIdeal R) ^ k • (⊤ : Submodule R R) :=
        Submodule.smul_mono_left (Ideal.pow_le_pow_right (le_max_right n k))
          (SModEq.sub_mem.1 (hL (max n k)))
      have : f n - L = (f n - f (max n k)) + (f (max n k) - L) := by ring
      rw [this]; exact Submodule.add_mem_sup h1 h2
    rwa [submoduleAdicClosed.{u, u} R R (I ^ n • ⊤)] at key

theorem gradedDegreeZeroNormal : GradedDegreeZeroNormal.{u, v} := by
  intro R _ _ _ ι _ _ 𝒜 _
  let S := SetLike.GradeZero.subring 𝒜
  let K := FractionRing R
  let f : S →+* K := (algebraMap R K).comp S.subtype
  have hf : Function.Injective f := (IsFractionRing.injective R K).comp Subtype.val_injective
  let L := FractionRing S
  let φ : L →+* K := IsFractionRing.lift hf
  have hφ : ∀ s : S, φ (algebraMap S L s) = algebraMap R K (s : R) := fun s => by
    simp [φ, f, IsFractionRing.lift_algebraMap]
  rw [isIntegrallyClosed_iff L]
  intro x hx
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := S) x
  have hint : IsIntegral R (φ (algebraMap S L a / algebraMap S L b)) := by
    obtain ⟨p, hpm, hp⟩ := hx
    refine ⟨p.map S.subtype, hpm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have : (algebraMap R K).comp S.subtype = φ.comp (algebraMap S L) := by
      ext s; simp [hφ]
    rw [this, ← Polynomial.hom_eval₂, hp, map_zero]
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
  have hbS : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hb0 : (b : R) ≠ 0 := fun h => hbS (Subtype.ext h)
  have hbL : algebraMap S L b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have hrb : (b : R) * r = (a : R) := by
    apply IsFractionRing.injective R K
    rw [map_mul, hr, ← hφ, ← hφ, ← map_mul, mul_div_cancel₀ _ hbL]
  have hr0 : r ∈ 𝒜 0 := by
    classical
    have hcomp : ∀ i, i ≠ 0 → (DirectSum.decompose 𝒜 r i : R) = 0 := by
      intro i hi
      have h1 : (DirectSum.decompose 𝒜 ((b : R) * r) i : R) = (b : R) * DirectSum.decompose 𝒜 r i :=
        DirectSum.coe_decompose_mul_of_left_mem_zero 𝒜 b.2
      have h2 : (DirectSum.decompose 𝒜 (a : R) i : R) = 0 :=
        DirectSum.decompose_of_mem_ne 𝒜 a.2 (Ne.symm hi)
      rw [hrb, h2] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left hb0
    have : r = (DirectSum.decompose 𝒜 r 0 : R) := by
      conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 r]
      rw [Finset.sum_eq_single 0]
      · intro i _ hi; exact hcomp i hi
      · intro h0
        rw [DFinsupp.notMem_support_iff.1 h0]; rfl
    rw [this]; exact (DirectSum.decompose 𝒜 r 0).2
  refine ⟨⟨r, hr0⟩, ?_⟩
  apply φ.injective
  rw [hφ]; exact hr

end Foliation.AllRanks.Local.IndEtale

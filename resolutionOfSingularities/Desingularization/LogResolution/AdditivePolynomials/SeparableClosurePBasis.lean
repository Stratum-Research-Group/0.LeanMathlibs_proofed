import Desingularization.LogResolution.AdditivePolynomials.PowCharLinearIndependence
universe u

namespace Desingularization.LogResolution.AnalyticFrames.SeparableSpecialization
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

variable (p : ℕ) [Fact p.Prime]

lemma eq_zero_of_isPBasis_sum_eq_zero {K : Type u} [Field K] {j : ℕ} {u : Fin j → K} (hu : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsPBasis p u)
    (a : (Fin j → Fin p) → K) (ha : ∑ I, (∏ s, u s ^ (I s : ℕ)) * a I ^ p = 0) : a = 0 := by
  obtain ⟨a0, -, huniq⟩ := hu 0
  have h1 := huniq a ha.symm
  have h2 := huniq 0 (by simp [zero_pow (Fact.out : p.Prime).ne_zero])
  rw [h1, h2]

lemma isPBasis_algebraMap_of_isSeparable {K L : Type u} [Field K] [Field L] [Algebra K L] [Algebra.IsSeparable K L] [CharP K p]
    {j : ℕ} (u : Fin j → K) (hu : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsPBasis p u) : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsPBasis p (fun s => algebraMap K L (u s)) := by
  classical
  haveI : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  haveI : ExpChar K p := ExpChar.prime (Fact.out : p.Prime)
  have hmon : ∀ I : Fin j → Fin p, (∏ s, algebraMap K L (u s) ^ (I s : ℕ)) =
      algebraMap K L (∏ s, u s ^ (I s : ℕ)) := fun I => by simp [map_prod, map_pow]
  have hz : ∀ z : (Fin j → Fin p) → L,
      ∑ I, (∏ s, algebraMap K L (u s) ^ (I s : ℕ)) * z I ^ p = 0 → z = 0 := by
    intro z hz
    obtain ⟨r, e, a, he, ha⟩ := exists_linearIndependent_eq_sum_smul (K := K) z
    have hep : LinearIndependent K (fun k => e k ^ p ^ 1) :=
      he.map_pow_expChar_pow_of_isSeparable p 1
    have hsum : ∑ k, (∑ I, (∏ s, u s ^ (I s : ℕ)) * a I k ^ p) • e k ^ p ^ 1 = 0 := by
      rw [← hz]; simp_rw [ha, sum_pow_char, smul_pow, Finset.mul_sum, pow_one]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_smul]; refine Finset.sum_congr rfl fun I _ => ?_
      rw [hmon, Algebra.smul_def, Algebra.smul_def, map_mul, map_pow]; ring
    have hk := Fintype.linearIndependent_iff.1 hep _ hsum
    funext I
    rw [ha I]
    have : ∀ k, a I k = 0 := fun k => congrFun (eq_zero_of_isPBasis_sum_eq_zero p hu (fun I => a I k) (hk k)) I
    simp [this]
  intro y
  have hspan : Submodule.span K (Set.range fun x : L => x ^ p ^ 1) = ⊤ :=
    Field.span_map_pow_expChar_pow_eq_top_of_isSeparable p 1 (v := id) (by simp)
  have hy : y ∈ Submodule.span K (Set.range fun x : L => x ^ p ^ 1) := hspan ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hy
  choose b hb _ using fun w : L => hu (c w)
  refine ⟨fun I => ∑ w ∈ c.support, algebraMap K L (b w I) * w, ?_, ?_⟩
  · simp only
    rw [← hc, Finsupp.sum]
    simp_rw [sum_pow_char, mul_pow, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [hb w, Algebra.smul_def, map_sum, Finset.sum_mul, pow_one]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hmon, map_mul, map_pow]; ring
  · intro a' ha'
    have h0 := hz (fun I => a' I - ∑ w ∈ c.support, algebraMap K L (b w I) * w) ?_
    · funext I; exact sub_eq_zero.1 (congrFun h0 I)
    · have e1 := ha'
      simp_rw [sub_pow_char, mul_sub, Finset.sum_sub_distrib]
      rw [← e1, sub_eq_zero]
      rw [← hc, Finsupp.sum]
      simp_rw [sum_pow_char, mul_pow, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun w _ => ?_).symm
      rw [hb w, Algebra.smul_def, map_sum, Finset.sum_mul, pow_one]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [hmon, map_mul, map_pow]; ring

theorem exists_separableClosure_extension_isSeparableHom {κ E : Type u} [Field κ] [Field E] [CharP κ p] (φ : κ →+* E) (j : ℕ)
    (u : Fin j → κ) (hu : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsPBasis p u) (hφu : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.IsPBasis p (fun i => φ (u i))) :
    ∃ φ' : SeparableClosure κ →+* SeparableClosure E, IsSeparableHom p φ' ∧
      ∀ x, φ' (algebraMap κ _ x) = algebraMap E _ (φ x) := by
  classical
  haveI : CharP E p := charP_of_injective_ringHom φ.injective p
  haveI : CharP (SeparableClosure E) p :=
    charP_of_injective_algebraMap (algebraMap E (SeparableClosure E)).injective p
  letI : Algebra κ (SeparableClosure E) := ((algebraMap E (SeparableClosure E)).comp φ).toAlgebra
  let f : SeparableClosure κ →ₐ[κ] SeparableClosure E := IsSepClosed.lift
  have hf : ∀ x, f (algebraMap κ _ x) = algebraMap E _ (φ x) := fun x => f.commutes x
  refine ⟨f.toRingHom, ?_, hf⟩
  have hks := isPBasis_algebraMap_of_isSeparable p (L := SeparableClosure κ) u hu
  have hes := isPBasis_algebraMap_of_isSeparable p (L := SeparableClosure E) (fun i => φ (u i)) hφu
  intro t x hx c hc
  choose cc hcc _ using fun i => hks (c i)
  have hI : ∀ I : Fin j → Fin p, ∑ i, f (cc i I) * x i = 0 := by
    have h0 := eq_zero_of_isPBasis_sum_eq_zero p hes (fun I => ∑ i, f (cc i I) * x i) ?_
    · exact fun I => congrFun h0 I
    · rw [← hc]
      simp_rw [sum_pow_char, mul_pow, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_rhs => rw [hcc i]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, map_mul, map_prod, map_pow,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun I _ => ?_
      simp only [hf]; ring
  funext i
  rw [hcc i]
  have : ∀ I, cc i I = 0 := fun I => congrFun (hx (fun i => cc i I) (hI I)) i
  simp [this, zero_pow (Fact.out : p.Prime).ne_zero]

end Desingularization.LogResolution.AnalyticFrames.SeparableSpecialization

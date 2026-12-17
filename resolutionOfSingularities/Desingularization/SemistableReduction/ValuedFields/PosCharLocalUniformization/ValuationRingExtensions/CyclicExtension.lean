import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.TameRamification
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

def GaloisGroupEquivCyclic {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {C : Subfield Ω} (F : IntermediateField C Ω) : Prop :=
  ∀ a b : Ω, IsIntegral F a → aeval b (minpoly F a) = 0 → w b = w a

def WildInertiaTrivial (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  ∀ E L : IntermediateField C Ω, GaloisGroupEquivCyclic w E → E ≤ L → (∀ a ∈ L, IsSeparable E a) → E ≠ L →
    (∀ n : ℕ, ¬ p ∣ n → ∀ a ∈ E, ∃ b ∈ E, w b ^ n = w a) →
    (∀ G : Polynomial Ω, G.Monic → (∀ i, G.coeff i ∈ E ∧ w (G.coeff i) ≤ 1) → ∀ θ, G.eval θ = 0 →
      w ((derivative G).eval θ) = 1 → ∃ c ∈ E, w (θ - c) < 1) →
    ∃ y ∈ L, y ∉ E ∧ y ^ p - y ∈ E

def ResidueFieldCompatible (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → LocalUniformizationSetting p w C → ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω)
    (F : IntermediateField C Ω), IsSemistableShape w C x W θ → (F : Set Ω) = henselization w (grothendieckGroup C x W θ) →
    ∃ E : IntermediateField C Ω, F ≤ E ∧ GaloisGroupEquivCyclic w E ∧
      (∀ n : ℕ, ¬ p ∣ n → ∀ a ∈ E, ∃ b ∈ E, w b ^ n = w a) ∧
      (∀ G : Polynomial Ω, G.Monic → (∀ i, G.coeff i ∈ E ∧ w (G.coeff i) ≤ 1) → ∀ t, G.eval t = 0 →
        w ((derivative G).eval t) = 1 → ∃ c ∈ E, w (t - c) < 1) ∧
      ∀ S : Finset Ω, (↑S : Set Ω) ⊆ E → ∃ (N : ℕ) (x' : Fin r → Ω) (θ' : Ω)
        (F' : IntermediateField C Ω), IsTamelyRamified p N w C x W θ x' θ' ∧
          (F' : Set Ω) = henselization w (grothendieckGroup C x' W θ') ∧ (↑S : Set Ω) ⊆ F' ∧ F' ≤ E

section
variable {Ω : Type u} [Field Ω] {C : Subfield Ω}

theorem isAlgebraic_of_le {F E : IntermediateField C Ω} (h : F ≤ E) {z : Ω} (hz : IsAlgebraic F z) :
    IsAlgebraic E z := by
  obtain ⟨f, hf0, hfz⟩ := hz
  refine ⟨f.map (inclusion h).toRingHom, (Polynomial.map_ne_zero_iff (inclusion h).injective).2 hf0, ?_⟩
  rw [aeval_def, eval₂_map]
  have : (algebraMap E Ω).comp (inclusion h).toRingHom = algebraMap F Ω := rfl
  rw [this, ← aeval_def, hfz]

theorem exists_polynomial_eq {E : IntermediateField C Ω} {z y : Ω} (hz : IsAlgebraic E z)
    (hy : y ∈ adjoin E ({z} : Set Ω)) : ∃ q : Polynomial E, y = aeval z q := by
  have h := adjoin_simple_toSubalgebra_of_isAlgebraic hz
  have hy' : y ∈ (adjoin E ({z} : Set Ω)).toSubalgebra := hy
  rw [h, Algebra.adjoin_singleton_eq_range_aeval] at hy'
  obtain ⟨q, hq⟩ := hy'
  exact ⟨q, hq.symm⟩

theorem aeval_mem_adjoin {E F' : IntermediateField C Ω} (z : Ω) (q : Polynomial E)
    (hq : ∀ i, ((q.coeff i : E) : Ω) ∈ F') : aeval z q ∈ adjoin F' ({z} : Set Ω) := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem ((adjoin F' ({z} : Set Ω)).algebraMap_mem ⟨_, hq i⟩)
    (pow_mem (mem_adjoin_simple_self F' z) i)

end

theorem extension_of_cyclic (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (hd : DegreeCompatible p w C) (hr : ResidueFieldCompatible p w C) (hg : WildInertiaTrivial p w C) : CompletionCompatible p w C := by
  classical
  intro hp hS r s x W θ F hsh hF z hz himm hzF
  have : CharP Ω p := hS.1
  obtain ⟨E, hFE, hiso, hdiv, hres, hfin⟩ := hr hp hS r s x W θ F hsh hF
  have hzE : IsAlgebraic E z := isAlgebraic_of_le hFE hz
  by_cases hzE' : z ∈ E
  · exfalso
    obtain ⟨N, x', θ', F', hT, hF', hS', -⟩ := hfin {z} (by simpa using hzE')
    have hzF' : z ∈ F' := hS' (by simp)
    exact hzF (hd hp hS r s N x W θ x' θ' F F' hsh hT hF hF' z hzF' himm)
  obtain ⟨y, hyz, hyE, hyp⟩ : ∃ y ∈ adjoin E ({z} : Set Ω), y ∉ E ∧ (y ^ p - y ∈ E ∨ y ^ p ∈ E) := by
    by_cases hsep : ∃ y ∈ adjoin E ({z} : Set Ω), y ∉ E ∧ IsSeparable E y
    · obtain ⟨y0, hy0z, hy0E, hy0s⟩ := hsep
      set L : IntermediateField C Ω :=
        ((separableClosure E Ω) ⊓ adjoin E ({z} : Set Ω)).restrictScalars C with hL
      have hEL : E ≤ L := fun a ha => (mem_restrictScalars C).2 (mem_inf.2
        ⟨(separableClosure E Ω).algebraMap_mem ⟨a, ha⟩, (adjoin E ({z} : Set Ω)).algebraMap_mem ⟨a, ha⟩⟩)
      have hLs : ∀ a ∈ L, IsSeparable E a := fun a ha => (mem_inf.1 ((mem_restrictScalars C).1 ha)).1
      have hy0L : y0 ∈ L := (mem_restrictScalars C).2 (mem_inf.2 ⟨hy0s, hy0z⟩)
      have hne : E ≠ L := fun h => hy0E (h ▸ hy0L)
      obtain ⟨y, hyL, hyE, hyp⟩ := hg E L hiso hEL hLs hne hdiv hres
      exact ⟨y, (mem_inf.1 ((mem_restrictScalars C).1 hyL)).2, hyE, Or.inl hyp⟩
    · push Not at hsep
      have : CharP E p := (RingHom.charP_iff_charP (algebraMap E Ω) p).2 inferInstance
      have hint : IsIntegral E z := hzE.isIntegral
      obtain ⟨n, g, hgs, hg⟩ := exists_separable_of_irreducible p (minpoly.irreducible hint) hp.ne_zero
      have hroot : aeval (z ^ p ^ n) g = 0 := by
        rw [← expand_aeval, hg, minpoly.aeval]
      have hsn : IsSeparable E (z ^ p ^ n) := hgs.of_dvd (minpoly.dvd _ _ hroot)
      have hex : ∃ n, z ^ p ^ n ∈ E := ⟨n, by
        by_contra h; exact hsep _ (pow_mem (mem_adjoin_simple_self E z) _) h hsn⟩
      obtain ⟨n0, hn0, hmin⟩ : ∃ n0, z ^ p ^ n0 ∈ E ∧ ∀ m < n0, z ^ p ^ m ∉ E :=
        ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
      have hn0' : 0 < n0 := by
        rcases Nat.eq_zero_or_pos n0 with h | h
        · rw [h, pow_zero, pow_one] at hn0; exact absurd hn0 hzE'
        · exact h
      refine ⟨z ^ p ^ (n0 - 1), pow_mem (mem_adjoin_simple_self E z) _, hmin _ (by omega), Or.inr ?_⟩
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hn0']
      exact hn0
  obtain ⟨q, hq⟩ := exists_polynomial_eq hzE hyz
  have key : ∀ b ∈ E, ∃ (N : ℕ) (x' : Fin r → Ω) (θ' : Ω) (F' : IntermediateField C Ω),
      IsTamelyRamified p N w C x W θ x' θ' ∧ (F' : Set Ω) = henselization w (grothendieckGroup C x' W θ') ∧
        y ∈ adjoin F' ({z} : Set Ω) ∧ b ∈ F' ∧ F' ≤ E := by
    intro b hbE
    obtain ⟨N, x', θ', F', hT, hF', hSplitF, hF'E⟩ :=
      hfin (insert b ((Finset.range (q.natDegree + 1)).image fun i => ((q.coeff i : E) : Ω))) (by
        intro a ha
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 ha) with rfl | ha
        · exact hbE
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha; exact (q.coeff i).2)
    refine ⟨N, x', θ', F', hT, hF', ?_, hSplitF (Finset.mem_coe.2 (Finset.mem_insert_self _ _)), hF'E⟩
    rw [hq]
    refine aeval_mem_adjoin z q fun i => ?_
    by_cases hi : i < q.natDegree + 1
    · exact hSplitF (Finset.mem_coe.2 (Finset.mem_insert_of_mem
        (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩)))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      exact_mod_cast F'.zero_mem
  rcases hyp with h | h
  · obtain ⟨N, x', θ', F', hT, hF', hyF', hbF', hF'E⟩ := key _ h
    exact ⟨N, x', θ', F', hT, hF', y, hyF', fun hy => hyE (hF'E hy), Or.inl hbF'⟩
  · obtain ⟨N, x', θ', F', hT, hF', hyF', hbF', hF'E⟩ := key _ h
    exact ⟨N, x', θ', F', hT, hF', y, hyF', fun hy => hyE (hF'E hy), Or.inr hbF'⟩

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility

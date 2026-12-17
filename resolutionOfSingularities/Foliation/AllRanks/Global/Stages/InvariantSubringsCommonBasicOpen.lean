import Foliation.AllRanks.Global.Stages.LocalRingsAtPrimesInField
import Foliation.AllRanks.Global.Stages.SystemChartLocalization
import Foliation.AllRanks.Global.Stages.AdmissibleOnZ

noncomputable section

set_option linter.style.haveILetI false

universe u

namespace Foliation.AllRanks.Global.Stages.QuotientChart

open Desingularization.LogRegularModels Compat.Torification Stages Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section Orbit

variable (F0 : IntermediateField k E)

theorem fixedSubalgebra_le (T : Subalgebra k E) (G0 : Subgroup (E ≃ₐ[F0] E)) : fixedSubalgebra F0 T G0 ≤ T :=
  fun y hy => ((mem_fixedSubalgebra_iff F0 T G0 y).1 hy).1

theorem mem_fixedSubalgebra_of_fixed (T : Subalgebra k E) (G0 : Subgroup (E ≃ₐ[F0] E)) {y : E} (hy : y ∈ T)
    (hfix : ∀ σ ∈ G0, σ y = y) : y ∈ fixedSubalgebra F0 T G0 :=
  (mem_fixedSubalgebra_iff F0 T G0 y).2 ⟨hy, hfix⟩

theorem fixed_of_mem_fixedSubalgebra (T : Subalgebra k E) (G0 : Subgroup (E ≃ₐ[F0] E)) {y : E}
    (hy : y ∈ fixedSubalgebra F0 T G0) : ∀ σ ∈ G0, σ y = y :=
  ((mem_fixedSubalgebra_iff F0 T G0 y).1 hy).2

theorem mem_locAt_fixedSubalgebra_of_fixed (hF0E : Algebra.IsAlgebraic F0 E) (G0 : Subgroup (E ≃ₐ[F0] E)) {T : Subalgebra k E}
    {𝔓 : Ideal T} (h𝔓 : 𝔓.IsPrime) (hT : ∀ σ ∈ G0, ∀ y ∈ T, σ y ∈ T)
    (hP : ∀ σ ∈ G0, ∀ y ∈ T, (σ y ∈ idealSet 𝔓 ↔ y ∈ idealSet 𝔓))
    {y : E} (hy : y ∈ localizationAt T 𝔓) (hfix : ∀ σ ∈ G0, σ y = y) :
    y ∈ localizationAt (fixedSubalgebra F0 T G0) (𝔓.comap (Subalgebra.inclusion (fixedSubalgebra_le F0 T G0))) := by
  obtain ⟨a, s, hs, rfl⟩ := (InvariantIdeals.mem_localizationAt_iff_div h𝔓).1 hy
  have hsP : (s : E) ∉ idealSet 𝔓 := fun h1 => hs (FieldCriterion.mem_idealSet_iff_exists_mem_ideal.1 h1).2
  have hs0 : (s : E) ≠ 0 := InvariantIdeals.coe_ne_zero_of_not_mem hs
  set s' : E := galoisOrbitProd F0 hF0E G0 (s : E) with hs'def
  have hs'T : s' ∈ T ∧ s' ∉ idealSet 𝔓 :=
    galoisOrbitProd_induction F0 hF0E G0 (s : E) (fun z => z ∈ T ∧ z ∉ idealSet 𝔓)
      ⟨T.one_mem, CentreLocus.one_not_mem_idealSet h𝔓⟩
      (fun x z hx hz => ⟨T.mul_mem hx.1 hz.1, FieldCriterion.mul_not_mem_idealSet_of_isPrime h𝔓 hx.1 hz.1 hx.2 hz.2⟩)
      (fun σ hσ => ⟨hT σ hσ _ s.2, fun h1 => hsP ((hP σ hσ _ s.2).1 h1)⟩)
  have hs'fix : ∀ σ ∈ G0, σ s' = s' := fun σ hσ => apply_galoisOrbitProd F0 hF0E G0 (s : E) hσ
  obtain ⟨rest, he, hrest⟩ : ∃ rest, s' = (s : E) * rest ∧ rest ∈ T := by
    refine ⟨_, galoisOrbitProd_eq_mul_prod_erase F0 hF0E G0 (s : E), ?_⟩
    apply Subalgebra.prod_mem
    intro z hz
    have hz' := Finset.mem_of_mem_erase hz
    rw [Set.Finite.mem_toFinset] at hz'
    obtain ⟨σ, hσ, rfl⟩ := hz'
    exact hT σ hσ _ s.2
  have hs'0 : s' ≠ 0 := FieldCriterion.ne_zero_of_not_mem_idealSet hs'T.2
  have hr : (a : E) / s * s' = a * rest := by rw [he]; field_simp
  have hrT : (a : E) / s * s' ∈ T := by rw [hr]; exact T.mul_mem a.2 hrest
  have hrfix : ∀ σ ∈ G0, σ ((a : E) / s * s') = (a : E) / s * s' := by
    intro σ hσ
    rw [map_mul, hfix σ hσ, hs'fix σ hσ]
  let r' : fixedSubalgebra F0 T G0 := ⟨_, mem_fixedSubalgebra_of_fixed F0 T G0 hrT hrfix⟩
  let s'' : fixedSubalgebra F0 T G0 := ⟨s', mem_fixedSubalgebra_of_fixed F0 T G0 hs'T.1 hs'fix⟩
  have hcp : (𝔓.comap (Subalgebra.inclusion (fixedSubalgebra_le F0 T G0))).IsPrime := Ideal.comap_isPrime _ _
  have hs''n : s'' ∉ 𝔓.comap (Subalgebra.inclusion (fixedSubalgebra_le F0 T G0)) := by
    intro h1
    rw [Ideal.mem_comap] at h1
    exact hs'T.2 ⟨_, h1, rfl⟩
  refine (InvariantIdeals.mem_localizationAt_iff_div hcp).2 ⟨r', s'', hs''n, ?_⟩
  show (a : E) / s = (a : E) / s * s' / s'
  field_simp

end Orbit

section Loc

theorem locAt_traceIdeal_le {F0 : IntermediateField k E} {R : Subalgebra k E} {P : Ideal R} (hP : P.IsPrime)
    (T1 : Subalgebra k E) (hT1 : T1 ≤ localizationAt R P) (G : Set (E ≃ₐ[F0] E))
    (hfix : ∀ t ∈ T1, ∀ σ ∈ G, σ t = t) {z : E} (hz : z ∈ localizationAt T1 (maximalIdealComapOfLocAt P hP T1 hT1)) :
    z ∈ localizationAt R P ∧ ∀ σ ∈ G, σ z = z := by
  obtain ⟨a, b, hb, rfl⟩ := (InvariantIdeals.mem_localizationAt_iff_div (traceIdeal_isPrime P hP T1 hT1)).1 hz
  have hbN : (b : E) ∉ nonUnits (localizationAt R P) := fun h1 => hb ((mem_traceIdeal_iff P hP T1 hT1 b b.2).2 h1)
  obtain ⟨-, hbi⟩ := inv_mem_of_not_mem_nonUnits (hT1 b.2) hbN
  refine ⟨?_, fun σ hσ => ?_⟩
  · rw [div_eq_mul_inv]; exact (localizationAt R P).mul_mem (hT1 a.2) hbi
  · rw [map_div₀, hfix _ a.2 σ hσ, hfix _ b.2 σ hσ]

theorem locAt_le_locAt_traceIdeal {R : Subalgebra k E} {P : Ideal R} (hP : P.IsPrime) (T1 : Subalgebra k E)
    (hT1 : T1 ≤ localizationAt R P) (N : Subalgebra k E) (hNT : N ≤ T1) (𝔫 : Ideal N) (h𝔫 : 𝔫.IsPrime)
    (htr : ∀ y ∈ N, y ∉ idealSet 𝔫 → y ∉ nonUnits (localizationAt R P)) :
    localizationAt N 𝔫 ≤ localizationAt T1 (maximalIdealComapOfLocAt P hP T1 hT1) := by
  intro z hz
  obtain ⟨a, b, hb, rfl⟩ := (InvariantIdeals.mem_localizationAt_iff_div h𝔫).1 hz
  have hbN := htr b b.2 (fun h1 => hb (FieldCriterion.mem_idealSet_iff_exists_mem_ideal.1 h1).2)
  refine (InvariantIdeals.mem_localizationAt_iff_div (traceIdeal_isPrime P hP T1 hT1)).2 ⟨⟨a, hNT a.2⟩, ⟨b, hNT b.2⟩, ?_, rfl⟩
  intro h1
  exact hbN ((mem_traceIdeal_iff P hP T1 hT1 b (hNT b.2)).1 h1)

end Loc

section Common

theorem awayE_le_awayE_mul {U : Subalgebra k E} {f g : E} (hf : f ∈ U) (hg : g ∈ U) (hf0 : f ≠ 0) (hg0 : g ≠ 0) :
    awayE U f ≤ awayE U (f * g) := by
  refine CentreLocus.awayE_le_of_inv_mem (subalgebra_le_awayE U _) ?_
  have e : f⁻¹ = g * (f * g)⁻¹ := by field_simp
  rw [e]
  exact (awayE U (f * g)).mul_mem (subalgebra_le_awayE U _ hg) (inv_mem_awayE_self U _)

theorem exists_common_denominator_of_le_locAt {U U' : Subalgebra k E} (hU : U.FG) {q' : Ideal U'} (hq' : q'.IsPrime)
    (hle : U ≤ localizationAt U' q') : ∃ w ∈ U', w ∉ idealSet q' ∧ U ≤ awayE U' w := by
  obtain ⟨s, hs⟩ := hU
  have key : ∀ t : Finset E, (∀ x ∈ t, x ∈ localizationAt U' q') →
      ∃ w ∈ U', w ∉ idealSet q' ∧ ∀ x ∈ t, x ∈ awayE U' w := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun _ => ⟨1, U'.one_mem, CentreLocus.one_not_mem_idealSet hq', fun x hx => absurd hx (Finset.notMem_empty x)⟩
    | insert x t hxt ih =>
      intro hall
      obtain ⟨w, hw, hwq, hwt⟩ := ih (fun y hy => hall y (Finset.mem_insert_of_mem hy))
      obtain ⟨a, b, hb, hab⟩ := (InvariantIdeals.mem_localizationAt_iff_div hq').1 (hall x (Finset.mem_insert_self x t))
      have hbq : (b : E) ∉ idealSet q' := fun h1 => hb (FieldCriterion.mem_idealSet_iff_exists_mem_ideal.1 h1).2
      have hb0 : (b : E) ≠ 0 := InvariantIdeals.coe_ne_zero_of_not_mem hb
      have hw0 : w ≠ 0 := FieldCriterion.ne_zero_of_not_mem_idealSet hwq
      refine ⟨w * b, U'.mul_mem hw b.2, FieldCriterion.mul_not_mem_idealSet_of_isPrime hq' hw b.2 hwq hbq, ?_⟩
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy'
      · rw [hab]
        have e : (a : E) / b = (a * w) * (w * b)⁻¹ := by field_simp
        rw [e]
        exact (awayE U' (w * b)).mul_mem (subalgebra_le_awayE U' _ (U'.mul_mem a.2 hw))
          (inv_mem_awayE_self U' _)
      · exact QuotientChart.awayE_le_awayE_mul hw b.2 hw0 hb0 (hwt y hy')
  obtain ⟨w, hw, hwq, hwt⟩ := key s (fun x hx => hle (hs ▸ Algebra.subset_adjoin hx))
  refine ⟨w, hw, hwq, ?_⟩
  rw [← hs]
  exact Algebra.adjoin_le (fun x hx => hwt x hx)

theorem awayE_mul_le_awayE_mul {U U' : Subalgebra k E} {v0 b w0 b' : E} (hb : b ∈ U) (hv0 : v0 ∈ U) (hw0 : w0 ∈ U')
    (hb' : b' ∈ U') (hw00 : w0 ≠ 0) (hb'0 : b' ≠ 0) (hUle : U ≤ awayE U' w0) {r s : ℕ}
    (e1 : v0 = b' * w0⁻¹ ^ s) (e2 : w0 = b * v0⁻¹ ^ r) : awayE U (v0 * b) ≤ awayE U' (w0 * b') := by
  set C := awayE U' (w0 * b') with hC
  have hU'C : U' ≤ C := subalgebra_le_awayE U' _
  have hinv : (w0 * b')⁻¹ ∈ C := inv_mem_awayE_self U' _
  have hw0i : w0⁻¹ ∈ C := by
    have e : w0⁻¹ = b' * (w0 * b')⁻¹ := by field_simp
    rw [e]; exact C.mul_mem (hU'C hb') hinv
  have hb'i : b'⁻¹ ∈ C := by
    have e : b'⁻¹ = w0 * (w0 * b')⁻¹ := by field_simp
    rw [e]; exact C.mul_mem (hU'C hw0) hinv
  have hUC : U ≤ C := hUle.trans (CentreLocus.awayE_le_of_inv_mem hU'C hw0i)
  have hv0i : v0⁻¹ = b'⁻¹ * w0 ^ s := by rw [e1, mul_inv, inv_pow, inv_inv]
  have hbe : b = w0 * v0 ^ r := by
    have hv00 : v0 ≠ 0 := by
      rw [e1]; exact mul_ne_zero hb'0 (pow_ne_zero _ (inv_ne_zero hw00))
    rw [e2, mul_assoc, ← mul_pow, inv_mul_cancel₀ hv00, one_pow, mul_one]
  refine CentreLocus.awayE_le_of_inv_mem hUC ?_
  have e3 : (v0 * b)⁻¹ = (b'⁻¹ * w0 ^ s) * (w0⁻¹ * (b'⁻¹ * w0 ^ s) ^ r) := by
    rw [mul_inv, hv0i, hbe, mul_inv, ← inv_pow, hv0i]
  rw [e3]
  exact C.mul_mem (C.mul_mem hb'i (C.pow_mem (hU'C hw0) _))
    (C.mul_mem hw0i (C.pow_mem (C.mul_mem hb'i (C.pow_mem (hU'C hw0) _)) _))

theorem exists_common_basicOpen_of_locAt_eq {U U' : Subalgebra k E} (hU : U.FG) (hU' : U'.FG) {q : Ideal U} {q' : Ideal U'}
    (hq : q.IsPrime) (hq' : q'.IsPrime) (heq : localizationAt U q = localizationAt U' q') :
    ∃ v ∈ U, v ∉ idealSet q ∧ ∃ w ∈ U', w ∉ idealSet q' ∧ awayE U v = awayE U' w := by
  obtain ⟨w0, hw0, hw0q, hUle⟩ := exists_common_denominator_of_le_locAt hU hq' (heq ▸ InvariantIdeals.self_le_localizationAt U q)
  obtain ⟨v0, hv0, hv0q, hU'le⟩ := exists_common_denominator_of_le_locAt hU' hq (heq ▸ InvariantIdeals.self_le_localizationAt U' q')
  have hw00 : w0 ≠ 0 := FieldCriterion.ne_zero_of_not_mem_idealSet hw0q
  have hv00 : v0 ≠ 0 := FieldCriterion.ne_zero_of_not_mem_idealSet hv0q
  obtain ⟨b, hb, r, hbr⟩ := exists_mul_inv_pow_of_mem_awayE hv0 hv00 (hU'le hw0)
  obtain ⟨b', hb', s, hbs⟩ := exists_mul_inv_pow_of_mem_awayE hw0 hw00 (hUle hv0)

  have hw0u : w0⁻¹ ∈ localizationAt U q := by
    rw [heq]; exact InvariantIdeals.inv_mem_localizationAt_of_not_mem (⟨w0, hw0⟩ : U') (fun h1 => hw0q ⟨_, h1, rfl⟩)
  have hv0u : v0⁻¹ ∈ localizationAt U q := InvariantIdeals.inv_mem_localizationAt_of_not_mem (⟨v0, hv0⟩ : U) (fun h1 => hv0q ⟨_, h1, rfl⟩)
  have hw0u' : w0⁻¹ ∈ localizationAt U' q' := InvariantIdeals.inv_mem_localizationAt_of_not_mem (⟨w0, hw0⟩ : U') (fun h1 => hw0q ⟨_, h1, rfl⟩)
  have hv0u' : v0⁻¹ ∈ localizationAt U' q' := by
    rw [← heq]; exact hv0u
  have hbe : b = w0 * v0 ^ r := by
    rw [hbr, mul_assoc, ← mul_pow, inv_mul_cancel₀ hv00, one_pow, mul_one]
  have hb'e : b' = v0 * w0 ^ s := by
    rw [hbs, mul_assoc, ← mul_pow, inv_mul_cancel₀ hw00, one_pow, mul_one]
  have hb0 : b ≠ 0 := by rw [hbe]; exact mul_ne_zero hw00 (pow_ne_zero _ hv00)
  have hb'0 : b' ≠ 0 := by rw [hb'e]; exact mul_ne_zero hv00 (pow_ne_zero _ hw00)
  have hbq : b ∉ idealSet q := by
    intro h1
    have hN := (mem_nonUnits_locAt_iff_mem_idealSet hq hb).2 h1
    apply not_mem_nonUnits_of_inv_mem hb0 _ hN
    rw [hbe, mul_inv, ← inv_pow]
    exact (localizationAt U q).mul_mem hw0u ((localizationAt U q).pow_mem hv0u _)
  have hb'q : b' ∉ idealSet q' := by
    intro h1
    have hN := (mem_nonUnits_locAt_iff_mem_idealSet hq' hb').2 h1
    apply not_mem_nonUnits_of_inv_mem hb'0 _ hN
    rw [hb'e, mul_inv, ← inv_pow]
    exact (localizationAt U' q').mul_mem hv0u' ((localizationAt U' q').pow_mem hw0u' _)
  refine ⟨v0 * b, U.mul_mem hv0 hb, FieldCriterion.mul_not_mem_idealSet_of_isPrime hq hv0 hb hv0q hbq,
    w0 * b', U'.mul_mem hw0 hb', FieldCriterion.mul_not_mem_idealSet_of_isPrime hq' hw0 hb' hw0q hb'q, le_antisymm ?_ ?_⟩
  · exact awayE_mul_le_awayE_mul hb hv0 hw0 hb' hw00 hb'0 hUle hbs hbr
  · exact awayE_mul_le_awayE_mul hb' hw0 hv0 hb hv00 hb0 hU'le hbr hbs

end Common

end Foliation.AllRanks.Global.Stages.QuotientChart

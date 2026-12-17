import Foliation.Curves.GaloisCharts.LogCanonicalLocalizationDescent
import Foliation.Curves.GaloisCharts.SmoothLocalizationRegularJacobson
import Foliation.Curves.GaloisCharts.SaturationModuleLocalRings
import Foliation.Curves.GaloisCharts.DominatingValuationExtension

open Foliation.Statement CompleteModels

universe u

set_option linter.style.haveILetI false

namespace Foliation.Curves.GaloisCharts

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

def mulDerivationRestrictSubalgebra (S : Subalgebra k L) (c : L) (D : Derivation k L L) (hS : ∀ z ∈ S, c * D z ∈ S) :
    Derivation k S S where
  toFun z := ⟨c * D z, hS z z.2⟩
  map_add' x y := Subtype.ext (by simp [mul_add])
  map_smul' r x := Subtype.ext (by simp)
  map_one_eq_zero' := Subtype.ext (by simp)
  leibniz' a b := Subtype.ext (by simp [Derivation.leibniz]; ring)

theorem mulDerivationRestrictSubalgebra_coe (S : Subalgebra k L) (c : L) (D : Derivation k L L) (hS : ∀ z ∈ S, c * D z ∈ S)
    (z : S) : ((mulDerivationRestrictSubalgebra S c D hS z : S) : L) = c * D z := rfl

theorem mulDerivationRestrictSubalgebra_one_iterate (S : Subalgebra k L) (D : Derivation k L L) (hS : ∀ z ∈ S, 1 * D z ∈ S)
    (n : ℕ) (z : S) : (((⇑(mulDerivationRestrictSubalgebra S 1 D hS))^[n] z : S) : L) = (⇑D)^[n] (z : L) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, mulDerivationRestrictSubalgebra_coe, one_mul]

theorem maximalIdealOf_eq_maximalIdeal_and_mem_iff (O : Subalgebra k L) [IsLocalRing O] :
    maximalIdealOf k O = IsLocalRing.maximalIdeal O ∧
      ∀ x : O, x ∈ IsLocalRing.maximalIdeal O ↔ IsNonunitIn (O : Set L) (x : L) := by
  have hmem_m : ∀ x : O, x ∈ IsLocalRing.maximalIdeal O ↔ IsNonunitIn (O : Set L) (x : L) := by
    intro x
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero_and_inv_mem_subalgebra]
    simp only [IsNonunitIn, SetLike.mem_coe]; tauto
  refine ⟨?_, hmem_m⟩
  unfold maximalIdealOf
  have : {x : O | IsNonunitIn (O : Set L) (x : L)} = (IsLocalRing.maximalIdeal O : Set O) := by
    ext x; exact (hmem_m x).symm
  rw [this, Ideal.span_eq]

end

theorem saturationGeneratorOnBasicOpen : SaturationGeneratorOnBasicOpen.{u} := by
  intro k L _ _ _ _ E hfg hfr hsm δ hδ hδE hgood h h0 c hc0 hc hcgen
  classical
  have hhE : (h : L) ∈ E := h.2
  have h0L : (h : L) ≠ 0 := fun e => h0 (Subtype.ext e)
  have hE'le : E ≤ awaySubalgebra k E (h : L) := subalgebra_le_awaySubalgebra E (h : L)
  have hhi : (h : L)⁻¹ ∈ awaySubalgebra k E (h : L) := inv_mem_awaySubalgebra' E (h : L)

  have hcE' : ∀ z ∈ awaySubalgebra k E (h : L), c * δ z ∈ awaySubalgebra k E (h : L) := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | hx
      · have e : c * δ (h : L)⁻¹ = -((h : L)⁻¹ * (h : L)⁻¹) * (c * δ (h : L)) := by
          have := Derivation.leibniz_inv δ (h : L)
          rw [this, smul_eq_mul]; ring
        rw [e]
        exact Subalgebra.mul_mem _ (Subalgebra.neg_mem _ (Subalgebra.mul_mem _ hhi hhi)) (hE'le (hc _ hhE))
      · exact hE'le (hc x hx)
    | algebraMap r => simp
    | add x y _ _ hx hy => rw [map_add, mul_add]; exact Subalgebra.add_mem _ hx hy
    | mul x y hx' hy' hx hy =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        show c * (x * δ y + y * δ x) = x * (c * δ y) + y * (c * δ x) by ring]
      exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ hx' hy) (Subalgebra.mul_mem _ hy' hx)
  refine ⟨mulDerivationRestrictSubalgebra _ c δ hcE', ?_, ?_⟩
  ·
    intro η
    constructor
    · rintro ⟨c', hc'⟩
      have hc'E : ∀ a ∈ E, c' * δ a ∈ awaySubalgebra k E (h : L) := fun a ha => by
        have := hc' ⟨a, hE'le ha⟩
        rw [← show ((η ⟨a, hE'le ha⟩ : awaySubalgebra k E (h : L)) : L) = c' * δ a from this]
        exact (η ⟨a, hE'le ha⟩).2
      obtain ⟨s, hs⟩ := hfg
      have hN : ∀ t : Finset L, (↑t ⊆ (E : Set L)) → ∃ N : ℕ, ∀ x ∈ t, (h : L) ^ N * (c' * δ x) ∈ E := by
        intro t
        refine Finset.induction_on t (fun _ => ⟨0, fun x hx => absurd hx (Finset.notMem_empty x)⟩) ?_
        intro a t _ ih ht
        obtain ⟨N, hN⟩ := ih (fun x hx => ht (Finset.mem_insert_of_mem hx))
        obtain ⟨n, hn⟩ := exists_pow_mul_mem_of_mem_awaySubalgebra E hhE h0L (hc'E a (ht (Finset.mem_insert_self a t)))
        refine ⟨N + n, fun x hx => ?_⟩
        rcases Finset.mem_insert.1 hx with rfl | hx
        · rw [pow_add, mul_assoc]; exact E.mul_mem (E.pow_mem hhE N) hn
        · rw [pow_add, mul_comm ((h : L) ^ N) ((h : L) ^ n), mul_assoc]
          exact E.mul_mem (E.pow_mem hhE n) (hN x hx)
      obtain ⟨N, hN'⟩ := hN s (fun x hx => by rw [← hs]; exact Algebra.subset_adjoin hx)
      have hJ : MulDerivationMapsInto E δ ((h : L) ^ N * c') :=
        mulDerivationMapsInto_of_adjoin δ (↑s) hs (fun x hx => by rw [mul_assoc]; exact hN' x hx)
      have hb := hcgen _ hJ
      have hbE' : c' / c ∈ awaySubalgebra k E (h : L) := by
        have e : c' / c = ((h : L) * ((h : L) ^ N * c') / c) * ((h : L)⁻¹) ^ (N + 1) := by
          rw [inv_pow, pow_succ]
          field_simp
          try ring
        rw [e]
        exact Subalgebra.mul_mem _ (hE'le hb) (Subalgebra.pow_mem _ hhi _)
      refine ⟨⟨c' / c, hbE'⟩, ?_⟩
      ext a
      have := hc' a
      show ((η a : awaySubalgebra k E (h : L)) : L) = (c' / c) * (c * δ (a : L))
      rw [show ((η a : awaySubalgebra k E (h : L)) : L) = c' * δ (a : L) from this]
      field_simp
    · rintro ⟨b, rfl⟩
      refine ⟨(b : L) * c, fun a => ?_⟩
      show (b : L) * (c * δ (a : L)) = (b : L) * c * δ (a : L)
      ring
  ·
    intro p hp
    have hPmax : (p.comap (Subalgebra.inclusion hE'le)).IsMaximal := awayMaximalContractsMaximal k L E hfg (h : L) hhE h0L hE'le p hp
    set P := p.comap (Subalgebra.inclusion hE'le) with hPdef
    haveI hPp : P.IsPrime := hPmax.isPrime
    have hhP : h ∉ P := by
      intro hP
      have h1 : Subalgebra.inclusion hE'le h ∈ p := hP
      apply hp.ne_top
      rw [Ideal.eq_top_iff_one]
      have : (1 : awaySubalgebra k E (h : L)) = Subalgebra.inclusion hE'le h * ⟨(h : L)⁻¹, hhi⟩ :=
        Subtype.ext (by simp [mul_inv_cancel₀ h0L])
      rw [this]; exact Ideal.mul_mem_right _ _ h1

    let O : Subalgebra k L :=
      { carrier := localizationSet k E P
        mul_mem' := fun hx hy => mul_mem_localizationSet P hx hy
        one_mem' := mem_localizationSet_of_mem P E.one_mem
        add_mem' := fun hx hy => add_mem_localizationSet P hx hy
        zero_mem' := mem_localizationSet_of_mem P E.zero_mem
        algebraMap_mem' := fun r => mem_localizationSet_of_mem P (E.algebraMap_mem r) }
    have hOset : (O : Set L) = localizationSet k E P := rfl
    haveI : IsLocalRing O := by
      have := smoothLocalizationRegular k L E hsm P hPp O hOset
      infer_instance
    obtain ⟨hmaxO, hmem_m⟩ := maximalIdealOf_eq_maximalIdeal_and_mem_iff O
    have hEO : ∀ a ∈ E, a ∈ O := fun a ha => mem_localizationSet_of_mem P ha
    have hhiO : (h : L)⁻¹ ∈ O := inv_mem_localizationSet P hhP
    have hE'O : awaySubalgebra k E (h : L) ≤ O := by
      apply Algebra.adjoin_le
      rintro x (rfl | hx)
      · exact hhiO
      · exact hEO x hx
    have cond1 : ∀ b : awaySubalgebra k E (h : L), IsNonunitIn (O : Set L) (b : L) ↔ b ∈ p := by
      intro b
      obtain ⟨n, hn⟩ := exists_pow_mul_mem_of_mem_awaySubalgebra E hhE h0L b.2
      have hpow : (h ^ n : E) ∉ P := fun hh => hhP (hPp.mem_of_pow_mem n hh)
      have e : (b : L) = ((⟨_, hn⟩ : E) : L) / ((h ^ n : E) : L) := by
        simp only [SubmonoidClass.coe_pow]; field_simp
      rw [hOset, e, div_isNonunitIn_localizationSet_iff E P ⟨_, hn⟩ (h ^ n) hpow]
      show Subalgebra.inclusion hE'le ⟨_, hn⟩ ∈ p ↔ b ∈ p
      have e2 : Subalgebra.inclusion hE'le ⟨_, hn⟩ = Subalgebra.inclusion hE'le (h ^ n) * b :=
        Subtype.ext (by simp)
      have : Subalgebra.inclusion hE'le (h ^ n) ∉ p := hpow
      rw [e2, hp.isPrime.mul_mem_iff_mem_or_mem]
      tauto
    have cond2 : ∀ z ∈ O, ∃ b s : awaySubalgebra k E (h : L), s ∉ p ∧ z = (b : L) / (s : L) := by
      intro z hz
      obtain ⟨a, s, hs, rfl⟩ := hz
      exact ⟨Subalgebra.inclusion hE'le a, Subalgebra.inclusion hE'le s, hs, rfl⟩
    have hcO : ∀ z ∈ O, c * δ z ∈ O := fun z hz => mulDerivationMapsInto_localizationSet δ hc P hz
    have h1J : MulDerivationMapsInto E δ 1 := fun a ha => by rw [one_mul]; exact hδE a ha
    have h1O : ∀ z ∈ O, 1 * δ z ∈ O := fun z hz => mulDerivationMapsInto_localizationSet δ h1J P hz
    have cinv : c⁻¹ ∈ O := by
      have hb := hcgen 1 h1J
      have e : c⁻¹ = ((h : L) * 1 / c) * (h : L)⁻¹ := by field_simp
      rw [e]; exact O.mul_mem (hEO _ hb) hhiO
    let θO := mulDerivationRestrictSubalgebra O c δ hcO
    let δO := mulDerivationRestrictSubalgebra O 1 δ h1O
    let g : O := ⟨c⁻¹, cinv⟩
    have hδOg : δO = g • θO := by
      ext z
      show 1 * δ (z : L) = c⁻¹ * (c * δ (z : L))
      field_simp
    have hLC : LogCanonicalAt θO (maximalIdealOf k O) := by
      rw [hmaxO]
      by_cases hθm : ∃ s, θO s ∉ IsLocalRing.maximalIdeal O
      · exact Or.inl hθm
      push_neg at hθm
      right
      have hδm : ∀ z, δO z ∈ IsLocalRing.maximalIdeal O := fun z => by
        rw [hδOg, Derivation.smul_apply, smul_eq_mul]; exact Ideal.mul_mem_left _ _ (hθm z)
      have hG := hgood O ⟨P, hPmax, hOset⟩
      rcases hG with ⟨s0, hs0, hns⟩ | hG
      · exfalso; apply hns
        have := hδm ⟨s0, hs0⟩
        rw [hmem_m] at this
        rwa [mulDerivationRestrictSubalgebra_coe, one_mul] at this
      have hG' : ∀ n, ∃ z : O, z ∈ IsLocalRing.maximalIdeal O ∧
          (⇑δO)^[n] z ∉ IsLocalRing.maximalIdeal O ^ 2 := by
        intro n
        obtain ⟨z, hzO, hzn, hz2⟩ := hG n
        refine ⟨⟨z, hzO⟩, (hmem_m _).2 hzn, fun h2 => hz2 ?_⟩
        rw [hmaxO]
        exact ⟨_, h2, mulDerivationRestrictSubalgebra_one_iterate O δ h1O n ⟨z, hzO⟩⟩
      have hgU : IsUnit g := by
        by_contra hg
        have hgm : g ∈ IsLocalRing.maximalIdeal O := (IsLocalRing.mem_maximalIdeal g).2 hg
        obtain ⟨z, hz, hz2⟩ := hG' 1
        apply hz2
        rw [Function.iterate_one, hδOg, Derivation.smul_apply, smul_eq_mul, sq]
        exact Ideal.mul_mem_mul hgm (hθm z)
      intro n
      obtain ⟨z, hz, hz2⟩ := hG' n
      refine ⟨z, hz, fun h2 => hz2 ?_⟩
      have hcg := smul_derivation_iterate_sub_mem_sq θO hθm g n z hz
      rw [← hδOg] at hcg
      have := add_mem hcg (Ideal.mul_mem_left _ (g ^ n) h2)
      rwa [sub_add_cancel] at this
    have h1nu : ¬ IsNonunitIn (O : Set L) 1 := by
      simp only [IsNonunitIn, inv_one, not_or, not_not]; exact ⟨one_ne_zero, O.one_mem⟩
    exact logCanonicalDescendsFromLocalization k L (awaySubalgebra k E (h : L)) O hE'O p hp.isPrime cond1 cond2 (mulDerivationRestrictSubalgebra _ c δ hcE') θO 1
      O.one_mem h1nu (fun b => by rw [one_mul]; rfl) hLC

end Foliation.Curves.GaloisCharts

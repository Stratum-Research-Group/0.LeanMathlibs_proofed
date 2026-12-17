import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePBasis.PIndependentExtension
open scoped NNReal
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ResiduePIndependence

variable (p : ℕ) [hp : Fact p.Prime]

section
variable {k : Type*} [Field k] [CharP k p]

theorem exists_isPBasis_sum_elim_of_card_le (B : ℕ)
    (hB : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (t : κ → k), IsPIndependent p t → Fintype.card κ ≤ B)
    {ι : Type} [Fintype ι] [DecidableEq ι] (t0 : ι → k)
    (ht0 : IsPIndependent p t0) : ∃ (M : ℕ) (t : Fin M → k), IsPBasis p (Sum.elim t0 t) := by
  classical
  let P : ℕ → Prop := fun M => ∃ t : Fin M → k, IsPIndependent p (Sum.elim t0 t)
  have hP0 : P 0 := by
    refine ⟨Fin.elim0, ?_⟩
    have h := isPIndependent_comp_equiv (Equiv.sumEmpty ι (Fin 0)) ht0
    convert h using 1
    funext x
    rcases x with i | j
    · rfl
    · exact j.elim0
  obtain ⟨t, ht⟩ : P (Nat.findGreatest P B) := Nat.findGreatest_spec (Nat.zero_le _) hP0
  refine ⟨_, t, isPBasis_of_forall_eq_sum_of_isPIndependent p (fun f => (mem_span_pMonomial_iff_exists_sum p f).1 ?_) ht⟩
  by_contra hfs
  have h1 := isPIndependent_optionFamily_of_not_mem_span p ht hfs
  have h2 := isPIndependent_comp_equiv (sumFinSuccEquivOption ι _) h1
  have h3 : optionFamily f (Sum.elim t0 t) ∘ sumFinSuccEquivOption ι _ = Sum.elim t0 (Fin.cons f t) := by
    funext x
    rcases x with i | j
    · rfl
    · refine Fin.cases ?_ (fun j => ?_) j <;> simp [sumFinSuccEquivOption, optionFamily]
  rw [h3] at h2
  have hb := hB _ h2
  simp only [Fintype.card_sum, Fintype.card_fin] at hb
  exact Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self _) (by omega) ⟨_, h2⟩

theorem exists_isPBasis_of_card_le (B : ℕ)
    (hB : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (t : κ → k), IsPIndependent p t → Fintype.card κ ≤ B) :
    ∃ (M : ℕ) (t : Fin M → k), IsPBasis p t := by
  have h0 : IsPIndependent p (Fin.elim0 : Fin 0 → k) := by
    intro a ha I
    rw [Fintype.sum_unique] at ha
    simp only [pMonomial, Finset.univ_eq_empty, Finset.prod_empty, one_mul] at ha
    convert (pow_eq_zero_iff hp.out.ne_zero).mp ha
  obtain ⟨M, t, ht⟩ := exists_isPBasis_sum_elim_of_card_le p B hB _ h0
  refine ⟨M, t, ?_⟩
  have := isPBasis_comp_equiv_symm p (Equiv.emptySum (Fin 0) (Fin M)) ht
  convert this using 1
  funext i
  rfl

end

theorem ne_zero_of_isPIndependent {R : Type*} [CommRing R] [Nontrivial R] {ι : Type} [Fintype ι] [DecidableEq ι]
    {t : ι → R} (ht : IsPIndependent p t) (i : ι) : t i ≠ 0 := by
  classical
  intro h0
  let I0 : ι → Fin p := Pi.single i 1
  have hm : pMonomial p t I0 = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [I0, h0, hp.out.ne_one]
  have := ht (fun I => if I = I0 then 1 else 0) (by
    simp only [ite_pow, one_pow, zero_pow hp.out.ne_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, hm]) I0
  simp at this

section
variable {K : Type*} [Field K] (v : Valuation K ℝ≥0)

theorem residue_eq_zero_iff (a : v.valuationSubring) :
    residue v.valuationSubring a = 0 ↔ v (a : K) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring v).lt_one_iff_lt_one]

theorem coe_sum_pMonomial_mul_pow {ι : Type} [Fintype ι] [DecidableEq ι] (U : ι → v.valuationSubring)
    (A : (ι → Fin p) → v.valuationSubring) :
    ((∑ I, pMonomial p U I * A I ^ p : v.valuationSubring) : K) =
      ∑ I, pMonomial p (fun i => (U i : K)) I * (A I : K) ^ p := by
  have := map_sum (algebraMap v.valuationSubring K) (fun I => pMonomial p U I * A I ^ p) Finset.univ
  simp only [map_mul, map_pow, map_pMonomial] at this
  exact this

theorem valuation_lt_one_of_sum_pMonomial_lt_one {ι : Type} [Fintype ι] [DecidableEq ι] (U : ι → v.valuationSubring)
    (h : IsPIndependent p (fun i => residue v.valuationSubring (U i))) :
    ∀ a : (ι → Fin p) → K, (∀ I, v (a I) ≤ 1) →
      v (∑ I, pMonomial p (fun i => (U i : K)) I * a I ^ p) < 1 → ∀ I, v (a I) < 1 := by
  intro a ha hs I
  let A : (ι → Fin p) → v.valuationSubring := fun I => ⟨a I, ha I⟩
  have h0 : residue v.valuationSubring (∑ I, pMonomial p U I * A I ^ p) = 0 := by
    rw [residue_eq_zero_iff, coe_sum_pMonomial_mul_pow]; exact hs
  rw [map_sum] at h0
  simp only [map_mul, map_pow, map_pMonomial] at h0
  have := h (fun I => residue _ (A I)) h0 I
  rwa [residue_eq_zero_iff] at this

theorem exists_valuation_sub_sum_pMonomial_lt_one_of_span {ι : Type} [Fintype ι] [DecidableEq ι] (U : ι → v.valuationSubring)
    (h : ∀ f : ResidueField v.valuationSubring, ∃ c : (ι → Fin p) → ResidueField v.valuationSubring,
      f = ∑ I, pMonomial p (fun i => residue v.valuationSubring (U i)) I * c I ^ p) :
    ∀ g : K, v g ≤ 1 → ∃ a : (ι → Fin p) → K, (∀ I, v (a I) ≤ 1) ∧
      v (g - ∑ I, pMonomial p (fun i => (U i : K)) I * a I ^ p) < 1 := by
  intro g hg
  obtain ⟨c, hc⟩ := h (residue _ ⟨g, hg⟩)
  choose A hA using fun I => residue_surjective (R := v.valuationSubring) (c I)
  refine ⟨fun I => (A I : K), fun I => (A I).2, ?_⟩
  have h0 : residue v.valuationSubring (⟨g, hg⟩ - ∑ I, pMonomial p U I * A I ^ p) = 0 := by
    rw [map_sub, map_sum, hc]
    simp only [map_mul, map_pow, map_pMonomial, hA]
    exact sub_self _
  rw [residue_eq_zero_iff] at h0
  have e : ((⟨g, hg⟩ - ∑ I, pMonomial p U I * A I ^ p : v.valuationSubring) : K) =
      g - ∑ I, pMonomial p (fun i => (U i : K)) I * (A I : K) ^ p := by
    rw [← coe_sum_pMonomial_mul_pow]; rfl
  rwa [e] at h0

end

section
variable {K : Type*} [Field K] [CharP K p] (v : Valuation K ℝ≥0)

theorem charP_residueField : CharP (ResidueField v.valuationSubring) p := by
  rw [CharP.charP_iff_prime_eq_zero hp.out]
  have : (p : v.valuationSubring) = 0 := Subtype.ext (by simp)
  rw [← map_natCast (residue v.valuationSubring), this, map_zero]

theorem valuation_eq_one_of_residue_ne_zero {U : v.valuationSubring} (h : residue v.valuationSubring U ≠ 0) : v (U : K) = 1 :=
  le_antisymm U.2 (not_lt.1 fun hlt => h ((residue_eq_zero_iff v U).2 hlt))

theorem residueField_card_le_finrank (hf : Module.Finite (frobeniusFieldRange p K) K) :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ResidueField v.valuationSubring), IsPIndependent p t →
      Fintype.card ι ≤ Module.finrank (frobeniusFieldRange p K) K := by
  intro ι _ _ t ht
  choose U hU using fun i => residue_surjective (R := v.valuationSubring) (t i)
  have htU : (fun i => residue v.valuationSubring (U i)) = t := funext hU
  have hU1 : ∀ i, v (U i : K) = 1 := fun i =>
    valuation_eq_one_of_residue_ne_zero v (by rw [hU i]; exact ne_zero_of_isPIndependent p ht i)
  have h3 := valuation_lt_one_of_sum_pMonomial_lt_one p v U (by rw [htU]; exact ht)
  have hind := isPIndependent_sum_elim_of_residue_of_value p v (fun i => (U i : K)) (Fin.elim0 : Fin 0 → K) hU1 h3 (fun i => i.elim0)
    (fun a z _ => funext fun i => i.elim0)
  have := card_le_finrank_of_isPIndependent p hf hind
  simpa using this

theorem exists_isResiduePBasis (hf : Module.Finite (frobeniusFieldRange p K) K) :
    ∃ (a : ℕ) (U : Fin a → v.valuationSubring), IsPBasis p (fun i => residue v.valuationSubring (U i)) ∧
      Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IsResiduePBasis p v (fun i => (U i : K)) := by
  haveI := charP_residueField p v
  obtain ⟨a, t, ht⟩ := exists_isPBasis_of_card_le p _ (residueField_card_le_finrank p v hf)
  choose U hU using fun i => residue_surjective (R := v.valuationSubring) (t i)
  have htU : (fun i => residue v.valuationSubring (U i)) = t := funext hU
  have hind : IsPIndependent p (fun i => residue v.valuationSubring (U i)) := by
    rw [htU]; exact isPIndependent_of_isPBasis p ht
  refine ⟨a, U, by rw [htU]; exact ht, fun i => valuation_eq_one_of_residue_ne_zero v (ne_zero_of_isPIndependent p hind i), ?_, ?_⟩
  · exact exists_valuation_sub_sum_pMonomial_lt_one_of_span p v U (fun f => by
      obtain ⟨c, hc, -⟩ := ht f
      exact ⟨c, by rw [htU]; exact hc⟩)
  · exact valuation_lt_one_of_sum_pMonomial_lt_one p v U hind

end

section
variable {K : Type*} [Field K] (v : Valuation K ℝ≥0) {κ : Type*} [Field κ] [Algebra κ K]

theorem algebraMap_mem_valuationSubring (hv : ∀ c : κ, c ≠ 0 → v (algebraMap κ K c) = 1) (c : κ) :
    algebraMap κ K c ∈ v.valuationSubring := by
  show v (algebraMap κ K c) ≤ 1
  by_cases hc : c = 0
  · simp [hc]
  · exact (hv c hc).le

def toValuationSubringOfTrivial (hv : ∀ c : κ, c ≠ 0 → v (algebraMap κ K c) = 1) : κ →+* v.valuationSubring where
  toFun c := ⟨algebraMap κ K c, algebraMap_mem_valuationSubring v hv c⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a b)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis

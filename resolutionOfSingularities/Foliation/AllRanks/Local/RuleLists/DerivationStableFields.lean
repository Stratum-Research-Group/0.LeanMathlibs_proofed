import Foliation.AllRanks.Local.RuleLists.GradedTowerCharts
import Foliation.CodimOne.CurvesInputs.EvaluationOfLogDerivation

universe u

namespace Foliation.AllRanks.Local.RuleLists.FrameDerivation

open Curves.LocalToGlobal

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def derivationStableSubfield (θ : Derivation k E E) (F : IntermediateField k E) : IntermediateField k E where
  carrier := {a | a ∈ F ∧ θ a ∈ F}
  mul_mem' := by
    rintro a b ⟨ha, hda⟩ ⟨hb, hdb⟩
    refine ⟨F.mul_mem ha hb, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact F.add_mem (F.mul_mem ha hdb) (F.mul_mem hb hda)
  add_mem' := by
    rintro a b ⟨ha, hda⟩ ⟨hb, hdb⟩
    exact ⟨F.add_mem ha hb, by rw [map_add]; exact F.add_mem hda hdb⟩
  algebraMap_mem' := by
    intro c
    exact ⟨F.algebraMap_mem c, by rw [Derivation.map_algebraMap]; exact F.zero_mem⟩
  inv_mem' := by
    rintro a ⟨ha, hda⟩
    refine ⟨F.inv_mem ha, ?_⟩
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact F.mul_mem (F.neg_mem (pow_mem (F.inv_mem ha) 2)) hda

theorem derivation_mapsTo_intermediateFieldAdjoin (θ : Derivation k E E) {s : Set E}
    (hs : ∀ x ∈ s, θ x ∈ IntermediateField.adjoin k s) :
    ∀ a ∈ IntermediateField.adjoin k s, θ a ∈ IntermediateField.adjoin k s := by
  have hle : IntermediateField.adjoin k s ≤ derivationStableSubfield θ (IntermediateField.adjoin k s) := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    exact ⟨IntermediateField.subset_adjoin k s hx, hs x hx⟩
  intro a ha
  exact (hle ha).2

def derivationStableSubalgebra (θ : Derivation k E E) (H : Subalgebra k E) : Subalgebra k E where
  carrier := {a | a ∈ H ∧ θ a ∈ H}
  mul_mem' := by
    rintro a b ⟨ha, hda⟩ ⟨hb, hdb⟩
    refine ⟨H.mul_mem ha hb, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact H.add_mem (H.mul_mem ha hdb) (H.mul_mem hb hda)
  add_mem' := by
    rintro a b ⟨ha, hda⟩ ⟨hb, hdb⟩
    exact ⟨H.add_mem ha hb, by rw [map_add]; exact H.add_mem hda hdb⟩
  algebraMap_mem' := by
    intro c
    exact ⟨H.algebraMap_mem c, by rw [Derivation.map_algebraMap]; exact H.zero_mem⟩

theorem derivation_mapsTo_algebraAdjoin (θ : Derivation k E E) {s : Set E} (hs : ∀ x ∈ s, θ x ∈ Algebra.adjoin k s) :
    ∀ a ∈ Algebra.adjoin k s, θ a ∈ Algebra.adjoin k s := by
  have hle : Algebra.adjoin k s ≤ derivationStableSubalgebra θ (Algebra.adjoin k s) := by
    rw [Algebra.adjoin_le_iff]
    intro x hx
    exact ⟨Algebra.subset_adjoin hx, hs x hx⟩
  intro a ha
  exact (hle ha).2

theorem derivation_mapsTo_localizationAt (θ : Derivation k E E) (H : Subalgebra k E) (P : Set E)
    (hH : ∀ a ∈ H, θ a ∈ H) (hP : ∀ b ∈ H, b ∉ P → b * b ∉ P) :
    ∀ a ∈ localizationAt H P, θ a ∈ localizationAt H P := by
  unfold localizationAt
  apply derivation_mapsTo_algebraAdjoin
  rintro _ ⟨a, ha, b, hb, hbP, rfl⟩
  by_cases hb0 : b = 0
  · subst hb0
    rw [div_zero, map_zero]; exact Subalgebra.zero_mem _
  have hq : θ (a / b) = (θ a * b - a * θ b) / (b * b) := by
    rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [hq]
  apply Algebra.subset_adjoin
  exact ⟨θ a * b - a * θ b, H.sub_mem (H.mul_mem (hH a ha) hb) (H.mul_mem ha (hH b hb)), b * b, H.mul_mem hb hb,
    hP b hb hbP, rfl⟩

theorem derivation_mem_of_isIntegral [CharZero k] (θ : Derivation k E E) {F L : IntermediateField k E} (hFL : F ≤ L)
    (hθF : ∀ a ∈ F, θ a ∈ F) {a : E} (haL : a ∈ L) (ha : IsIntegral F a) : θ a ∈ L := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  set P := minpoly F a with hP
  set Q : Polynomial E := P.map (algebraMap F E) with hQ
  have hQ0 : Q.eval a = 0 := by rw [hQ, Polynomial.eval_map_algebraMap, hP, minpoly.aeval]
  have hQd : Q.derivative.eval a ≠ 0 := by
    rw [hQ, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
    exact (minpoly.irreducible ha).separable.aeval_derivative_ne_zero (minpoly.aeval F _)
  have hcF : ∀ i, Q.coeff i ∈ F := by
    intro i; rw [hQ, Polynomial.coeff_map]; exact (P.coeff i).2
  set N := Q.natDegree + 1 with hN
  have hsum : Q.eval a = ∑ i ∈ Finset.range N, Q.coeff i * a ^ i :=
    Polynomial.eval_eq_sum_range' (by omega) a
  have hder : Q.derivative.eval a = ∑ i ∈ Finset.range N, Q.coeff i * (i : E) * a ^ (i - 1) := by
    rw [Polynomial.derivative_eval, Polynomial.sum_over_range' _ (by simp) N (by omega)]
  have hθ : θ (Q.eval a) = (∑ i ∈ Finset.range N, θ (Q.coeff i) * a ^ i) + Q.derivative.eval a * θ a := by
    rw [hsum, map_sum, hder, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul, smul_eq_mul]
    ring
  rw [hQ0, map_zero] at hθ
  have hθa : θ a = -(∑ i ∈ Finset.range N, θ (Q.coeff i) * a ^ i) / Q.derivative.eval a := by
    rw [eq_div_iff hQd]
    linear_combination -hθ
  rw [hθa]
  have hdL : Q.derivative.eval a ∈ L := by
    rw [hder]
    exact L.sum_mem fun i _ => L.mul_mem (L.mul_mem (hFL (hcF i)) (L.natCast_mem i)) (pow_mem haL _)
  exact L.div_mem (L.neg_mem (L.sum_mem fun i _ => L.mul_mem (hFL (hθF _ (hcF i))) (pow_mem haL _))) hdL

theorem derivation_finsetSum_apply {A M : Type*} [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M] [Module k M]
    {ι : Type*} (s : Finset ι) (f : ι → Derivation k A M) (a : A) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

section Fun
variable {F : Type u} [Field F] [Algebra k F]

theorem leibnizMap_eq_zero_of_isIntegral [CharZero k] (L F0 : IntermediateField k F) (hF0L : F0 ≤ L) (Δ : F → F)
    (hadd : ∀ a ∈ L, ∀ b ∈ L, Δ (a + b) = Δ a + Δ b) (hmul : ∀ a ∈ L, ∀ b ∈ L, Δ (a * b) = a * Δ b + b * Δ a)
    (hF0 : ∀ c ∈ F0, Δ c = 0) {a : F} (haL : a ∈ L) (ha : IsIntegral F0 a) : Δ a = 0 := by
  haveI : CharZero F0 := charZero_of_injective_algebraMap (algebraMap k F0).injective
  have hpow : ∀ n : ℕ, Δ (a ^ n) = n * a ^ (n - 1) * Δ a := by
    intro n
    induction n with
    | zero =>
      have h1 := hmul 1 L.one_mem 1 L.one_mem
      rw [mul_one, one_mul] at h1
      have : Δ 1 = 0 := by linear_combination -h1
      simp [this]
    | succ n ih =>
      rw [pow_succ, hmul _ (pow_mem haL n) _ haL, ih]
      rcases n with _ | n
      · simp
      · rw [show n + 1 + 1 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega]
        push_cast; ring
  set P := minpoly F0 a with hP
  set Q : Polynomial F := P.map (algebraMap F0 F) with hQ
  have hQ0 : Q.eval a = 0 := by rw [hQ, Polynomial.eval_map_algebraMap, hP, minpoly.aeval]
  have hQd : Q.derivative.eval a ≠ 0 := by
    rw [hQ, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
    exact (minpoly.irreducible ha).separable.aeval_derivative_ne_zero (minpoly.aeval F0 _)
  have hcF : ∀ i, Q.coeff i ∈ F0 := by
    intro i; rw [hQ, Polynomial.coeff_map]; exact (P.coeff i).2
  set N := Q.natDegree + 1 with hN
  have hsum : Q.eval a = ∑ i ∈ Finset.range N, Q.coeff i * a ^ i :=
    Polynomial.eval_eq_sum_range' (by omega) a
  have hder : Q.derivative.eval a = ∑ i ∈ Finset.range N, Q.coeff i * (i : F) * a ^ (i - 1) := by
    rw [Polynomial.derivative_eval, Polynomial.sum_over_range' _ (by simp) N (by omega)]
  have hsumL : ∀ s : Finset ℕ, ∀ f : ℕ → F, (∀ i ∈ s, f i ∈ L) → Δ (∑ i ∈ s, f i) = ∑ i ∈ s, Δ (f i) := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty =>
      have h0 := hadd 0 L.zero_mem 0 L.zero_mem
      rw [add_zero] at h0
      simp only [Finset.sum_empty]
      linear_combination -h0
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        hadd _ (hf i (Finset.mem_insert_self _ _)) _ (L.sum_mem fun j hj => hf j (Finset.mem_insert_of_mem hj)),
        ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]
  have hmemL : ∀ i ∈ Finset.range N, Q.coeff i * a ^ i ∈ L := fun i _ => L.mul_mem (hF0L (hcF i)) (pow_mem haL i)
  have hΔ : Δ (Q.eval a) = Q.derivative.eval a * Δ a := by
    rw [hsum, hsumL _ _ hmemL, hder, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hmul _ (hF0L (hcF i)) _ (pow_mem haL i), hF0 _ (hcF i), mul_zero, add_zero, hpow]
    ring
  have hz : Δ (Q.eval a) = 0 := by
    rw [hQ0]
    have h0 := hadd 0 L.zero_mem 0 L.zero_mem
    rw [add_zero] at h0
    linear_combination -h0
  rw [hΔ] at hz
  exact (mul_eq_zero.1 hz).resolve_left hQd

def leibnizMapZeroField (L : IntermediateField k F) (Δ : F → F) (hadd : ∀ a ∈ L, ∀ b ∈ L, Δ (a + b) = Δ a + Δ b)
    (hmul : ∀ a ∈ L, ∀ b ∈ L, Δ (a * b) = a * Δ b + b * Δ a) (halg : ∀ c : k, Δ (algebraMap k F c) = 0) :
    IntermediateField k F where
  carrier := {a | a ∈ L ∧ Δ a = 0}
  mul_mem' := by
    rintro a b ⟨ha, h1⟩ ⟨hb, h2⟩
    exact ⟨L.mul_mem ha hb, by rw [hmul a ha b hb, h1, h2]; ring⟩
  add_mem' := by
    rintro a b ⟨ha, h1⟩ ⟨hb, h2⟩
    exact ⟨L.add_mem ha hb, by rw [hadd a ha b hb, h1, h2, add_zero]⟩
  algebraMap_mem' := fun c => ⟨L.algebraMap_mem c, halg c⟩
  inv_mem' := by
    rintro a ⟨ha, h1⟩
    refine ⟨L.inv_mem ha, ?_⟩
    by_cases h0 : a = 0
    · rw [h0, inv_zero]
      have := halg 0
      rwa [map_zero] at this
    · have hm := hmul a ha a⁻¹ (L.inv_mem ha)
      rw [mul_inv_cancel₀ h0, h1, mul_zero, add_zero] at hm
      have h1' : Δ 1 = 0 := by have := halg 1; rwa [map_one] at this
      rw [h1'] at hm
      exact ((mul_eq_zero.1 hm.symm).resolve_left h0)

end Fun

end Foliation.AllRanks.Local.RuleLists.FrameDerivation

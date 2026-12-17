import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.SubstitutionNormalForm
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ExpansionDerivation

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {R : Type u} [CommRing R] {n p : ℕ} {i : Fin n}

lemma mod_eq_of_dvd_sub {a a' K : ℕ} (ha : a < p) (ha' : a' < p) (hle : a ≤ p * K + a')
    (h : p ∣ p * K + a' - a) : a = a' := by
  obtain ⟨q, hq⟩ := h
  have e : a + p * q = a' + p * K := by omega
  have := congrArg (· % p) e
  simp only [Nat.add_mul_mod_self_left] at this
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at this

lemma coeff_expand_mul (hp : 1 ≤ p) (G : MvPowerSeries (Fin n) R) (K : Fin n →₀ ℕ) {a a' : ℕ}
    (ha : a < p) (ha' : a' < p) :
    coeff (structureIdeal p i K + Finsupp.single i a') (subst (witness p i) G * X i ^ a) =
      if a = a' then coeff K G else 0 := by
  classical
  rw [X_pow_eq, coeff_mul_monomial, mul_one]
  split_ifs with h1 h2 h2
  · subst h2
    rw [add_tsub_cancel_right, coeff_subst_expand hp]
  · apply coeff_subst_expand_of_ne hp
    intro J hJ
    apply h2
    have hle : a ≤ p * K i + a' := by
      have := (Finsupp.single_le_iff).1 h1
      simpa [Finsupp.add_apply, exponentMap_apply_index hp] using this
    have hd : p ∣ p * K i + a' - a := by
      have := congrArg (fun L => L i) hJ
      simp only [Finsupp.tsub_apply, Finsupp.add_apply, exponentMap_apply_index hp,
        Finsupp.single_eq_same] at this
      rw [← this]
      exact dvd_mul_right _ _
    exact mod_eq_of_dvd_sub ha ha' hle hd
  · exfalso
    apply h1
    subst h2
    exact le_add_self
  · rfl

lemma exists_decomposition (hp : 1 ≤ p) (L : Fin n →₀ ℕ) :
    ∃ K : Fin n →₀ ℕ, structureIdeal p i K + Finsupp.single i (L i % p) = L := by
  classical
  have hle : Finsupp.single i (L i % p) ≤ L := Finsupp.single_le_iff.2 (Nat.mod_le _ _)
  obtain ⟨K, hK⟩ := exists_exponentMap (i := i) hp (L - Finsupp.single i (L i % p)) (by
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
    exact Nat.dvd_sub_mod _)
  exact ⟨K, by rw [hK, tsub_add_cancel_of_le hle]⟩

lemma coeff_sum_expand (hp : 1 ≤ p) (G : Fin p → MvPowerSeries (Fin n) R) (K : Fin n →₀ ℕ) (a0 : Fin p) :
    coeff (structureIdeal p i K + Finsupp.single i (a0 : ℕ)) (∑ a, subst (witness p i) (G a) * X i ^ (a : ℕ)) =
      coeff K (G a0) := by
  classical
  rw [map_sum]
  simp_rw [coeff_expand_mul hp _ K (Fin.isLt _) a0.isLt, Fin.val_inj]
  rw [Finset.sum_ite_eq' Finset.univ a0, if_pos (Finset.mem_univ _)]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n p : ℕ} [Fact p.Prime] [CharP P p]

lemma subst_expand_of_constantCoeff_zero {i : Fin n} {c0 : Fin n → MvPowerSeries (Fin n) P} (hc0 : ∀ m, constantCoeff (c0 m) = 0) (G : MvPowerSeries (Fin n) P) :
    subst (fun l => subst (witness (R := P) p i) (c0 l)) G = subst (witness (R := P) p i) (subst c0 G) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  rw [subst_comp_subst_apply (hasSubst_zero hc0) (hasSubst_expand (R := P) hp)]

lemma subst_inv_comp_subst {c0 d : Fin n → MvPowerSeries (Fin n) P} (hc0 : ∀ m, constantCoeff (c0 m) = 0) (hd : ∀ m, constantCoeff (d m) = 0)
    (hcd : ∀ m, subst c0 (d m) = X m) (G : MvPowerSeries (Fin n) P) :
    subst c0 (subst d G) = G := by
  rw [subst_comp_subst_apply (hasSubst_zero hd) (hasSubst_zero hc0)]
  simp_rw [hcd]
  rw [subst_self]
  rfl

lemma isIntegral_expand {i : Fin n} (m : Fin n) : IntegralityCondition (witness (R := P) p i m) := by
  simp only [witness]
  split_ifs
  · exact isIntegral_pow (isIntegral_X m) p
  · exact isIntegral_X m

theorem expand_eq_sum_decomposition (i : Fin n) {c0 d : Fin n → MvPowerSeries (Fin n) P}
    (hc0 : ∀ m, IntegralityCondition (c0 m) ∧ constantCoeff (c0 m) = 0)
    (hd : ∀ m, IntegralityCondition (d m) ∧ constantCoeff (d m) = 0)
    (hdc : ∀ m, subst d (c0 m) = X m) (hcd : ∀ m, subst c0 (d m) = X m)
    (f : MvPowerSeries (Fin n) P) (hf : IsBounded f) :
    ∃ A : Fin p → MvPowerSeries (Fin n) P, (∀ a, IsBounded (A a)) ∧
      f = ∑ a, subst (fun l => subst (witness p i) (c0 l)) (A a) * X i ^ (a : ℕ) := by
  classical
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have h0c0 : ∀ m, constantCoeff (c0 m) = 0 := fun m => (hc0 m).2
  have h0d : ∀ m, constantCoeff (d m) = 0 := fun m => (hd m).2
  obtain ⟨C, hC⟩ := hf
  let B : Fin p → MvPowerSeries (Fin n) P :=
    fun a K => coeff (structureIdeal p i K + Finsupp.single i (a : ℕ)) f
  have hB : ∀ a K, coeff K (B a) = coeff (structureIdeal p i K + Finsupp.single i (a : ℕ)) f :=
    fun _ _ => rfl
  refine ⟨fun a => subst d (B a), fun a => hasBoundedCoeffs_subst hd ⟨C, fun K => by rw [hB]; exact hC _⟩, ?_⟩
  simp_rw [subst_expand_of_constantCoeff_zero h0c0, subst_inv_comp_subst h0c0 h0d hcd]
  ext L
  obtain ⟨K, hK⟩ := exists_decomposition (i := i) hp L
  have key := coeff_sum_expand (i := i) hp B K ⟨L i % p, Nat.mod_lt _ (by omega)⟩
  simp only [hB, hK] at key
  exact key.symm

theorem isRadical_expand (i : Fin n) {c0 d : Fin n → MvPowerSeries (Fin n) P}
    (hc0 : ∀ m, IntegralityCondition (c0 m) ∧ constantCoeff (c0 m) = 0)
    (hd : ∀ m, IntegralityCondition (d m) ∧ constantCoeff (d m) = 0)
    (hdc : ∀ m, subst d (c0 m) = X m) (hcd : ∀ m, subst c0 (d m) = X m) :
    Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IsRadical p (fun l => subst (witness (R := P) p i) (c0 l)) := by
  classical
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have h0c0 : ∀ m, constantCoeff (c0 m) = 0 := fun m => (hc0 m).2
  have h0d : ∀ m, constantCoeff (d m) = 0 := fun m => (hd m).2
  have hdI : ∀ m, IntegralityCondition (d m) := fun m => (hd m).1
  refine ⟨⟨fun m => ⟨isIntegral_subst (constantCoeff_expand hp) isIntegral_expand (hc0 m).1,
    constantCoeff_subst_eq_zero (hasSubst_expand hp) (constantCoeff_expand hp) (hc0 m).2⟩, fun g _ I => ?_⟩,
    ⟨1, fun f hf => ?_⟩, ⟨p, fun a => X i ^ (a : ℕ), fun a => isIntegral_pow (isIntegral_X i) _,
    fun f hf => expand_eq_sum_decomposition i hc0 hd hdc hcd f hf, fun A hA a => ?_⟩⟩
  · obtain ⟨J, hJ⟩ := exists_coeff_subst_ge h0d hdI (subst c0 g) I
    rw [subst_inv_comp_subst h0d h0c0 hdc] at hJ
    refine ⟨structureIdeal p i J, ?_⟩
    rw [subst_expand_of_constantCoeff_zero h0c0, coeff_subst_expand hp]
    exact hJ
  · rw [pow_one]
    let H : MvPowerSeries (Fin n) P := fun K => coeff (structureIdeal p i K) (f ^ p)
    have hHc : ∀ K, coeff K H = coeff (structureIdeal p i K) (f ^ p) := fun _ => rfl
    have hH : f ^ p = subst (witness p i) H := by
      ext L
      by_cases hL : p ∣ L i
      · obtain ⟨K, rfl⟩ := exists_exponentMap hp L hL
        rw [coeff_subst_expand hp, hHc]
      · rw [coeff_subst_expand_of_ne hp _ _ (exponentMap_ne_of_not_dvd hp L hL),
          coeff_pow_of_not_dvd p f hL]
    have hfI : IntegralityCondition (f ^ p) := isIntegral_pow (f := f) hf p
    refine ⟨subst d H, isIntegral_subst h0d hdI (fun K => by rw [hHc]; exact hfI _), ?_⟩
    rw [subst_expand_of_constantCoeff_zero h0c0, subst_inv_comp_subst h0c0 h0d hcd]
    exact hH
  · have hS : ∀ K (a0 : Fin p), coeff (structureIdeal p i K + Finsupp.single i (a0 : ℕ))
        (∑ a', subst (fun l => subst (witness (R := P) p i) (c0 l)) (A a') * X i ^ (a' : ℕ)) =
          coeff K (subst c0 (A a0)) := by
      intro K a0
      simp_rw [subst_expand_of_constantCoeff_zero h0c0]
      exact coeff_sum_expand hp (fun a => subst c0 (A a)) K a0
    have hb : ∀ a, IsBounded (subst c0 (A a)) := fun a => hasBoundedCoeffs_subst hc0 (hA a)
    have hSb : IsBounded (∑ a', subst (fun l => subst (witness (R := P) p i) (c0 l)) (A a') *
        X i ^ (a' : ℕ)) := by
      refine hasBoundedCoeffs_of_le (C := ∑ a, supNorm (subst c0 (A a))) fun L => ?_
      obtain ⟨K, hK⟩ := exists_decomposition (i := i) hp L
      have := hS K ⟨L i % p, Nat.mod_lt _ (by omega)⟩
      simp only [hK] at this
      rw [this]
      refine (norm_coeff_le_supNorm (hb _) K).trans ?_
      exact Finset.single_le_sum (f := fun a => supNorm (subst c0 (A a)))
        (fun a _ => (norm_nonneg _).trans (norm_coeff_le_supNorm (hb a) 0)) (Finset.mem_univ _)
    refine supNorm_le ((norm_nonneg _).trans (norm_coeff_le_supNorm hSb 0)) fun I => ?_
    obtain ⟨J, hJ⟩ := exists_coeff_subst_ge h0d hdI (subst c0 (A a)) I
    rw [subst_inv_comp_subst h0d h0c0 hdc] at hJ
    refine hJ.trans ?_
    rw [← hS J a]
    exact norm_coeff_le_supNorm hSb _

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ExpansionDerivation

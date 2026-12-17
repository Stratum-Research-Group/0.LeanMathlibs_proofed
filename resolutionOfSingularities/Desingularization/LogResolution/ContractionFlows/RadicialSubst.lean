import Desingularization.LogResolution.ContractionFlows.PowNormalForm
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution

open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {R : Type u} [CommRing R] {n p : ℕ} {i : Fin n}

lemma eq_of_lt_of_dvd_mul_add_sub {a a' K : ℕ} (ha : a < p) (ha' : a' < p) (hle : a ≤ p * K + a')
    (h : p ∣ p * K + a' - a) : a = a' := by
  obtain ⟨q, hq⟩ := h
  have e : a + p * q = a' + p * K := by omega
  have := congrArg (· % p) e
  simp only [Nat.add_mul_mod_self_left] at this
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at this

lemma coeff_subst_substPowVar_mul_X_pow (hp : 1 ≤ p) (G : MvPowerSeries (Fin n) R) (K : Fin n →₀ ℕ) {a a' : ℕ}
    (ha : a < p) (ha' : a' < p) :
    coeff (substPowVarExponent p i K + Finsupp.single i a') (subst (substPowVar p i) G * X i ^ a) =
      if a = a' then coeff K G else 0 := by
  classical
  rw [X_pow_eq, coeff_mul_monomial, mul_one]
  split_ifs with h1 h2 h2
  · subst h2; rw [add_tsub_cancel_right, coeff_substPowVarExponent_subst_substPowVar hp]
  · apply coeff_subst_substPowVar_eq_zero_of_ne hp
    intro J hJ
    apply h2
    have hle : a ≤ p * K i + a' := by
      have := (Finsupp.single_le_iff).1 h1
      simpa [Finsupp.add_apply, substPowVarExponent_apply_self hp] using this
    have hd : p ∣ p * K i + a' - a := by
      have := congrArg (fun L => L i) hJ
      simp only [Finsupp.tsub_apply, Finsupp.add_apply, substPowVarExponent_apply_self hp, Finsupp.single_eq_same] at this
      rw [← this]; exact dvd_mul_right _ _
    exact eq_of_lt_of_dvd_mul_add_sub ha ha' hle hd
  · exfalso; apply h1; subst h2; exact le_add_self
  · rfl

lemma exists_substPowVarExponent_add_single_mod_eq (hp : 1 ≤ p) (L : Fin n →₀ ℕ) :
    ∃ K : Fin n →₀ ℕ, substPowVarExponent p i K + Finsupp.single i (L i % p) = L := by
  classical
  have hle : Finsupp.single i (L i % p) ≤ L := Finsupp.single_le_iff.2 (Nat.mod_le _ _)
  obtain ⟨K, hK⟩ := exists_substPowVarExponent_eq_of_dvd (i := i) hp (L - Finsupp.single i (L i % p)) (by
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; exact Nat.dvd_sub_mod _)
  exact ⟨K, by rw [hK, tsub_add_cancel_of_le hle]⟩

lemma coeff_sum_subst_substPowVar_mul_X_pow (hp : 1 ≤ p) (G : Fin p → MvPowerSeries (Fin n) R) (K : Fin n →₀ ℕ) (a0 : Fin p) :
    coeff (substPowVarExponent p i K + Finsupp.single i (a0 : ℕ)) (∑ a, subst (substPowVar p i) (G a) * X i ^ (a : ℕ)) =
      coeff K (G a0) := by
  classical
  rw [map_sum]
  simp_rw [coeff_subst_substPowVar_mul_X_pow hp _ K (Fin.isLt _) a0.isLt, Fin.val_inj]
  rw [Finset.sum_ite_eq' Finset.univ a0, if_pos (Finset.mem_univ _)]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n p : ℕ} [Fact p.Prime] [CharP P p]

lemma subst_subst_substPowVar_eq_substPowVar_subst {i : Fin n} {c0 : Fin n → MvPowerSeries (Fin n) P} (hc0 : ∀ m, constantCoeff (c0 m) = 0) (G : MvPowerSeries (Fin n) P) :
    subst (fun l => subst (substPowVar (R := P) p i) (c0 l)) G = subst (substPowVar (R := P) p i) (subst c0 G) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_eq_zero hc0) (hasSubst_substPowVar (R := P) hp)]

lemma subst_subst_eq_self_of_subst_eq_X {c0 d : Fin n → MvPowerSeries (Fin n) P} (hc0 : ∀ m, constantCoeff (c0 m) = 0) (hd : ∀ m, constantCoeff (d m) = 0)
    (hcd : ∀ m, subst c0 (d m) = X m) (G : MvPowerSeries (Fin n) P) :
    subst c0 (subst d G) = G := by
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_eq_zero hd) (hasSubst_of_constantCoeff_eq_zero hc0)]
  simp_rw [hcd]
  rw [subst_self]; rfl

lemma coeffNormLeOne_substPowVar {i : Fin n} (m : Fin n) : CoeffNormLeOne (substPowVar (R := P) p i m) := by
  simp only [substPowVar]; split_ifs
  · exact coeffNormLeOne_pow (coeffNormLeOne_X m) p
  · exact coeffNormLeOne_X m

theorem exists_eq_sum_subst_mul_X_pow (i : Fin n) {c0 d : Fin n → MvPowerSeries (Fin n) P}
    (hc0 : ∀ m, CoeffNormLeOne (c0 m) ∧ constantCoeff (c0 m) = 0)
    (hd : ∀ m, CoeffNormLeOne (d m) ∧ constantCoeff (d m) = 0)
    (hdc : ∀ m, subst d (c0 m) = X m) (hcd : ∀ m, subst c0 (d m) = X m)
    (f : MvPowerSeries (Fin n) P) (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    ∃ A : Fin p → MvPowerSeries (Fin n) P, (∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (A a)) ∧
      f = ∑ a, subst (fun l => subst (substPowVar p i) (c0 l)) (A a) * X i ^ (a : ℕ) := by
  classical
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have h0c0 : ∀ m, constantCoeff (c0 m) = 0 := fun m => (hc0 m).2
  have h0d : ∀ m, constantCoeff (d m) = 0 := fun m => (hd m).2
  obtain ⟨C, hC⟩ := hf
  let B : Fin p → MvPowerSeries (Fin n) P := fun a K => coeff (substPowVarExponent p i K + Finsupp.single i (a : ℕ)) f
  have hB : ∀ a K, coeff K (B a) = coeff (substPowVarExponent p i K + Finsupp.single i (a : ℕ)) f := fun _ _ => rfl
  refine ⟨fun a => subst d (B a), fun a => hasBoundedCoeffs_subst hd ⟨C, fun K => by rw [hB]; exact hC _⟩, ?_⟩
  simp_rw [subst_subst_substPowVar_eq_substPowVar_subst h0c0, subst_subst_eq_self_of_subst_eq_X h0c0 h0d hcd]
  ext L
  obtain ⟨K, hK⟩ := exists_substPowVarExponent_add_single_mod_eq (i := i) hp L
  have key := coeff_sum_subst_substPowVar_mul_X_pow (i := i) hp B K ⟨L i % p, Nat.mod_lt _ (by omega)⟩
  simp only [hB, hK] at key
  exact key.symm

theorem isRadicialSubst_subst_substPowVar_of_inverse (i : Fin n) {c0 d : Fin n → MvPowerSeries (Fin n) P}
    (hc0 : ∀ m, CoeffNormLeOne (c0 m) ∧ constantCoeff (c0 m) = 0)
    (hd : ∀ m, CoeffNormLeOne (d m) ∧ constantCoeff (d m) = 0)
    (hdc : ∀ m, subst d (c0 m) = X m) (hcd : ∀ m, subst c0 (d m) = X m) :
    Desingularization.LogResolution.ArtinSchreierFlows.IsRadicialSubst p (fun l => subst (substPowVar (R := P) p i) (c0 l)) := by
  classical
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have h0c0 : ∀ m, constantCoeff (c0 m) = 0 := fun m => (hc0 m).2
  have h0d : ∀ m, constantCoeff (d m) = 0 := fun m => (hd m).2
  have hdI : ∀ m, CoeffNormLeOne (d m) := fun m => (hd m).1
  refine ⟨⟨fun m => ⟨coeffNormLeOne_subst (constantCoeff_substPowVar hp) coeffNormLeOne_substPowVar (hc0 m).1,
    constantCoeff_subst_eq_zero (hasSubst_substPowVar hp) (constantCoeff_substPowVar hp) (hc0 m).2⟩, fun g _ I => ?_⟩,
    ⟨1, fun f hf => ?_⟩, ⟨p, fun a => X i ^ (a : ℕ), fun a => coeffNormLeOne_pow (coeffNormLeOne_X i) _,
    fun f hf => exists_eq_sum_subst_mul_X_pow i hc0 hd hdc hcd f hf, fun A hA a => ?_⟩⟩
  · obtain ⟨J, hJ⟩ := exists_norm_coeff_subst_le h0d hdI (subst c0 g) I
    rw [subst_subst_eq_self_of_subst_eq_X h0d h0c0 hdc] at hJ
    refine ⟨substPowVarExponent p i J, ?_⟩
    rw [subst_subst_substPowVar_eq_substPowVar_subst h0c0, coeff_substPowVarExponent_subst_substPowVar hp]; exact hJ
  · rw [pow_one]
    let H : MvPowerSeries (Fin n) P := fun K => coeff (substPowVarExponent p i K) (f ^ p)
    have hHc : ∀ K, coeff K H = coeff (substPowVarExponent p i K) (f ^ p) := fun _ => rfl
    have hH : f ^ p = subst (substPowVar p i) H := by
      ext L
      by_cases hL : p ∣ L i
      · obtain ⟨K, rfl⟩ := exists_substPowVarExponent_eq_of_dvd hp L hL
        rw [coeff_substPowVarExponent_subst_substPowVar hp, hHc]
      · rw [coeff_subst_substPowVar_eq_zero_of_ne hp _ _ (substPowVarExponent_ne_of_not_dvd hp L hL), coeff_pow_eq_zero_of_not_dvd p f hL]
    have hfI : CoeffNormLeOne (f ^ p) := coeffNormLeOne_pow (f := f) hf p
    refine ⟨subst d H, coeffNormLeOne_subst h0d hdI (fun K => by rw [hHc]; exact hfI _), ?_⟩
    rw [subst_subst_substPowVar_eq_substPowVar_subst h0c0, subst_subst_eq_self_of_subst_eq_X h0c0 h0d hcd]; exact hH
  · have hS : ∀ K (a0 : Fin p), coeff (substPowVarExponent p i K + Finsupp.single i (a0 : ℕ))
        (∑ a', subst (fun l => subst (substPowVar (R := P) p i) (c0 l)) (A a') * X i ^ (a' : ℕ)) =
          coeff K (subst c0 (A a0)) := by
      intro K a0
      simp_rw [subst_subst_substPowVar_eq_substPowVar_subst h0c0]
      exact coeff_sum_subst_substPowVar_mul_X_pow hp (fun a => subst c0 (A a)) K a0
    have hb : ∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst c0 (A a)) := fun a => hasBoundedCoeffs_subst hc0 (hA a)
    have hSb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ a', subst (fun l => subst (substPowVar (R := P) p i) (c0 l)) (A a') * X i ^ (a' : ℕ)) := by
      refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_of_norm_coeff_le (C := ∑ a, Desingularization.NonarchimedeanAnalysis.supNorm (subst c0 (A a))) fun L => ?_
      obtain ⟨K, hK⟩ := exists_substPowVarExponent_add_single_mod_eq (i := i) hp L
      have := hS K ⟨L i % p, Nat.mod_lt _ (by omega)⟩
      simp only [hK] at this
      rw [this]
      refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hb _) K).trans ?_
      exact Finset.single_le_sum (f := fun a => Desingularization.NonarchimedeanAnalysis.supNorm (subst c0 (A a)))
        (fun a _ => (norm_nonneg _).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hb a) 0)) (Finset.mem_univ _)
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le ((norm_nonneg _).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hSb 0)) fun I => ?_
    obtain ⟨J, hJ⟩ := exists_norm_coeff_subst_le h0d hdI (subst c0 (A a)) I
    rw [subst_subst_eq_self_of_subst_eq_X h0d h0c0 hdc] at hJ
    refine hJ.trans ?_
    rw [← hS J a]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hSb _

end

end Desingularization.LogResolution.ArtinSchreierFlows.PowerVariableSubstitution

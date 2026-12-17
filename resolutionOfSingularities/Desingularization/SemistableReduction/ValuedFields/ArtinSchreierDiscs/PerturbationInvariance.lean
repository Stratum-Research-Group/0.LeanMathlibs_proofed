import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.AdaptedBasisDecomposition
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ValuationOrder
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j d : ℕ}

lemma supNorm_units_smul (u : ℤˣ) {x : series j P} : supNorm (u • x) = supNorm x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.neg_smul, one_smul, supNorm_neg]

lemma hasBoundedCoeffs_units_smul (u : ℤˣ) {x : series j P} (hx : IsBounded x) : IsBounded (u • x) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using hx
  · rw [Units.neg_smul, one_smul]; exact hasBoundedCoeffs_neg hx

lemma prod_isIntegral {ι : Type*} (s : Finset ι) {a : ι → series j P} (h : ∀ i ∈ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (a i)) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isIntegral_one
  | insert x s hx ih =>
    rw [Finset.prod_insert hx]
    exact isIntegral_mul (h x (Finset.mem_insert_self x s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma prod_eq_of_close {ι : Type*} (s : Finset ι) {a b : ι → series j P} {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ i ∈ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (a i)) (hb : ∀ i ∈ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (b i)) (hab : ∀ i ∈ s, supNorm (a i - b i) ≤ c) :
    supNorm (∏ i ∈ s, a i - ∏ i ∈ s, b i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supNorm_zero, hc]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have ha' : ∀ i ∈ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (a i) := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hb' : ∀ i ∈ s, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (b i) := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hax := ha x (Finset.mem_insert_self x s)
    have hbx := hb x (Finset.mem_insert_self x s)
    have e : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
        a x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a x - b x) * ∏ i ∈ s, b i := by ring
    rw [e]
    have B : ∀ {g : series j P}, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g → IsBounded g := fun h => hasBoundedCoeffs_of_isIntegral h
    refine (supNorm_add_le (hasBoundedCoeffs_mul (B hax) (hasBoundedCoeffs_sub (B (prod_isIntegral s ha')) (B (prod_isIntegral s hb'))))
      (hasBoundedCoeffs_mul (hasBoundedCoeffs_sub (B hax) (B hbx)) (B (prod_isIntegral s hb')))).trans (max_le ?_ ?_)
    · refine (supNorm_mul_le (B hax) (hasBoundedCoeffs_sub (B (prod_isIntegral s ha')) (B (prod_isIntegral s hb')))).trans ?_
      have := ih ha' hb' fun i hi => hab i (Finset.mem_insert_of_mem hi)
      nlinarith [supNorm_le_one_of_isIntegral hax, supNorm_nonneg (a x), supNorm_nonneg (∏ i ∈ s, a i - ∏ i ∈ s, b i)]
    · refine (supNorm_mul_le (hasBoundedCoeffs_sub (B hax) (B hbx)) (B (prod_isIntegral s hb'))).trans ?_
      have := hab x (Finset.mem_insert_self x s)
      nlinarith [supNorm_le_one_of_isIntegral (prod_isIntegral s hb'), supNorm_nonneg (a x - b x),
        supNorm_nonneg (∏ i ∈ s, b i)]

lemma det_isIntegral {A : Matrix (Fin d) (Fin d) (series j P)} (hA : ∀ s t, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (A s t)) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral A.det := by
  rw [Matrix.det_apply]
  refine sum_isIntegral _ fun σ _ => ?_
  have := prod_isIntegral Finset.univ (a := fun i => A (σ i) i) fun i _ => hA _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]; exact this
  · rw [h, Units.neg_smul, one_smul]; exact isIntegral_neg this

lemma det_eq_of_close {A B : Matrix (Fin d) (Fin d) (series j P)} {c : ℝ} (hc : 0 ≤ c) (hA : ∀ s t, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (A s t))
    (hB : ∀ s t, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (B s t)) (hAB : ∀ s t, supNorm (A s t - B s t) ≤ c) : supNorm (A.det - B.det) ≤ c := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  have key : ∀ (S : Finset (Equiv.Perm (Fin d))),
      IsBounded (∑ σ ∈ S, (Equiv.Perm.sign σ • ∏ i, A (σ i) i - Equiv.Perm.sign σ • ∏ i, B (σ i) i)) ∧
      supNorm (∑ σ ∈ S, (Equiv.Perm.sign σ • ∏ i, A (σ i) i - Equiv.Perm.sign σ • ∏ i, B (σ i) i)) ≤ c := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp [supNorm_zero, hc, hasBoundedCoeffs_zero]
    | insert σ S hσ ih =>
      rw [Finset.sum_insert hσ]
      have hb1 : IsBounded (∏ i, A (σ i) i - ∏ i, B (σ i) i) :=
        hasBoundedCoeffs_sub (hasBoundedCoeffs_of_isIntegral (prod_isIntegral _ fun i _ => hA _ _)) (hasBoundedCoeffs_of_isIntegral (prod_isIntegral _ fun i _ => hB _ _))
      rw [← smul_sub]
      have h1 : supNorm (Equiv.Perm.sign σ • (∏ i, A (σ i) i - ∏ i, B (σ i) i)) ≤ c := by
        rw [supNorm_units_smul]
        exact prod_eq_of_close _ hc (fun i _ => hA _ _) (fun i _ => hB _ _) fun i _ => hAB _ _
      exact ⟨hasBoundedCoeffs_add (hasBoundedCoeffs_units_smul _ hb1) ih.1,
        (supNorm_add_le (hasBoundedCoeffs_units_smul _ hb1) ih.1).trans (max_le h1 ih.2)⟩
  exact (key Finset.univ).2

section
variable {w : Fin j → series j P} {bas : Fin d → series j P} (hQ : AdaptedBasis w bas)
include hQ

lemma supNorm_form_le {f : series j P} (hf : IsBounded f) (s t : Fin d) : supNorm (majorantFunction w bas f s t) ≤ supNorm f :=
  (supNorm_coeffVector_le hQ (hasBoundedCoeffs_mul hf (hasBoundedCoeffs_basis hQ t)) s).trans
    ((supNorm_mul_le hf (hasBoundedCoeffs_basis hQ t)).trans (by
      nlinarith [supNorm_le_one_of_isIntegral (hQ.hbas t), supNorm_nonneg f, supNorm_nonneg (bas t)]))

lemma form_isIntegral {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) (s t : Fin d) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (majorantFunction w bas f s t) :=
  isIntegral_of_sup_norm_le (coeffVector_hasBoundedCoeffs hQ (hasBoundedCoeffs_mul (hasBoundedCoeffs_of_isIntegral hf) (hasBoundedCoeffs_basis hQ t)) s)
    ((supNorm_form_le hQ (hasBoundedCoeffs_of_isIntegral hf) s t).trans (supNorm_le_one_of_isIntegral hf))

lemma norm_isIntegral {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (norm w bas f) := det_isIntegral (form_isIntegral hQ hf)

lemma norm_eq_of_close {f g : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) (hg : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral g) {c : ℝ} (hc : 0 ≤ c)
    (h : supNorm (f - g) ≤ c) : supNorm (norm w bas f - norm w bas g) ≤ c := by
  refine det_eq_of_close hc (form_isIntegral hQ hf) (form_isIntegral hQ hg) fun s t => ?_
  have e := form_sub hQ (hasBoundedCoeffs_of_isIntegral hf) (hasBoundedCoeffs_of_isIntegral hg)
  have : majorantFunction w bas f s t - majorantFunction w bas g s t = majorantFunction w bas (f - g) s t := by rw [e]; rfl
  rw [this]
  exact (supNorm_form_le hQ (hasBoundedCoeffs_sub (hasBoundedCoeffs_of_isIntegral hf) (hasBoundedCoeffs_of_isIntegral hg)) s t).trans h

theorem valuation_norm_psi {U : Fin j → PowerSeries P} {q : ℕ} {c : ℝ} (hU0 : ∀ m, PowerSeries.constantCoeff (U m) = 0)
    (hU : ∀ m, IsIntegralPolynomial (U m)) (hr : radius w q c) (hc : c < 1) {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) :
    normalizedRadius ((subst U (norm w bas f)) ^ q) ((psi w U q c f) ^ d) := by
  obtain ⟨i1, b1⟩ := factorization_spec hr hf
  have hw := hQ.hw
  have hc0 : 0 ≤ c := (supNorm_nonneg _).trans b1
  have h1 := norm_eq_of_close hQ (isIntegral_pow hf q) (isIntegral_subst hw i1) hc0 b1
  rw [norm_pow hQ (hasBoundedCoeffs_of_isIntegral hf), norm_subst hQ (hasBoundedCoeffs_of_isIntegral i1)] at h1
  have hb : IsBounded (norm w bas f ^ q - generatingFunction w q c f ^ d) :=
    hasBoundedCoeffs_sub (hasBoundedCoeffs_of_isIntegral (isIntegral_pow (norm_isIntegral hQ hf) q)) (hasBoundedCoeffs_of_isIntegral (isIntegral_pow i1 d))
  have hsm : ∀ I, ‖coeff I (norm w bas f ^ q - generatingFunction w q c f ^ d)‖ < 1 := fun I =>
    lt_of_le_of_lt ((norm_coeff_le_supNorm hb I).trans h1) hc
  have := rel_subst_zero hU0 hU hsm
  have hs : HasSubst U := hasSubst_C hU0
  rw [normalized_iff_sub]
  unfold psi
  rwa [← subst_pow hs, ← subst_pow hs, ← MvPowerSeries.subst_sub hs]

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.InitialFormDecomposition

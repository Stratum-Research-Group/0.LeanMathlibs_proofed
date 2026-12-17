import Desingularization.ReductionOrder.CoordinatesMulMatrix
import Desingularization.ReductionOrder.ReductionLineOrder
open MvPowerSeries

universe u
namespace Desingularization.NilpotentDerivations.OrderIdeals
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j d : ℕ}

lemma supNorm_units_smul (u : ℤˣ) {x : PolydiscSeries j P} : supNorm (u • x) = supNorm x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.neg_smul, one_smul, supNorm_neg]

lemma hasBoundedCoeffs_units_smul (u : ℤˣ) {x : PolydiscSeries j P} (hx : HasBoundedCoeffs x) : HasBoundedCoeffs (u • x) := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using hx
  · rw [Units.neg_smul, one_smul]
    exact hasBoundedCoeffs_neg hx

lemma hasIntegralCoeffs_prod {ι : Type*} (s : Finset ι) {a : ι → PolydiscSeries j P} (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (a i)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact hasIntegralCoeffs_one
  | insert x s hx ih =>
    rw [Finset.prod_insert hx]
    exact hasIntegralCoeffs_mul (h x (Finset.mem_insert_self x s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma supNorm_prod_sub_prod_le {ι : Type*} (s : Finset ι) {a b : ι → PolydiscSeries j P} {c : ℝ} (hc : 0 ≤ c)
    (ha : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (a i)) (hb : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (b i)) (hab : ∀ i ∈ s, supNorm (a i - b i) ≤ c) :
    supNorm (∏ i ∈ s, a i - ∏ i ∈ s, b i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supNorm_zero, hc]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have ha' : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (a i) := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hb' : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (b i) := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hax := ha x (Finset.mem_insert_self x s)
    have hbx := hb x (Finset.mem_insert_self x s)
    have e : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
        a x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a x - b x) * ∏ i ∈ s, b i := by ring
    rw [e]
    have B : ∀ {g : PolydiscSeries j P}, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g → HasBoundedCoeffs g := fun h => hasBoundedCoeffs_of_hasIntegralCoeffs h
    refine (supNorm_add_le (hasBoundedCoeffs_mul (B hax) (hasBoundedCoeffs_sub (B (hasIntegralCoeffs_prod s ha')) (B (hasIntegralCoeffs_prod s hb'))))
      (hasBoundedCoeffs_mul (hasBoundedCoeffs_sub (B hax) (B hbx)) (B (hasIntegralCoeffs_prod s hb')))).trans (max_le ?_ ?_)
    · refine (supNorm_mul_le (B hax) (hasBoundedCoeffs_sub (B (hasIntegralCoeffs_prod s ha')) (B (hasIntegralCoeffs_prod s hb')))).trans ?_
      have := ih ha' hb' fun i hi => hab i (Finset.mem_insert_of_mem hi)
      nlinarith [supNorm_le_one_of_hasIntegralCoeffs hax, supNorm_nonneg (a x),
        supNorm_nonneg (∏ i ∈ s, a i - ∏ i ∈ s, b i)]
    · refine (supNorm_mul_le (hasBoundedCoeffs_sub (B hax) (B hbx)) (B (hasIntegralCoeffs_prod s hb'))).trans ?_
      have := hab x (Finset.mem_insert_self x s)
      nlinarith [supNorm_le_one_of_hasIntegralCoeffs (hasIntegralCoeffs_prod s hb'), supNorm_nonneg (a x - b x),
        supNorm_nonneg (∏ i ∈ s, b i)]

lemma hasIntegralCoeffs_det {A : Matrix (Fin d) (Fin d) (PolydiscSeries j P)} (hA : ∀ s t, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (A s t)) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs A.det := by
  rw [Matrix.det_apply]
  refine hasIntegralCoeffs_sum _ fun σ _ => ?_
  have := hasIntegralCoeffs_prod Finset.univ (a := fun i => A (σ i) i) fun i _ => hA _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · rw [h, one_smul]
    exact this
  · rw [h, Units.neg_smul, one_smul]
    exact hasIntegralCoeffs_neg this

lemma supNorm_det_sub_det_le {A B : Matrix (Fin d) (Fin d) (PolydiscSeries j P)} {c : ℝ} (hc : 0 ≤ c) (hA : ∀ s t, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (A s t))
    (hB : ∀ s t, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (B s t)) (hAB : ∀ s t, supNorm (A s t - B s t) ≤ c) : supNorm (A.det - B.det) ≤ c := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  have key : ∀ (S : Finset (Equiv.Perm (Fin d))),
      HasBoundedCoeffs (∑ σ ∈ S, (Equiv.Perm.sign σ • ∏ i, A (σ i) i - Equiv.Perm.sign σ • ∏ i, B (σ i) i)) ∧
      supNorm (∑ σ ∈ S, (Equiv.Perm.sign σ • ∏ i, A (σ i) i - Equiv.Perm.sign σ • ∏ i, B (σ i) i)) ≤ c := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp [supNorm_zero, hc, hasBoundedCoeffs_zero]
    | insert σ S hσ ih =>
      rw [Finset.sum_insert hσ]
      have hb1 : HasBoundedCoeffs (∏ i, A (σ i) i - ∏ i, B (σ i) i) :=
        hasBoundedCoeffs_sub (hasBoundedCoeffs_of_hasIntegralCoeffs (hasIntegralCoeffs_prod _ fun i _ => hA _ _))
          (hasBoundedCoeffs_of_hasIntegralCoeffs (hasIntegralCoeffs_prod _ fun i _ => hB _ _))
      rw [← smul_sub]
      have h1 : supNorm (Equiv.Perm.sign σ • (∏ i, A (σ i) i - ∏ i, B (σ i) i)) ≤ c := by
        rw [supNorm_units_smul]
        exact supNorm_prod_sub_prod_le _ hc (fun i _ => hA _ _) (fun i _ => hB _ _) fun i _ => hAB _ _
      exact ⟨hasBoundedCoeffs_add (hasBoundedCoeffs_units_smul _ hb1) ih.1,
        (supNorm_add_le (hasBoundedCoeffs_units_smul _ hb1) ih.1).trans (max_le h1 ih.2)⟩
  exact (key Finset.univ).2

section
variable {w : Fin j → PolydiscSeries j P} {bas : Fin d → PolydiscSeries j P} (hQ : IsQuotientBasis w bas)
include hQ

lemma supNorm_mulMatrix_le {f : PolydiscSeries j P} (hf : HasBoundedCoeffs f) (s t : Fin d) : supNorm (mulMatrix w bas f s t) ≤ supNorm f :=
  (supNorm_coordinates_le hQ (hasBoundedCoeffs_mul hf (hasBoundedCoeffs_basis_of_isQuotientBasis hQ t)) s).trans
    ((supNorm_mul_le hf (hasBoundedCoeffs_basis_of_isQuotientBasis hQ t)).trans (by
      nlinarith [supNorm_le_one_of_hasIntegralCoeffs (hQ.hbas t), supNorm_nonneg f, supNorm_nonneg (bas t)]))

lemma hasIntegralCoeffs_mulMatrix {f : PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (s t : Fin d) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (mulMatrix w bas f s t) :=
  hasIntegralCoeffs_of_supNorm_le_one (hasBoundedCoeffs_coordinates hQ (hasBoundedCoeffs_mul (hasBoundedCoeffs_of_hasIntegralCoeffs hf) (hasBoundedCoeffs_basis_of_isQuotientBasis hQ t)) s)
    ((supNorm_mulMatrix_le hQ (hasBoundedCoeffs_of_hasIntegralCoeffs hf) s t).trans (supNorm_le_one_of_hasIntegralCoeffs hf))

lemma hasIntegralCoeffs_relNorm {f : PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (relNorm w bas f) := hasIntegralCoeffs_det (hasIntegralCoeffs_mulMatrix hQ hf)

lemma supNorm_relNorm_sub_relNorm_le {f g : PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) {c : ℝ} (hc : 0 ≤ c)
    (h : supNorm (f - g) ≤ c) : supNorm (relNorm w bas f - relNorm w bas g) ≤ c := by
  refine supNorm_det_sub_det_le hc (hasIntegralCoeffs_mulMatrix hQ hf) (hasIntegralCoeffs_mulMatrix hQ hg) fun s t => ?_
  have e := mulMatrix_sub hQ (hasBoundedCoeffs_of_hasIntegralCoeffs hf) (hasBoundedCoeffs_of_hasIntegralCoeffs hg)
  have : mulMatrix w bas f s t - mulMatrix w bas g s t = mulMatrix w bas (f - g) s t := by rw [e]; rfl
  rw [this]
  exact (supNorm_mulMatrix_le hQ (hasBoundedCoeffs_sub (hasBoundedCoeffs_of_hasIntegralCoeffs hf) (hasBoundedCoeffs_of_hasIntegralCoeffs hg)) s t).trans h

theorem isCloseCoeffwise_subst_relNorm_pow {U : Fin j → PowerSeries P} {q : ℕ} {c : ℝ} (hU0 : ∀ m, PowerSeries.constantCoeff (U m) = 0)
    (hU : ∀ m, HasIntegralCoeffs (U m)) (hr : PowApproxByPullback w q c) (hc : c < 1) {f : PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) :
    IsCloseCoeffwise ((subst U (relNorm w bas f)) ^ q) ((lineRestriction w U q c f) ^ d) := by
  obtain ⟨i1, b1⟩ := hasIntegralCoeffs_chosenPowApprox_and_supNorm_sub_le hr hf
  have hw := hQ.hw
  have hc0 : 0 ≤ c := (supNorm_nonneg _).trans b1
  have h1 := supNorm_relNorm_sub_relNorm_le hQ (hasIntegralCoeffs_pow hf q) (hasIntegralCoeffs_subst hw i1) hc0 b1
  rw [relNorm_pow hQ (hasBoundedCoeffs_of_hasIntegralCoeffs hf), relNorm_subst hQ (hasBoundedCoeffs_of_hasIntegralCoeffs i1)] at h1
  have hb : HasBoundedCoeffs (relNorm w bas f ^ q - chosenPowApprox w q c f ^ d) :=
    hasBoundedCoeffs_sub (hasBoundedCoeffs_of_hasIntegralCoeffs (hasIntegralCoeffs_pow (hasIntegralCoeffs_relNorm hQ hf) q)) (hasBoundedCoeffs_of_hasIntegralCoeffs (hasIntegralCoeffs_pow i1 d))
  have hsm : ∀ I, ‖coeff I (relNorm w bas f ^ q - chosenPowApprox w q c f ^ d)‖ < 1 := fun I =>
    lt_of_le_of_lt ((norm_coeff_le_supNorm hb I).trans h1) hc
  have := isCloseCoeffwise_subst_zero_of_norm_coeff_lt_one hU0 hU hsm
  have hs : HasSubst U := hasSubst_of_constantCoeff_eq_zero hU0
  rw [isCloseCoeffwise_iff_sub]
  unfold lineRestriction
  rwa [← subst_pow hs, ← subst_pow hs, ← subst_sub hs]

end

end Desingularization.NilpotentDerivations.OrderIdeals

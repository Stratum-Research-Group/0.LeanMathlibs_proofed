import Desingularization.CompleteValuedFields.SupNormEvalTsum
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma hasIntegralCoeffs_mul {f g : PolydiscSeries j P} (hf : HasIntegralCoeffs f) (hg : HasIntegralCoeffs g) : HasIntegralCoeffs (f * g) := fun I => by
  classical
  simpa using norm_coeff_mul_le zero_le_one zero_le_one hf hg I

lemma hasIntegralCoeffs_pow {f : PolydiscSeries j P} (hf : HasIntegralCoeffs f) (n : ℕ) : HasIntegralCoeffs (f ^ n) := by
  induction n with
  | zero => intro I; rw [pow_zero, coeff_one]; split_ifs <;> simp
  | succ n ih => rw [pow_succ]; exact hasIntegralCoeffs_mul ih hf

lemma norm_coeff_mul_sub_mul_le {A A' B B' : PolydiscSeries j P} {r : ℝ} (hr : 0 ≤ r) (hA : HasIntegralCoeffs A) (hB' : HasIntegralCoeffs B')
    (h1 : ∀ J, ‖coeff J (A - A')‖ ≤ r) (h2 : ∀ J, ‖coeff J (B - B')‖ ≤ r) :
    ∀ J, ‖coeff J (A * B - A' * B')‖ ≤ r := by
  classical
  intro J
  have e : A * B - A' * B' = A * (B - B') + (A - A') * B' := by ring
  rw [e, map_add]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · simpa using norm_coeff_mul_le zero_le_one hr hA h2 J
  · simpa using norm_coeff_mul_le hr zero_le_one h1 hB' J

lemma norm_coeff_pow_sub_pow_le {A A' : PolydiscSeries j P} {r : ℝ} (hr : 0 ≤ r) (hA : HasIntegralCoeffs A) (hA' : HasIntegralCoeffs A')
    (h : ∀ J, ‖coeff J (A - A')‖ ≤ r) (n : ℕ) : ∀ J, ‖coeff J (A ^ n - A' ^ n)‖ ≤ r := by
  induction n with
  | zero => intro J; simp [hr]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact norm_coeff_mul_sub_mul_le hr (hasIntegralCoeffs_pow hA n) hA' ih h

lemma monomialSubst_single (τ : Fin j → PolydiscSeries j P) (m : Fin j) (b : ℕ) :
    monomialSubst τ (Finsupp.single m b) = τ m ^ b := by
  simp [monomialSubst, Finsupp.prod_single_index]

lemma hasIntegralCoeffs_monomialSubst {τ : Fin j → PolydiscSeries j P} (hτ : ∀ m, HasIntegralCoeffs (τ m)) (I : Fin j →₀ ℕ) :
    HasIntegralCoeffs (monomialSubst τ I) := by
  induction I using Finsupp.induction with
  | zero => rw [monomialSubst_zero]; intro I; rw [coeff_one]; split_ifs <;> simp
  | single_add a b f _ _ ih =>
    rw [monomialSubst_add, monomialSubst_single]; exact hasIntegralCoeffs_mul (hasIntegralCoeffs_pow (hτ a) b) ih

lemma norm_coeff_monomialSubst_sub_le {γ τ : Fin j → PolydiscSeries j P} {r : ℝ} (hr : 0 ≤ r) (hγ : ∀ m, HasIntegralCoeffs (γ m))
    (hτ : ∀ m, HasIntegralCoeffs (τ m)) (hd : ∀ m J, ‖coeff J (γ m - τ m)‖ ≤ r) (I : Fin j →₀ ℕ) :
    ∀ J, ‖coeff J (monomialSubst γ I - monomialSubst τ I)‖ ≤ r := by
  induction I using Finsupp.induction with
  | zero => intro J; simp [monomialSubst_zero, hr]
  | single_add a b f _ _ ih =>
    rw [monomialSubst_add, monomialSubst_add, monomialSubst_single, monomialSubst_single]
    exact norm_coeff_mul_sub_mul_le hr (hasIntegralCoeffs_pow (hγ a) b) (hasIntegralCoeffs_monomialSubst hτ f) (norm_coeff_pow_sub_pow_le hr (hγ a) (hτ a) (hd a) b) ih

lemma hasIntegralCoeffs_X (m : Fin j) : HasIntegralCoeffs (X m : PolydiscSeries j P) := fun I => by
  rw [coeff_X]; split_ifs <;> simp

theorem norm_coeff_comp_sub_le [CompleteSpace P] {γ : Fin j → PolydiscSeries j P} (hγ : ∀ m, HasIntegralCoeffs (γ m)) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hd : ∀ m J, ‖coeff J (γ m - X m)‖ ≤ r) {f : PolydiscSeries j P}
    (hf : HasBoundedCoeffs f) (J : Fin j →₀ ℕ) : ‖coeff J (comp γ f - f)‖ ≤ r * supNorm f := by
  have hadm : IsAdmissibleSubst r γ := fun m => ⟨hγ m, by
    have := hd m 0; rwa [map_sub, coeff_zero_X, sub_zero, coeff_zero_eq_constantCoeff_apply] at this⟩
  have hadmX : IsAdmissibleSubst 0 (fun m => (X m : PolydiscSeries j P)) := fun m => ⟨hasIntegralCoeffs_X m, by simp⟩
  have hs1 := summable_coeff_mul_coeff_monomialSubst hadm hr0 hr1 hf J
  have hs2 := summable_coeff_mul_coeff_monomialSubst hadmX le_rfl zero_lt_one hf J
  have hX : coeff J f = coeff J (comp (fun m => (X m : PolydiscSeries j P)) f) := by rw [comp_X_self]
  rw [map_sub, hX, coeff_comp, coeff_comp, ← hs1.tsum_sub hs2]
  refine norm_tsum_le_of_forall_norm_le (mul_nonneg hr0 (supNorm_nonneg f)) fun I => ?_
  rw [← mul_sub, ← map_sub, norm_mul, mul_comm r]
  exact mul_le_mul (norm_coeff_le_supNorm hf I) (norm_coeff_monomialSubst_sub_le hr0 hγ hasIntegralCoeffs_X hd I J) (norm_nonneg _) (supNorm_nonneg f)

theorem supNorm_comp_sub_le [CompleteSpace P] {γ : Fin j → PolydiscSeries j P} (hγ : ∀ m, HasIntegralCoeffs (γ m)) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hd : ∀ m J, ‖coeff J (γ m - X m)‖ ≤ r) {f : PolydiscSeries j P}
    (hf : HasBoundedCoeffs f) : supNorm (comp γ f - f) ≤ r * supNorm f :=
  supNorm_le (mul_nonneg hr0 (supNorm_nonneg f)) (norm_coeff_comp_sub_le hγ hr0 hr1 hd hf)

end
section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [hp : Fact p.Prime]
  [CharP P p]

lemma charP_polydiscSeries : CharP (PolydiscSeries j P) p :=
  charP_of_injective_algebraMap (RingHom.injective (algebraMap P (PolydiscSeries j P))) p

omit hp [CharP P p] in
lemma supNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → PolydiscSeries j P) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, supNorm (f i) ≤ C) (hb : ∀ i ∈ s, HasBoundedCoeffs (f i)) : supNorm (∑ i ∈ s, f i) ≤ C :=
  supNorm_le hC fun I => by
    rw [map_sum]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun i hi =>
      (norm_coeff_le_supNorm (hb i hi) I).trans (h i hi)

omit hp [CharP P p] in
lemma supNorm_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → PolydiscSeries j P)
    (h : ∀ i ∈ s, supNorm (f i) ≤ 1) (hb : ∀ i ∈ s, HasBoundedCoeffs (f i)) :
    supNorm (∏ i ∈ s, f i) ≤ 1 ∧ HasBoundedCoeffs (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supNorm_one, hasBoundedCoeffs_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ih' := ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    have ha' := hb a (Finset.mem_insert_self _ _)
    refine ⟨(supNorm_mul_le ha' ih'.2).trans ?_, hasBoundedCoeffs_mul ha' ih'.2⟩
    calc supNorm (f a) * supNorm (∏ i ∈ s, f i) ≤ 1 * 1 :=
          mul_le_mul (h a (Finset.mem_insert_self _ _)) ih'.1 (supNorm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

theorem ringHom_eq_of_supNorm_sub_le {E : Type*} [NormedField E] {u : Fin j → E} (hu : IsOrthonormalPBasis p u)
    (φ φ' : E →+* PolydiscSeries j P) (hb : ∀ x, HasBoundedCoeffs (φ x)) (hb' : ∀ x, HasBoundedCoeffs (φ' x))
    (hu1 : ∀ i, φ (u i) = φ' (u i)) (hui : ∀ i, supNorm (φ (u i)) ≤ 1) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hc : ∀ x, supNorm (φ x - φ' x) ≤ r * ‖x‖) : φ = φ' := by
  haveI := charP_polydiscSeries (j := j) (P := P) (p := p)
  have key : ∀ e : ℕ, ∀ x, supNorm (φ x - φ' x) ≤ r ^ (p ^ e) * ‖x‖ := by
    intro e
    induction e with
    | zero => simpa using hc
    | succ e ih =>
      intro x
      obtain ⟨a, hx⟩ := hu.1 x
      have hmon : ∀ I : Fin j → Fin p,
          φ (∏ m, u m ^ (I m : ℕ)) = φ' (∏ m, u m ^ (I m : ℕ)) := by
        intro I; simp only [map_prod, map_pow, hu1]
      have hdiff : φ x - φ' x = ∑ I, φ (∏ m, u m ^ (I m : ℕ)) * (φ (a I) - φ' (a I)) ^ p := by
        conv_lhs => rw [hx]
        rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [map_mul, map_mul, hmon, map_pow, map_pow, sub_pow_char, mul_sub]
      have hxn : ‖∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p‖ = ‖x‖ := by rw [← hx]
      rw [hdiff]
      have hbd : ∀ I : Fin j → Fin p, HasBoundedCoeffs ((φ (a I) - φ' (a I)) ^ p) := fun I =>
        hasBoundedCoeffs_pow (hasBoundedCoeffs_sub (hb _) (hb' _)) _
      refine supNorm_sum_le _ _ (by positivity) (fun I _ => ?_) (fun I _ => hasBoundedCoeffs_mul (hb _) (hbd I))
      have hm : supNorm (φ (∏ m, u m ^ (I m : ℕ))) ≤ 1 := by
        rw [map_prod]
        exact (supNorm_prod_le_one _ _ (fun m _ => by
          rw [map_pow, supNorm_pow (hb _)]; exact pow_le_one₀ (supNorm_nonneg _) (hui m))
          (fun m _ => by rw [map_pow]; exact hasBoundedCoeffs_pow (hb _) _)).1
      calc supNorm (φ (∏ m, u m ^ (I m : ℕ)) * (φ (a I) - φ' (a I)) ^ p)
          ≤ supNorm (φ (∏ m, u m ^ (I m : ℕ))) * supNorm ((φ (a I) - φ' (a I)) ^ p) :=
            supNorm_mul_le (hb _) (hbd I)
        _ ≤ 1 * (r ^ (p ^ (e + 1)) * ‖x‖) := by
          refine mul_le_mul hm ?_ (supNorm_nonneg _) zero_le_one
          rw [supNorm_pow (hasBoundedCoeffs_sub (hb _) (hb' _))]
          calc supNorm (φ (a I) - φ' (a I)) ^ p ≤ (r ^ (p ^ e) * ‖a I‖) ^ p :=
                pow_le_pow_left₀ (supNorm_nonneg _) (ih _) p
            _ = r ^ (p ^ (e + 1)) * ‖a I‖ ^ p := by rw [mul_pow, ← pow_mul, pow_succ]
            _ ≤ r ^ (p ^ (e + 1)) * ‖x‖ :=
                mul_le_mul_of_nonneg_left ((hu.2 a I).1.trans_eq hxn) (by positivity)
        _ = r ^ (p ^ (e + 1)) * ‖x‖ := one_mul _
  ext x : 1
  have hz : supNorm (φ x - φ' x) = 0 := by
    refine le_antisymm ?_ (supNorm_nonneg _)
    by_contra hlt
    push_neg at hlt
    have ht : Tendsto (fun e : ℕ => r ^ e * ‖x‖) atTop (𝓝 (0 * ‖x‖)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const _
    rw [zero_mul] at ht
    obtain ⟨e, he⟩ := (ht.eventually (gt_mem_nhds hlt)).exists
    have hle : r ^ (p ^ e) ≤ r ^ e :=
      pow_le_pow_of_le_one hr0 hr1.le (Nat.lt_pow_self hp.out.one_lt).le
    have := key e x
    nlinarith [norm_nonneg x]
  exact sub_eq_zero.1 (eq_zero_of_supNorm_eq_zero (hasBoundedCoeffs_sub (hb x) (hb' x)) hz)

end
end Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism

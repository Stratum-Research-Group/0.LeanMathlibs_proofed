import Desingularization.LogResolution.ContractionFlows.MonomialOfFamily
open MvPowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma coeff_formalPartialDeriv (l : σ) (G : MvPowerSeries σ P) (J : σ →₀ ℕ) :
    coeff J (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l G) = ((J l + 1 : ℕ) : P) * coeff (J + Finsupp.single l 1) G := rfl

lemma formalPartialDeriv_eq_pderiv (l : σ) (G : MvPowerSeries σ P) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l G = MvPowerSeries.pderiv (R := P) l G := by
  ext I; rw [coeff_pderiv, coeff_formalPartialDeriv]; push_cast; ring

lemma formalPartialDeriv_mul (l : σ) (G H : MvPowerSeries σ P) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l (G * H) = G * Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l H + H * Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l G := by
  rw [formalPartialDeriv_eq_pderiv, formalPartialDeriv_eq_pderiv, formalPartialDeriv_eq_pderiv, Derivation.leibniz, smul_eq_mul, smul_eq_mul]

lemma formalPartialDeriv_add (l : σ) (G H : MvPowerSeries σ P) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l (G + H) = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l G + Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l H := by
  rw [formalPartialDeriv_eq_pderiv, formalPartialDeriv_eq_pderiv, formalPartialDeriv_eq_pderiv, map_add]

lemma formalPartialDeriv_smul (l : σ) (c : P) (G : MvPowerSeries σ P) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l (c • G) = c • Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l G := by
  rw [formalPartialDeriv_eq_pderiv, formalPartialDeriv_eq_pderiv, Derivation.map_smul]

lemma formalPartialDeriv_one (l : σ) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l (1 : MvPowerSeries σ P) = 0 := by rw [formalPartialDeriv_eq_pderiv, pderiv_one]

lemma formalPartialDeriv_X (l l' : σ) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l (X l' : MvPowerSeries σ P) = if l' = l then 1 else 0 := by
  rw [formalPartialDeriv_eq_pderiv, pderiv_X, Pi.single_apply]

lemma norm_coeff_formalPartialDeriv_le {C : ℝ} (l : σ) {G : MvPowerSeries σ P} (hG : ∀ I, ‖coeff I G‖ ≤ C) (J : σ →₀ ℕ) :
    ‖coeff J (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l G)‖ ≤ C := by
  rw [coeff_formalPartialDeriv, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one P _)).trans (hG _)

lemma ConstantCoeffsZero.add {X Y : σ → PowerSeries P} (hX : ConstantCoeffsZero X) (hY : ConstantCoeffsZero Y) : ConstantCoeffsZero (X + Y) := fun s => by
  simp [Pi.add_apply, map_add, hX s, hY s]

lemma subst_one_of_constantCoeffsZero {X : σ → PowerSeries P} (hX : ConstantCoeffsZero X) : subst X (1 : MvPowerSeries σ P) = 1 := by
  rw [← coe_substAlgHom hX.hasSubst, map_one]

lemma subst_zero_of_constantCoeffsZero {X : σ → PowerSeries P} (hX : ConstantCoeffsZero X) : subst X (0 : MvPowerSeries σ P) = 0 := by
  rw [← coe_substAlgHom hX.hasSubst, map_zero]

noncomputable def linearTerm (X Y : σ → PowerSeries P) (G : MvPowerSeries σ P) : PowerSeries P :=
  ∑ l, subst X (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l G) * Y l

noncomputable def firstOrderRemainder (X Y : σ → PowerSeries P) (G : MvPowerSeries σ P) : PowerSeries P :=
  subst (X + Y) G - subst X G - linearTerm X Y G

variable {X Y : σ → PowerSeries P}

lemma linearTerm_mul (hX : ConstantCoeffsZero X) (G H : MvPowerSeries σ P) :
    linearTerm X Y (G * H) = subst X G * linearTerm X Y H + subst X H * linearTerm X Y G := by
  simp only [linearTerm, formalPartialDeriv_mul, subst_add hX.hasSubst, subst_mul hX.hasSubst, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

lemma firstOrderRemainder_mul (hX : ConstantCoeffsZero X) (hY : ConstantCoeffsZero Y) (G H : MvPowerSeries σ P) :
    firstOrderRemainder X Y (G * H) = subst X G * firstOrderRemainder X Y H + linearTerm X Y G * linearTerm X Y H + linearTerm X Y G * firstOrderRemainder X Y H +
      firstOrderRemainder X Y G * subst (X + Y) H := by
  simp only [firstOrderRemainder, linearTerm_mul hX, subst_mul hX.hasSubst, subst_mul (hX.add hY).hasSubst]
  ring

lemma linearTerm_one (hX : ConstantCoeffsZero X) : linearTerm X Y (1 : MvPowerSeries σ P) = 0 := by
  simp [linearTerm, formalPartialDeriv_one, subst_zero_of_constantCoeffsZero hX]

lemma firstOrderRemainder_one (hX : ConstantCoeffsZero X) (hY : ConstantCoeffsZero Y) : firstOrderRemainder X Y (1 : MvPowerSeries σ P) = 0 := by
  simp [firstOrderRemainder, linearTerm_one hX, subst_one_of_constantCoeffsZero hX, subst_one_of_constantCoeffsZero (hX.add hY)]

lemma linearTerm_X (hX : ConstantCoeffsZero X) (l : σ) : linearTerm X Y (MvPowerSeries.X l) = Y l := by
  simp only [linearTerm, formalPartialDeriv_X]
  rw [Finset.sum_eq_single l]
  · simp [subst_one_of_constantCoeffsZero hX]
  · intro b _ hb; simp [Ne.symm hb, subst_zero_of_constantCoeffsZero hX]
  · simp

lemma firstOrderRemainder_X (hX : ConstantCoeffsZero X) (hY : ConstantCoeffsZero Y) (l : σ) : firstOrderRemainder X Y (MvPowerSeries.X l) = 0 := by
  simp [firstOrderRemainder, linearTerm_X hX, subst_X hX.hasSubst, subst_X (hX.add hY).hasSubst]

lemma linearTerm_add (hX : ConstantCoeffsZero X) (G H : MvPowerSeries σ P) : linearTerm X Y (G + H) = linearTerm X Y G + linearTerm X Y H := by
  simp only [linearTerm, formalPartialDeriv_add, subst_add hX.hasSubst, add_mul, Finset.sum_add_distrib]

lemma firstOrderRemainder_add (hX : ConstantCoeffsZero X) (hY : ConstantCoeffsZero Y) (G H : MvPowerSeries σ P) :
    firstOrderRemainder X Y (G + H) = firstOrderRemainder X Y G + firstOrderRemainder X Y H := by
  simp only [firstOrderRemainder, linearTerm_add hX, subst_add hX.hasSubst, subst_add (hX.add hY).hasSubst]; ring

lemma linearTerm_smul (hX : ConstantCoeffsZero X) (c : P) (G : MvPowerSeries σ P) : linearTerm X Y (c • G) = c • linearTerm X Y G := by
  simp only [linearTerm, formalPartialDeriv_smul, subst_smul hX.hasSubst, Finset.smul_sum, smul_mul_assoc]

lemma firstOrderRemainder_smul (hX : ConstantCoeffsZero X) (hY : ConstantCoeffsZero Y) (c : P) (G : MvPowerSeries σ P) :
    firstOrderRemainder X Y (c • G) = c • firstOrderRemainder X Y G := by
  simp only [firstOrderRemainder, linearTerm_smul hX, subst_smul hX.hasSubst, subst_smul (hX.add hY).hasSubst, smul_sub]

lemma firstOrderRemainder_sum (hX : ConstantCoeffsZero X) (hY : ConstantCoeffsZero Y) {ι : Type*} (S : Finset ι) (G : ι → MvPowerSeries σ P) :
    firstOrderRemainder X Y (∑ i ∈ S, G i) = ∑ i ∈ S, firstOrderRemainder X Y (G i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [firstOrderRemainder, linearTerm, formalPartialDeriv_eq_pderiv, subst_zero_of_constantCoeffsZero hX, subst_zero_of_constantCoeffsZero (hX.add hY)]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, firstOrderRemainder_add hX hY, ih]

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma monomial_one_induction (Q : MvPowerSeries σ P → Prop) (h1 : Q 1) (hX : ∀ l, Q (X l))
    (hmul : ∀ G H, Q G → Q H → Q (G * H)) (I : σ →₀ ℕ) : Q (monomial I (1 : P)) := by
  induction I using Finsupp.induction_linear with
  | zero => rw [monomial_zero_one]; exact h1
  | add f g hf hg => rw [← mul_one (1 : P), ← monomial_mul_monomial]; exact hmul _ _ hf hg
  | single a b =>
    induction b with
    | zero => rw [Finsupp.single_zero, monomial_zero_one]; exact h1
    | succ b ih =>
      rw [Finsupp.single_add, ← mul_one (1 : P), ← monomial_mul_monomial, ← X_def]
      exact hmul _ _ ih (hX a)

variable {X Y : σ → PowerSeries P}

lemma weightedCoeffBounded_expansion_monomial {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hX0 : ConstantCoeffsZero X) (hY0 : ConstantCoeffsZero Y)
    (hX : ∀ l, WeightedCoeffBounded r (X l) 1) (hY : ∀ l, WeightedCoeffBounded r (Y l) δ) (I : σ →₀ ℕ) :
    WeightedCoeffBounded r (subst X (monomial I (1 : P))) 1 ∧ WeightedCoeffBounded r (subst (X + Y) (monomial I (1 : P))) 1 ∧
      WeightedCoeffBounded r (linearTerm X Y (monomial I (1 : P))) δ ∧ WeightedCoeffBounded r (firstOrderRemainder X Y (monomial I (1 : P))) (δ ^ 2) := by
  have hδ2 : 0 ≤ δ ^ 2 := by positivity
  apply monomial_one_induction (fun G => WeightedCoeffBounded r (subst X G) 1 ∧ WeightedCoeffBounded r (subst (X + Y) G) 1 ∧
      WeightedCoeffBounded r (linearTerm X Y G) δ ∧ WeightedCoeffBounded r (firstOrderRemainder X Y G) (δ ^ 2))
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [subst_one_of_constantCoeffsZero hX0]; exact weightedCoeffBounded_one
    · rw [subst_one_of_constantCoeffsZero (hX0.add hY0)]; exact weightedCoeffBounded_one
    · rw [linearTerm_one hX0]; exact weightedCoeffBounded_zero r hδ
    · rw [firstOrderRemainder_one hX0 hY0]; exact weightedCoeffBounded_zero r hδ2
  · intro l
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [subst_X hX0.hasSubst]; exact hX l
    · rw [subst_X (hX0.add hY0).hasSubst]; exact weightedCoeffBounded_add (hX l) ((hY l).mono hδ1) hr.le
    · rw [linearTerm_X hX0]; exact hY l
    · rw [firstOrderRemainder_X hX0 hY0]; exact weightedCoeffBounded_zero r hδ2
  · rintro G H ⟨g1, g2, g3, g4⟩ ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [subst_mul hX0.hasSubst]; simpa using weightedCoeffBounded_mul hr zero_le_one zero_le_one g1 h1
    · rw [subst_mul (hX0.add hY0).hasSubst]; simpa using weightedCoeffBounded_mul hr zero_le_one zero_le_one g2 h2
    · rw [linearTerm_mul hX0]
      exact weightedCoeffBounded_add (by simpa using weightedCoeffBounded_mul hr zero_le_one hδ g1 h3) (by simpa using weightedCoeffBounded_mul hr zero_le_one hδ h1 g3) hr.le
    · rw [firstOrderRemainder_mul hX0 hY0]
      have t1 : WeightedCoeffBounded r (subst X G * firstOrderRemainder X Y H) (δ ^ 2) := by simpa using weightedCoeffBounded_mul hr zero_le_one hδ2 g1 h4
      have t2 : WeightedCoeffBounded r (linearTerm X Y G * linearTerm X Y H) (δ ^ 2) := by simpa [sq] using weightedCoeffBounded_mul hr hδ hδ g3 h3
      have t3 : WeightedCoeffBounded r (linearTerm X Y G * firstOrderRemainder X Y H) (δ ^ 2) :=
        (weightedCoeffBounded_mul hr hδ hδ2 g3 h4).mono (by nlinarith)
      have t4 : WeightedCoeffBounded r (firstOrderRemainder X Y G * subst (X + Y) H) (δ ^ 2) := by simpa using weightedCoeffBounded_mul hr hδ2 zero_le_one g4 h2
      exact weightedCoeffBounded_add (weightedCoeffBounded_add (weightedCoeffBounded_add t1 t2 hr.le) t3 hr.le) t4 hr.le

lemma coeffVanishBelow_linearTerm_firstOrderRemainder_monomial {k : ℕ} (hX0 : ConstantCoeffsZero X) (hY0 : ConstantCoeffsZero Y) (hY : ∀ l, CoeffVanishBelow k (Y l)) (I : σ →₀ ℕ) :
    CoeffVanishBelow k (linearTerm X Y (monomial I (1 : P))) ∧ CoeffVanishBelow (2 * k) (firstOrderRemainder X Y (monomial I (1 : P))) := by
  apply monomial_one_induction (fun G => CoeffVanishBelow k (linearTerm X Y G) ∧ CoeffVanishBelow (2 * k) (firstOrderRemainder X Y G))
  · rw [linearTerm_one hX0, firstOrderRemainder_one hX0 hY0]; exact ⟨fun n _ => by simp, fun n _ => by simp⟩
  · intro l; rw [linearTerm_X hX0, firstOrderRemainder_X hX0 hY0]; exact ⟨hY l, fun n _ => by simp⟩
  · rintro G H ⟨g3, g4⟩ ⟨h3, h4⟩
    refine ⟨?_, ?_⟩
    · rw [linearTerm_mul hX0]
      exact coeffVanishBelow_add (by simpa using coeffVanishBelow_mul (coeffVanishBelow_zero _) h3) (by simpa using coeffVanishBelow_mul (coeffVanishBelow_zero _) g3)
    · rw [firstOrderRemainder_mul hX0 hY0]
      have t1 := coeffVanishBelow_mul (coeffVanishBelow_zero (subst X G)) h4
      have t2 := coeffVanishBelow_mul g3 h3
      have t3 := coeffVanishBelow_mul g3 h4
      have t4 := coeffVanishBelow_mul g4 (coeffVanishBelow_zero (subst (X + Y) H))
      rw [zero_add] at t1; rw [add_zero] at t4
      exact coeffVanishBelow_add (coeffVanishBelow_add (coeffVanishBelow_add t1 (t2.mono (by omega))) (t3.mono (by omega))) t4

lemma monomial_eq_smul_monomial_one (I : σ →₀ ℕ) (c : P) : monomial I c = c • monomial I (1 : P) := by
  rw [← LinearMap.map_smul, smul_eq_mul, mul_one]

lemma coeff_firstOrderRemainder_eq_coeff_sum (hX0 : ConstantCoeffsZero X) (hY0 : ConstantCoeffsZero Y) (G : MvPowerSeries σ P) (d : ℕ) :
    PowerSeries.coeff d (firstOrderRemainder X Y G) =
      PowerSeries.coeff d (∑ I ∈ multiIndicesDegreeLe σ d, coeff I G • firstOrderRemainder X Y (monomial I (1 : P))) := by
  set Gt : MvPowerSeries σ P := ∑ I ∈ multiIndicesDegreeLe σ d, monomial I (coeff I G) with hGt
  have hR : ∀ I : σ →₀ ℕ, I.degree ≤ d → coeff I (G - Gt) = 0 := by
    intro I hI
    rw [map_sub, hGt, map_sum, Finset.sum_eq_single I]
    · rw [coeff_monomial_same, sub_self]
    · intro J _ hJ; rw [coeff_monomial_ne (Ne.symm hJ)]
    · intro h; exact absurd (mem_multiIndicesDegreeLe.2 hI) h
  have hsplit : G = Gt + (G - Gt) := by ring
  have hT : firstOrderRemainder X Y Gt = ∑ I ∈ multiIndicesDegreeLe σ d, coeff I G • firstOrderRemainder X Y (monomial I (1 : P)) := by
    rw [hGt, firstOrderRemainder_sum hX0 hY0]
    exact Finset.sum_congr rfl fun I _ => by rw [monomial_eq_smul_monomial_one, firstOrderRemainder_smul hX0 hY0]
  have hOd : CoeffVanishBelow (d + 1) (firstOrderRemainder X Y (G - Gt)) := by
    have a1 : CoeffVanishBelow (d + 1) (subst (X + Y) (G - Gt)) :=
      coeffVanishBelow_subst_of_coeff_eq_zero (hX0.add hY0) fun I hI => hR I (by omega)
    have a2 : CoeffVanishBelow (d + 1) (subst X (G - Gt)) := coeffVanishBelow_subst_of_coeff_eq_zero hX0 fun I hI => hR I (by omega)
    have a3 : CoeffVanishBelow (d + 1) (linearTerm X Y (G - Gt)) := by
      refine coeffVanishBelow_sum _ _ fun l _ => coeffVanishBelow_mul ?_ (coeffVanishBelow_one_iff.2 (hY0 l))
      refine coeffVanishBelow_subst_of_coeff_eq_zero hX0 fun J hJ => ?_
      rw [coeff_formalPartialDeriv, hR _ (by rw [map_add]; simp; omega), mul_zero]
    exact coeffVanishBelow_sub (coeffVanishBelow_sub a1 a2) a3
  conv_lhs => rw [hsplit, firstOrderRemainder_add hX0 hY0, map_add, hOd d (Nat.lt_succ_self d), add_zero, hT]

lemma weightedCoeffBounded_firstOrderRemainder {r δ C : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hC : 0 ≤ C) (hX0 : ConstantCoeffsZero X) (hY0 : ConstantCoeffsZero Y)
    (hX : ∀ l, WeightedCoeffBounded r (X l) 1) (hY : ∀ l, WeightedCoeffBounded r (Y l) δ) {G : MvPowerSeries σ P}
    (hG : ∀ I, ‖coeff I G‖ ≤ C) : WeightedCoeffBounded r (firstOrderRemainder X Y G) (C * δ ^ 2) := by
  intro d
  rw [coeff_firstOrderRemainder_eq_coeff_sum hX0 hY0 G d]
  refine weightedCoeffBounded_sum _ hr.le (by positivity) _ (fun I _ => ?_) d
  rw [PowerSeries.smul_eq_C_mul]
  exact (weightedCoeffBounded_mul hr (norm_nonneg _) (by positivity) (weightedCoeffBounded_C (r := r) _)
    (weightedCoeffBounded_expansion_monomial hr hδ hδ1 hX0 hY0 hX hY I).2.2.2).mono (mul_le_mul_of_nonneg_right (hG I) (by positivity))

lemma coeffVanishBelow_two_mul_firstOrderRemainder {k : ℕ} (hX0 : ConstantCoeffsZero X) (hY0 : ConstantCoeffsZero Y) (hY : ∀ l, CoeffVanishBelow k (Y l)) (G : MvPowerSeries σ P) :
    CoeffVanishBelow (2 * k) (firstOrderRemainder X Y G) := by
  intro d hd
  rw [coeff_firstOrderRemainder_eq_coeff_sum hX0 hY0 G d, map_sum]
  exact Finset.sum_eq_zero fun I _ => by
    rw [PowerSeries.coeff_smul, (coeffVanishBelow_linearTerm_firstOrderRemainder_monomial hX0 hY0 hY I).2 d hd, smul_zero]

lemma coeff_zero_subst (hX0 : ConstantCoeffsZero X) (H : MvPowerSeries σ P) :
    PowerSeries.coeff 0 (subst X H) = coeff 0 H := by
  rw [coeff_subst_eq_sum_of_subset hX0 H 0 {0} (fun I hI => by
    rw [mem_multiIndicesDegreeLe, Nat.le_zero, Finsupp.degree_eq_zero_iff] at hI; simp [hI])]
  simp [monomialOfFamily_zero]

lemma coeff_linearTerm_of_le {k : ℕ} {Z : σ → PowerSeries P} (hX0 : ConstantCoeffsZero X) (hZ : ∀ l, CoeffVanishBelow k (Z l))
    (G : MvPowerSeries σ P) : ∀ j, j ≤ k → PowerSeries.coeff j (linearTerm X Z G) =
      if j = k then ∑ l, coeff (Finsupp.single l 1) G * PowerSeries.coeff k (Z l) else 0 := by
    intro j hj
    simp only [linearTerm, map_sum]
    split_ifs with hjk
    · subst hjk
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, j)]
      · rw [coeff_zero_subst hX0, coeff_formalPartialDeriv]; simp
      · rintro ⟨a, b⟩ hab hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
        have : b < j := by
          rcases Nat.eq_zero_or_pos a with h | h
          · subst h; simp at hab; exact absurd (by simp [hab]) hne
          · omega
        simp [hZ l b this]
      · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)) h
    · refine Finset.sum_eq_zero fun l _ => ?_
      rw [PowerSeries.coeff_mul]
      exact Finset.sum_eq_zero fun x hx => by
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rw [hZ l x.2 (by omega), mul_zero]

lemma coeffVanishBelow_subst_add_sub_and_coeff_eq_sum {k : ℕ} (hk : 1 ≤ k) {Z : σ → PowerSeries P} (hX0 : ConstantCoeffsZero X) (hZ0 : ConstantCoeffsZero Z)
    (hZ : ∀ l, CoeffVanishBelow k (Z l)) (G : MvPowerSeries σ P) :
    CoeffVanishBelow k (subst (X + Z) G - subst X G) ∧
      PowerSeries.coeff k (subst (X + Z) G - subst X G) =
        ∑ l, coeff (Finsupp.single l 1) G * PowerSeries.coeff k (Z l) := by
  have e : subst (X + Z) G - subst X G = linearTerm X Z G + firstOrderRemainder X Z G := by simp only [firstOrderRemainder]; ring
  have hT := coeffVanishBelow_two_mul_firstOrderRemainder hX0 hZ0 hZ G
  have hL := coeff_linearTerm_of_le hX0 hZ G
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [e, map_add, hL j hj.le, if_neg hj.ne, hT j (by omega), add_zero]
  · rw [e, map_add, hL k le_rfl, if_pos rfl, hT k (by omega), add_zero]

theorem eq_of_subst_eq_of_det_ne_zero {β : σ → MvPowerSeries σ P}
    (hdet : (Matrix.of fun m l => coeff (Finsupp.single l 1) (β m)).det ≠ 0) {X' : σ → PowerSeries P}
    (hX0 : ConstantCoeffsZero X) (hX'0 : ConstantCoeffsZero X') (h : ∀ m, subst X (β m) = subst X' (β m)) : X = X' := by
  have key : ∀ k, ∀ l, CoeffVanishBelow (k + 1) (X' l - X l) := by
    intro k
    induction k with
    | zero => intro l; rw [coeffVanishBelow_one_iff, map_sub, hX0 l, hX'0 l, sub_zero]
    | succ k ih =>
      set Z : σ → PowerSeries P := X' - X with hZdef
      have hZ0 : ConstantCoeffsZero Z := fun l => by simp [hZdef, hX0 l, hX'0 l]
      have hXZ : X + Z = X' := by rw [hZdef]; abel
      have hv : (Matrix.of fun m l => coeff (Finsupp.single l 1) (β m)).mulVec
          (fun l => PowerSeries.coeff (k + 1) (Z l)) = 0 := by
        funext m
        have := (coeffVanishBelow_subst_add_sub_and_coeff_eq_sum (Nat.succ_pos k) hX0 hZ0 ih (β m)).2
        rw [hXZ, h m, sub_self, map_zero] at this
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
        exact this.symm
      have hv0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hv
      intro l n hn
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | hn
      · exact ih l n hn
      · subst hn; exact congr_fun hv0 l
  funext l; ext n
  have := key n l n (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero] at this
  exact this.symm

end

end Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution

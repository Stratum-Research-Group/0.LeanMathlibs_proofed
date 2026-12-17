import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.MonomialSubstitution
open MvPowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ArcZeroSet
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma coeff_pderiv (l : σ) (G : MvPowerSeries σ P) (J : σ →₀ ℕ) :
    coeff J (pairing l G) = ((J l + 1 : ℕ) : P) * coeff (J + Finsupp.single l 1) G := rfl

lemma pderiv_eq (l : σ) (G : MvPowerSeries σ P) : pairing l G = MvPowerSeries.pderiv (R := P) l G := by
  ext I; rw [MvPowerSeries.coeff_pderiv, coeff_pderiv]; push_cast; ring

lemma pderiv_mul (l : σ) (G H : MvPowerSeries σ P) : pairing l (G * H) = G * pairing l H + H * pairing l G := by
  rw [pderiv_eq, pderiv_eq, pderiv_eq, Derivation.leibniz, smul_eq_mul, smul_eq_mul]

lemma pderiv_add (l : σ) (G H : MvPowerSeries σ P) : pairing l (G + H) = pairing l G + pairing l H := by
  rw [pderiv_eq, pderiv_eq, pderiv_eq, map_add]

lemma pderiv_smul (l : σ) (c : P) (G : MvPowerSeries σ P) : pairing l (c • G) = c • pairing l G := by
  rw [pderiv_eq, pderiv_eq, Derivation.map_smul]

lemma pderiv_one (l : σ) : pairing l (1 : MvPowerSeries σ P) = 0 := by rw [pderiv_eq, MvPowerSeries.pderiv_one]

lemma pderiv_X (l l' : σ) : pairing l (X l' : MvPowerSeries σ P) = if l' = l then 1 else 0 := by
  rw [pderiv_eq, MvPowerSeries.pderiv_X, Pi.single_apply]

lemma norm_coeff_pderiv_le {C : ℝ} (l : σ) {G : MvPowerSeries σ P} (hG : ∀ I, ‖coeff I G‖ ≤ C) (J : σ →₀ ℕ) :
    ‖coeff J (pairing l G)‖ ≤ C := by
  rw [coeff_pderiv, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one P _)).trans (hG _)

lemma zeroSet.add {X Y : σ → PowerSeries P} (hX : zeroSet X) (hY : zeroSet Y) : zeroSet (X + Y) := fun s => by
  simp [Pi.add_apply, map_add, hX s, hY s]

lemma subst_one {X : σ → PowerSeries P} (hX : zeroSet X) : subst X (1 : MvPowerSeries σ P) = 1 := by
  rw [← coe_substAlgHom hX.hasSubst, map_one]

lemma subst_zero {X : σ → PowerSeries P} (hX : zeroSet X) : subst X (0 : MvPowerSeries σ P) = 0 := by
  rw [← coe_substAlgHom hX.hasSubst, map_zero]

noncomputable def linearPart (X Y : σ → PowerSeries P) (G : MvPowerSeries σ P) : PowerSeries P :=
  ∑ l, subst X (pairing l G) * Y l

noncomputable def taylorExpansion (X Y : σ → PowerSeries P) (G : MvPowerSeries σ P) : PowerSeries P :=
  subst (X + Y) G - subst X G - linearPart X Y G

variable {X Y : σ → PowerSeries P}

lemma linearPart_mul (hX : zeroSet X) (G H : MvPowerSeries σ P) :
    linearPart X Y (G * H) = subst X G * linearPart X Y H + subst X H * linearPart X Y G := by
  simp only [linearPart, pderiv_mul, subst_add hX.hasSubst, subst_mul hX.hasSubst, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

lemma taylor_mul (hX : zeroSet X) (hY : zeroSet Y) (G H : MvPowerSeries σ P) :
    taylorExpansion X Y (G * H) = subst X G * taylorExpansion X Y H + linearPart X Y G * linearPart X Y H + linearPart X Y G * taylorExpansion X Y H +
      taylorExpansion X Y G * subst (X + Y) H := by
  simp only [taylorExpansion, linearPart_mul hX, subst_mul hX.hasSubst, subst_mul (hX.add hY).hasSubst]
  ring

lemma linearPart_one (hX : zeroSet X) : linearPart X Y (1 : MvPowerSeries σ P) = 0 := by
  simp [linearPart, pderiv_one, subst_zero hX]

lemma taylor_one (hX : zeroSet X) (hY : zeroSet Y) : taylorExpansion X Y (1 : MvPowerSeries σ P) = 0 := by
  simp [taylorExpansion, linearPart_one hX, subst_one hX, subst_one (hX.add hY)]

lemma linearPart_X (hX : zeroSet X) (l : σ) : linearPart X Y (MvPowerSeries.X l) = Y l := by
  simp only [linearPart, pderiv_X]
  rw [Finset.sum_eq_single l]
  · simp [subst_one hX]
  · intro b _ hb; simp [Ne.symm hb, subst_zero hX]
  · simp

lemma taylor_X (hX : zeroSet X) (hY : zeroSet Y) (l : σ) : taylorExpansion X Y (MvPowerSeries.X l) = 0 := by
  simp [taylorExpansion, linearPart_X hX, subst_X hX.hasSubst, subst_X (hX.add hY).hasSubst]

lemma linearPart_add (hX : zeroSet X) (G H : MvPowerSeries σ P) : linearPart X Y (G + H) = linearPart X Y G + linearPart X Y H := by
  simp only [linearPart, pderiv_add, subst_add hX.hasSubst, add_mul, Finset.sum_add_distrib]

lemma taylor_add (hX : zeroSet X) (hY : zeroSet Y) (G H : MvPowerSeries σ P) :
    taylorExpansion X Y (G + H) = taylorExpansion X Y G + taylorExpansion X Y H := by
  simp only [taylorExpansion, linearPart_add hX, subst_add hX.hasSubst, subst_add (hX.add hY).hasSubst]; ring

lemma linearPart_smul (hX : zeroSet X) (c : P) (G : MvPowerSeries σ P) : linearPart X Y (c • G) = c • linearPart X Y G := by
  simp only [linearPart, pderiv_smul, subst_smul hX.hasSubst, Finset.smul_sum, smul_mul_assoc]

lemma taylor_smul (hX : zeroSet X) (hY : zeroSet Y) (c : P) (G : MvPowerSeries σ P) :
    taylorExpansion X Y (c • G) = c • taylorExpansion X Y G := by
  simp only [taylorExpansion, linearPart_smul hX, subst_smul hX.hasSubst, subst_smul (hX.add hY).hasSubst, smul_sub]

lemma taylor_sum (hX : zeroSet X) (hY : zeroSet Y) {ι : Type*} (S : Finset ι) (G : ι → MvPowerSeries σ P) :
    taylorExpansion X Y (∑ i ∈ S, G i) = ∑ i ∈ S, taylorExpansion X Y (G i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [taylorExpansion, linearPart, pderiv_eq, subst_zero hX, subst_zero (hX.add hY)]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, taylor_add hX hY, ih]

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma induction_on_monomial (Q : MvPowerSeries σ P → Prop) (h1 : Q 1) (hX : ∀ l, Q (X l))
    (hmul : ∀ G H, Q G → Q H → Q (G * H)) (I : σ →₀ ℕ) : Q (MvPowerSeries.monomial I (1 : P)) := by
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

lemma good_of_norm {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hX0 : zeroSet X) (hY0 : zeroSet Y)
    (hX : ∀ l, bound r (X l) 1) (hY : ∀ l, bound r (Y l) δ) (I : σ →₀ ℕ) :
    bound r (subst X (MvPowerSeries.monomial I (1 : P))) 1 ∧ bound r (subst (X + Y) (MvPowerSeries.monomial I (1 : P))) 1 ∧
      bound r (linearPart X Y (MvPowerSeries.monomial I (1 : P))) δ ∧ bound r (taylorExpansion X Y (MvPowerSeries.monomial I (1 : P))) (δ ^ 2) := by
  have hδ2 : 0 ≤ δ ^ 2 := by positivity
  apply induction_on_monomial (fun G => bound r (subst X G) 1 ∧ bound r (subst (X + Y) G) 1 ∧
      bound r (linearPart X Y G) δ ∧ bound r (taylorExpansion X Y G) (δ ^ 2))
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [subst_one hX0]; exact bound_one
    · rw [subst_one (hX0.add hY0)]; exact bound_one
    · rw [linearPart_one hX0]; exact bound_zero r hδ
    · rw [taylor_one hX0 hY0]; exact bound_zero r hδ2
  · intro l
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [subst_X hX0.hasSubst]; exact hX l
    · rw [subst_X (hX0.add hY0).hasSubst]; exact bound_add (hX l) ((hY l).mono hδ1) hr.le
    · rw [linearPart_X hX0]; exact hY l
    · rw [taylor_X hX0 hY0]; exact bound_zero r hδ2
  · rintro G H ⟨g1, g2, g3, g4⟩ ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [subst_mul hX0.hasSubst]; simpa using bound_mul hr zero_le_one zero_le_one g1 h1
    · rw [subst_mul (hX0.add hY0).hasSubst]; simpa using bound_mul hr zero_le_one zero_le_one g2 h2
    · rw [linearPart_mul hX0]
      exact bound_add (by simpa using bound_mul hr zero_le_one hδ g1 h3)
        (by simpa using bound_mul hr zero_le_one hδ h1 g3) hr.le
    · rw [taylor_mul hX0 hY0]
      have t1 : bound r (subst X G * taylorExpansion X Y H) (δ ^ 2) := by
        simpa using bound_mul hr zero_le_one hδ2 g1 h4
      have t2 : bound r (linearPart X Y G * linearPart X Y H) (δ ^ 2) := by
        simpa [sq] using bound_mul hr hδ hδ g3 h3
      have t3 : bound r (linearPart X Y G * taylorExpansion X Y H) (δ ^ 2) :=
        (bound_mul hr hδ hδ2 g3 h4).mono (by nlinarith)
      have t4 : bound r (taylorExpansion X Y G * subst (X + Y) H) (δ ^ 2) := by
        simpa using bound_mul hr hδ2 zero_le_one g4 h2
      exact bound_add (bound_add (bound_add t1 t2 hr.le) t3 hr.le) t4 hr.le

lemma good_order {k : ℕ} (hX0 : zeroSet X) (hY0 : zeroSet Y) (hY : ∀ l, order k (Y l)) (I : σ →₀ ℕ) :
    order k (linearPart X Y (MvPowerSeries.monomial I (1 : P))) ∧ order (2 * k) (taylorExpansion X Y (MvPowerSeries.monomial I (1 : P))) := by
  apply induction_on_monomial (fun G => order k (linearPart X Y G) ∧ order (2 * k) (taylorExpansion X Y G))
  · rw [linearPart_one hX0, taylor_one hX0 hY0]; exact ⟨fun n _ => by simp, fun n _ => by simp⟩
  · intro l; rw [linearPart_X hX0, taylor_X hX0 hY0]; exact ⟨hY l, fun n _ => by simp⟩
  · rintro G H ⟨g3, g4⟩ ⟨h3, h4⟩
    refine ⟨?_, ?_⟩
    · rw [linearPart_mul hX0]
      exact order_add (by simpa using order_mul (zero_le_order _) h3)
        (by simpa using order_mul (zero_le_order _) g3)
    · rw [taylor_mul hX0 hY0]
      have t1 := order_mul (zero_le_order (subst X G)) h4
      have t2 := order_mul g3 h3
      have t3 := order_mul g3 h4
      have t4 := order_mul g4 (zero_le_order (subst (X + Y) H))
      rw [zero_add] at t1; rw [add_zero] at t4
      exact order_add (order_add (order_add t1 (t2.mono (by omega))) (t3.mono (by omega))) t4

lemma monomial_eq_smul (I : σ →₀ ℕ) (c : P) : MvPowerSeries.monomial I c = c • MvPowerSeries.monomial I (1 : P) := by
  rw [← LinearMap.map_smul, smul_eq_mul, mul_one]

lemma coeff_taylor_local (hX0 : zeroSet X) (hY0 : zeroSet Y) (G : MvPowerSeries σ P) (d : ℕ) :
    PowerSeries.coeff d (taylorExpansion X Y G) =
      PowerSeries.coeff d (∑ I ∈ substitution σ d, coeff I G • taylorExpansion X Y (MvPowerSeries.monomial I (1 : P))) := by
  set Gt : MvPowerSeries σ P := ∑ I ∈ substitution σ d, MvPowerSeries.monomial I (coeff I G) with hGt
  have hR : ∀ I : σ →₀ ℕ, I.degree ≤ d → coeff I (G - Gt) = 0 := by
    intro I hI
    rw [map_sub, hGt, map_sum, Finset.sum_eq_single I]
    · rw [coeff_monomial_same, sub_self]
    · intro J _ hJ; rw [coeff_monomial_ne (Ne.symm hJ)]
    · intro h; exact absurd (mem_degreeSet.2 hI) h
  have hsplit : G = Gt + (G - Gt) := by ring
  have hT : taylorExpansion X Y Gt = ∑ I ∈ substitution σ d, coeff I G • taylorExpansion X Y (MvPowerSeries.monomial I (1 : P)) := by
    rw [hGt, taylor_sum hX0 hY0]
    exact Finset.sum_congr rfl fun I _ => by rw [monomial_eq_smul, taylor_smul hX0 hY0]
  have hOd : order (d + 1) (taylorExpansion X Y (G - Gt)) := by
    have a1 : order (d + 1) (subst (X + Y) (G - Gt)) :=
      order_subst_of_order_le (hX0.add hY0) fun I hI => hR I (by omega)
    have a2 : order (d + 1) (subst X (G - Gt)) := order_subst_of_order_le hX0 fun I hI => hR I (by omega)
    have a3 : order (d + 1) (linearPart X Y (G - Gt)) := by
      refine order_sum _ _ fun l _ => order_mul ?_ (order_eq_one_iff.2 (hY0 l))
      refine order_subst_of_order_le hX0 fun J hJ => ?_
      rw [coeff_pderiv, hR _ (by rw [map_add]; simp; omega), mul_zero]
    exact order_sub (order_sub a1 a2) a3
  conv_lhs => rw [hsplit, taylor_add hX0 hY0, map_add, hOd d (Nat.lt_succ_self d), add_zero, hT]

lemma norm_taylor_le {r δ C : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hC : 0 ≤ C) (hX0 : zeroSet X) (hY0 : zeroSet Y)
    (hX : ∀ l, bound r (X l) 1) (hY : ∀ l, bound r (Y l) δ) {G : MvPowerSeries σ P}
    (hG : ∀ I, ‖coeff I G‖ ≤ C) : bound r (taylorExpansion X Y G) (C * δ ^ 2) := by
  intro d
  rw [coeff_taylor_local hX0 hY0 G d]
  refine bound_sum _ hr.le (by positivity) _ (fun I _ => ?_) d
  rw [PowerSeries.smul_eq_C_mul]
  exact (bound_mul hr (norm_nonneg _) (by positivity) (bound_C (r := r) _)
    (good_of_norm hr hδ hδ1 hX0 hY0 hX hY I).2.2.2).mono
      (mul_le_mul_of_nonneg_right (hG I) (by positivity))

lemma order_taylor {k : ℕ} (hX0 : zeroSet X) (hY0 : zeroSet Y) (hY : ∀ l, order k (Y l)) (G : MvPowerSeries σ P) :
    order (2 * k) (taylorExpansion X Y G) := by
  intro d hd
  rw [coeff_taylor_local hX0 hY0 G d, map_sum]
  exact Finset.sum_eq_zero fun I _ => by
    rw [PowerSeries.coeff_smul, (good_order hX0 hY0 hY I).2 d hd, smul_zero]

lemma coeff_zero_subst (hX0 : zeroSet X) (H : MvPowerSeries σ P) :
    PowerSeries.coeff 0 (subst X H) = coeff 0 H := by
  rw [coeff_subst_eq_finsum hX0 H 0 {0} (fun I hI => by
    rw [mem_degreeSet, Nat.le_zero, Finsupp.degree_eq_zero_iff] at hI; simp [hI])]
  simp [monomial_zero]

lemma linearPart_local {k : ℕ} {Z : σ → PowerSeries P} (hX0 : zeroSet X) (hZ : ∀ l, order k (Z l))
    (G : MvPowerSeries σ P) : ∀ j, j ≤ k → PowerSeries.coeff j (linearPart X Z G) =
      if j = k then ∑ l, coeff (Finsupp.single l 1) G * PowerSeries.coeff k (Z l) else 0 := by
    intro j hj
    simp only [linearPart, map_sum]
    split_ifs with hjk
    · subst hjk
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, j)]
      · rw [coeff_zero_subst hX0, coeff_pderiv]; simp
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

lemma first_order_approximation {k : ℕ} (hk : 1 ≤ k) {Z : σ → PowerSeries P} (hX0 : zeroSet X) (hZ0 : zeroSet Z)
    (hZ : ∀ l, order k (Z l)) (G : MvPowerSeries σ P) :
    order k (subst (X + Z) G - subst X G) ∧
      PowerSeries.coeff k (subst (X + Z) G - subst X G) =
        ∑ l, coeff (Finsupp.single l 1) G * PowerSeries.coeff k (Z l) := by
  have e : subst (X + Z) G - subst X G = linearPart X Z G + taylorExpansion X Z G := by simp only [taylorExpansion]; ring
  have hT := order_taylor hX0 hZ0 hZ G
  have hL := linearPart_local hX0 hZ G
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [e, map_add, hL j hj.le, if_neg hj.ne, hT j (by omega), add_zero]
  · rw [e, map_add, hL k le_rfl, if_pos rfl, hT k (by omega), add_zero]

theorem subst_injective {β : σ → MvPowerSeries σ P}
    (hdet : (Matrix.of fun m l => coeff (Finsupp.single l 1) (β m)).det ≠ 0) {X' : σ → PowerSeries P}
    (hX0 : zeroSet X) (hX'0 : zeroSet X') (h : ∀ m, subst X (β m) = subst X' (β m)) : X = X' := by
  have key : ∀ k, ∀ l, order (k + 1) (X' l - X l) := by
    intro k
    induction k with
    | zero => intro l; rw [order_eq_one_iff, map_sub, hX0 l, hX'0 l, sub_zero]
    | succ k ih =>
      set Z : σ → PowerSeries P := X' - X with hZdef
      have hZ0 : zeroSet Z := fun l => by simp [hZdef, hX0 l, hX'0 l]
      have hXZ : X + Z = X' := by rw [hZdef]; abel
      have hv : (Matrix.of fun m l => coeff (Finsupp.single l 1) (β m)).mulVec
          (fun l => PowerSeries.coeff (k + 1) (Z l)) = 0 := by
        funext m
        have := (first_order_approximation (Nat.succ_pos k) hX0 hZ0 ih (β m)).2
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

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ArcZeroSet

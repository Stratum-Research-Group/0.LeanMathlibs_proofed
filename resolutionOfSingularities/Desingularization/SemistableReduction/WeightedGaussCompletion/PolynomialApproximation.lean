import Desingularization.SemistableReduction.WeightedGaussCompletion.TaylorSubstitution
import Desingularization.CompleteValuedFields.EvalTsum
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AffinoidFrames MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.PerfectSubfieldTaylorSubstitution

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_prod_sub_prod_le {ι : Type*} (T : Finset ι) (a b : ι → P) {δ : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) (hab : ∀ i, ‖a i - b i‖ ≤ δ) :
    ‖∏ i ∈ T, a i - ∏ i ∈ T, b i‖ ≤ δ ∧ ‖∏ i ∈ T, a i‖ ≤ 1 ∧ ‖∏ i ∈ T, b i‖ ≤ 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [hδ]
  | insert x T hx ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    refine ⟨?_, ?_, ?_⟩
    · have : a x * ∏ i ∈ T, a i - b x * ∏ i ∈ T, b i =
          a x * (∏ i ∈ T, a i - ∏ i ∈ T, b i) + (a x - b x) * ∏ i ∈ T, b i := by ring
      rw [this]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]; nlinarith [norm_nonneg (a x), norm_nonneg (∏ i ∈ T, a i - ∏ i ∈ T, b i), ha x]
      · rw [norm_mul]; nlinarith [norm_nonneg (a x - b x), norm_nonneg (∏ i ∈ T, b i), hab x]
    · rw [norm_mul]; nlinarith [norm_nonneg (a x), norm_nonneg (∏ i ∈ T, a i), ha x]
    · rw [norm_mul]; nlinarith [norm_nonneg (b x), norm_nonneg (∏ i ∈ T, b i), hb x]

lemma norm_pow_sub_pow_le {x y : P} {δ : ℝ} (hδ : 0 ≤ δ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hxy : ‖x - y‖ ≤ δ)
    (e : ℕ) : ‖x ^ e - y ^ e‖ ≤ δ ∧ ‖x ^ e‖ ≤ 1 ∧ ‖y ^ e‖ ≤ 1 := by
  have := norm_prod_sub_prod_le (Finset.range e) (fun _ => x) (fun _ => y) hδ (fun _ => hx) (fun _ => hy)
    (fun _ => hxy)
  simpa [Finset.prod_const] using this

lemma norm_monomial_sub_le {σ : Type*} (I : σ →₀ ℕ) (a b : σ → P) {δ : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) (hab : ∀ i, ‖a i - b i‖ ≤ δ) :
    ‖(I.prod fun s e => a s ^ e) - I.prod fun s e => b s ^ e‖ ≤ δ ∧
      ‖I.prod fun s e => a s ^ e‖ ≤ 1 ∧ ‖I.prod fun s e => b s ^ e‖ ≤ 1 :=
  norm_prod_sub_prod_le I.support (fun s => a s ^ I s) (fun s => b s ^ I s) hδ
    (fun s => (norm_pow_sub_pow_le hδ (ha s) (hb s) (hab s) _).2.1)
    (fun s => (norm_pow_sub_pow_le hδ (ha s) (hb s) (hab s) _).2.2)
    (fun s => (norm_pow_sub_pow_le hδ (ha s) (hb s) (hab s) _).1)

lemma norm_eval_sub_eval_le {σ : Type*} (G : MvPolynomial σ P) (hG : ∀ I, ‖G.coeff I‖ ≤ 1) (a b : σ → P)
    {δ : ℝ} (hδ : 0 ≤ δ) (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) (hab : ∀ i, ‖a i - b i‖ ≤ δ) :
    ‖MvPolynomial.eval a G - MvPolynomial.eval b G‖ ≤ δ := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hδ fun I _ => ?_
  rw [← mul_sub, norm_mul]
  have := (norm_monomial_sub_le I a b hδ ha hb hab).1
  simp only [Finsupp.prod] at this
  nlinarith [norm_nonneg (G.coeff I), hG I,
    norm_nonneg ((∏ i ∈ I.support, a i ^ I i) - ∏ i ∈ I.support, b i ^ I i)]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ} {T : TangentSetting p η n n' j}

lemma exists_mvPolynomial_norm_sub_eval₂_le_half (F : OrthonormalFlagFrame T) {y : P} (hy : y ∈ T.adjoinClosure) (hy1 : ‖y‖ ≤ 1) :
    ∃ Q : MvPolynomial (Fin F.M) T.K', (∀ I, ‖((Q.coeff I : T.K') : P)‖ ≤ 1) ∧
      ‖y - MvPolynomial.eval₂ T.K'.subtype F.x Q‖ ≤ 1 / 2 := by
  classical
  obtain ⟨c, hcr, hcK, hcy⟩ := F.aff y hy
  have hc1 : ∀ I, ‖coeff I c‖ ≤ 1 := fun I => (hcK I).2.trans hy1
  set S := (hcr (1 / 2) (by norm_num)).toFinset with hS
  let Q : MvPolynomial (Fin F.M) T.K' :=
    ∑ I ∈ S, MvPolynomial.monomial I ⟨coeff I c, (hcK I).1⟩
  have hQc : ∀ I, Q.coeff I = if I ∈ S then ⟨coeff I c, (hcK I).1⟩ else 0 := by
    intro I
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
  refine ⟨Q, fun I => ?_, ?_⟩
  · rw [hQc]; split_ifs
    · exact hc1 I
    · simp
  have hx := F.x_le
  set tm : (Fin F.M →₀ ℕ) → P := fun I => coeff I c * I.prod fun m e => F.x m ^ e with htm
  have htm_le : ∀ I, ‖tm I‖ ≤ ‖coeff I c‖ := by
    intro I
    rw [htm, norm_mul]
    have := (norm_monomial_sub_le I F.x (fun _ => 0) zero_le_one hx (fun _ => by simp)
      (fun i => by simpa using hx i)).2.1
    nlinarith [norm_nonneg (coeff I c)]
  have hsum : Summable tm := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_of_finite_setOf_le_norm fun ε hε =>
    (hcr ε hε).subset fun I hI => (show ε ≤ ‖tm I‖ from hI).trans (htm_le I)
  have hQx : MvPolynomial.eval₂ T.K'.subtype F.x Q = ∑ I ∈ S, tm I := by
    simp only [Q, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial, tm]
    rfl
  have hy' : y = ∑' I, tm I := hcy.symm
  rw [hQx, hy', ← hsum.sum_add_tsum_compl (s := S), add_sub_cancel_left]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (by norm_num) fun I => ?_
  have hI : (I : Fin F.M →₀ ℕ) ∉ S := I.2
  have hI' : ¬ (1 / 2 ≤ ‖coeff (I : Fin F.M →₀ ℕ) c‖) := fun h => hI ((Set.Finite.mem_toFinset _).2 h)
  have hI := lt_of_not_ge hI'
  exact (htm_le I).trans hI.le

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_coeff_le_norm_eval₂_of_norm_sub_le_half {i : ℕ} (K' : Subfield P) (W Z : Fin i → P) (hW : ∀ l, ‖W l‖ ≤ 1)
    (hWZ : ∀ l, ‖Z l - W l‖ ≤ 1 / 2)
    (H : ∀ (G : MvPolynomial (Fin i) K') β, ‖((G.coeff β : K') : P)‖ ≤ ‖MvPolynomial.eval₂ K'.subtype W G‖) :
    ∀ (G : MvPolynomial (Fin i) K') β, ‖((G.coeff β : K') : P)‖ ≤ ‖MvPolynomial.eval₂ K'.subtype Z G‖ := by
  classical
  intro G β
  by_cases hG : G = 0
  · subst hG; simp
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hG
  obtain ⟨β₀, hβ₀, hmax⟩ := G.support.exists_max_image (fun I => ‖((G.coeff I : K') : P)‖)
    ⟨d, MvPolynomial.mem_support_iff.2 hd⟩
  have hmax' : ∀ I, ‖((G.coeff I : K') : P)‖ ≤ ‖((G.coeff β₀ : K') : P)‖ := by
    intro I
    by_cases hI : I ∈ G.support
    · exact hmax I hI
    · rw [MvPolynomial.notMem_support_iff.1 hI]; simp
  set c₀ := G.coeff β₀ with hc₀
  have hc0 : c₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hβ₀
  have hc0' : (c₀ : P) ≠ 0 := fun h => hc0 (Subtype.ext h)
  set G' := MvPolynomial.C c₀⁻¹ * G with hG'
  set g := MvPolynomial.map K'.subtype G' with hg
  have hgc : ∀ I, ‖g.coeff I‖ ≤ 1 := by
    intro I
    rw [hg, MvPolynomial.coeff_map, hG', MvPolynomial.coeff_C_mul]
    simp only [Subfield.coe_subtype, Subfield.coe_mul, Subfield.coe_inv, norm_mul, norm_inv]
    rw [inv_mul_le_iff₀ (norm_pos_iff.2 hc0'), mul_one]
    exact hmax' I
  have hW1 := H G' β₀
  have hcoef : ((G'.coeff β₀ : K') : P) = 1 := by
    rw [hG', MvPolynomial.coeff_C_mul]
    simp only [Subfield.coe_mul, Subfield.coe_inv]
    exact inv_mul_cancel₀ hc0'
  rw [hcoef, norm_one, MvPolynomial.eval₂_eq_eval_map, ← hg] at hW1
  have hZ : ∀ l, ‖Z l‖ ≤ 1 := by
    intro l
    calc ‖Z l‖ = ‖(Z l - W l) + W l‖ := by ring_nf
      _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := max_le ((hWZ l).trans (by norm_num)) (hW l)
  have hd := norm_eval_sub_eval_le g hgc Z W (by norm_num) hZ hW hWZ
  have hZ1 : 1 ≤ ‖MvPolynomial.eval Z g‖ := by
    by_contra hlt
    push_neg at hlt
    have : ‖MvPolynomial.eval W g‖ < 1 := by
      calc ‖MvPolynomial.eval W g‖ = ‖MvPolynomial.eval Z g - (MvPolynomial.eval Z g - MvPolynomial.eval W g)‖ := by
            ring_nf
        _ ≤ max ‖MvPolynomial.eval Z g‖ ‖MvPolynomial.eval Z g - MvPolynomial.eval W g‖ := by
            rw [sub_eq_add_neg (MvPolynomial.eval Z g)]
            exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg])
        _ < 1 := max_lt hlt (lt_of_le_of_lt hd (by norm_num))
    linarith
  have hGG : G = MvPolynomial.C c₀ * G' := by
    rw [hG', ← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hc0, MvPolynomial.C_1, one_mul]
  have : MvPolynomial.eval₂ K'.subtype Z G = c₀ * MvPolynomial.eval Z g := by
    conv_lhs => rw [hGG]
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_eq_eval_map, ← hg]
    rfl
  rw [this, norm_mul]
  calc ‖((G.coeff β : K') : P)‖ ≤ ‖(c₀ : P)‖ := hmax' β
    _ ≤ ‖(c₀ : P)‖ * ‖MvPolynomial.eval Z g‖ := le_mul_of_one_le_right (norm_nonneg _) hZ1
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : DiscQuotientKind}
  (Y : LevelData p η t j hj κ)

lemma norm_coeff_le_norm_eval₂_constantTerms (ys : Fin (n - j) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P)
    (hys : ∀ (G : MvPolynomial (Fin (n - j)) P) I, ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval ys G))
    (W : Fin (n - j) → Y.T.KK) (hW : ∀ l, taylorSubst Y (W l) = ys l) :
    ∀ (G : MvPolynomial (Fin (n - j)) Y.T.K') β,
      ‖((G.coeff β : Y.T.K') : P)‖ ≤ ‖MvPolynomial.eval₂ Y.T.K'.subtype (fun l => (W l : P)) G‖ := by
  intro G β
  let ι : Y.T.K' →+* Y.T.KK := Subfield.inclusion Y.T.le₂
  set w := MvPolynomial.eval₂ ι W G with hw
  have h1 := hys (MvPolynomial.map Y.T.K'.subtype G) β
  rw [MvPolynomial.coeff_map] at h1
  have h2 : MvPolynomial.aeval ys (MvPolynomial.map Y.T.K'.subtype G) = taylorSubst Y w := by
    rw [hw, MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    congr 1
    · ext c
      simp only [RingHom.coe_comp, Function.comp_apply]
      rw [show ι c = ⟨c, Y.T.le₂ c.2⟩ from rfl, taylorSubst_coeffField]
      rfl
    · funext l; exact (hW l).symm
  have h3 : Desingularization.NonarchimedeanAnalysis.supNorm (taylorSubst Y w) ≤ ‖w‖ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (norm_coeff_taylorSubst_le Y w)
  have h4 : ((w : Y.T.KK) : P) = MvPolynomial.eval₂ Y.T.K'.subtype (fun l => (W l : P)) G := by
    rw [hw, show ((MvPolynomial.eval₂ ι W G : Y.T.KK) : P) = Y.T.KK.subtype (MvPolynomial.eval₂ ι W G) from rfl,
      MvPolynomial.eval₂_comp_left]
    rfl
  rw [← h4]
  exact h1.trans (h2 ▸ h3)
end

end Desingularization.SemistableReduction.AdditivePolynomials.PerfectSubfieldTaylorSubstitution

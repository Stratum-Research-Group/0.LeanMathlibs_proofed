import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.SubstitutionAutomorphism
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TangentComparison

section
variable {ι : Type} {R : Type u} [CommRing R]

def order (d : ℕ) (g : MvPowerSeries ι R) : Prop := ∀ J : ι →₀ ℕ, J.degree < d → coeff J g = 0

lemma order.mono {d e : ℕ} {g : MvPowerSeries ι R} (h : order d g) (he : e ≤ d) : order e g :=
  fun J hJ => h J (lt_of_lt_of_le hJ he)

lemma order_zero (d : ℕ) : order d (0 : MvPowerSeries ι R) := fun J _ => by simp

lemma order.add {d : ℕ} {f g : MvPowerSeries ι R} (hf : order d f) (hg : order d g) : order d (f + g) :=
  fun J hJ => by rw [map_add, hf J hJ, hg J hJ, add_zero]

lemma order.mul {a b : ℕ} {f g : MvPowerSeries ι R} (hf : order a f) (hg : order b g) : order (a + b) (f * g) := by
  classical
  intro J hJ
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  have hdeg : x.1.degree + x.2.degree = J.degree := by rw [← hx', map_add]
  by_cases h1 : x.1.degree < a
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

lemma order_eq_one_of_const {g : MvPowerSeries ι R} (h : constantCoeff g = 0) : order 1 g := fun J hJ => by
  rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hJ
  rw [hJ, coeff_zero_eq_constantCoeff_apply, h]

lemma order_pow {d : ℕ} {g : MvPowerSeries ι R} (h : order d g) (e : ℕ) : order (d * e) (g ^ e) := by
  induction e with
  | zero => exact fun J hJ => absurd hJ (Nat.not_lt_zero _)
  | succ e ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul h

lemma order_pow_sub {d : ℕ} {f g : MvPowerSeries ι R} (hf : order 1 f) (hg : order 1 g) (hfg : order d (f - g))
    (e : ℕ) : order (d + e - 1) (f ^ e - g ^ e) := by
  induction e with
  | zero => simpa using order_zero _
  | succ e ih =>
    have hsplit : f ^ (e + 1) - g ^ (e + 1) = f ^ e * (f - g) + (f ^ e - g ^ e) * g := by ring
    rw [hsplit]
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simpa using hfg
    · refine order.add ((order_pow hf e).mul hfg |>.mono (by omega)) ((ih.mul hg).mono (by omega))

variable {σ : Type}

noncomputable def monomial (A : σ → MvPowerSeries ι R) (K : σ →₀ ℕ) : MvPowerSeries ι R :=
  K.prod fun s e => A s ^ e

lemma mono_add (A : σ → MvPowerSeries ι R) (K K' : σ →₀ ℕ) : monomial A (K + K') = monomial A K * monomial A K' := by
  classical
  unfold monomial
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

lemma mono_single (A : σ → MvPowerSeries ι R) (s : σ) (e : ℕ) : monomial A (Finsupp.single s e) = A s ^ e := by
  unfold monomial; exact Finsupp.prod_single_index (pow_zero _)

lemma mono_zero (A : σ → MvPowerSeries ι R) : monomial A 0 = 1 := by simp [monomial]

lemma order_mono {A : σ → MvPowerSeries ι R} (hA : ∀ s, order 1 (A s)) (K : σ →₀ ℕ) : order K.degree (monomial A K) := by
  classical
  induction K using Finsupp.induction_linear with
  | zero => rw [mono_zero, map_zero]; exact fun J hJ => absurd hJ (Nat.not_lt_zero _)
  | add K K' h1 h2 => rw [mono_add, map_add]; exact h1.mul h2
  | single s e => rw [mono_single, Finsupp.degree_single]; simpa using order_pow (hA s) e

lemma order_mono_sub {A B : σ → MvPowerSeries ι R} (hA : ∀ s, order 1 (A s)) (hB : ∀ s, order 1 (B s)) {d : ℕ}
    (hAB : ∀ s, order d (A s - B s)) (K : σ →₀ ℕ) : order (d + K.degree - 1) (monomial A K - monomial B K) := by
  classical
  induction K using Finsupp.induction_linear with
  | zero => simpa [mono_zero] using order_zero _
  | add K K' h1 h2 =>
    rw [mono_add, mono_add, map_add]
    have hsplit : monomial A K * monomial A K' - monomial B K * monomial B K' =
        monomial A K * (monomial A K' - monomial B K') + (monomial A K - monomial B K) * monomial B K' := by ring
    rw [hsplit]
    rcases Nat.eq_zero_or_pos K.degree with hK | hK
    · rw [Finsupp.degree_eq_zero_iff] at hK; subst hK
      simpa [mono_zero] using h2
    rcases Nat.eq_zero_or_pos K'.degree with hK' | hK'
    · rw [Finsupp.degree_eq_zero_iff] at hK'; subst hK'
      simpa [mono_zero] using h1
    exact order.add (((order_mono hA K).mul h2).mono (by omega)) ((h1.mul (order_mono hB K')).mono (by omega))
  | single s e => rw [mono_single, mono_single, Finsupp.degree_single]; exact order_pow_sub (hA s) (hB s) (hAB s) e

end

section
variable {σ ι : Type} [Fintype σ] [DecidableEq σ] {R : Type u} [Field R]

lemma eq_single_of_degree_one {K : σ →₀ ℕ} (h : K.degree = 1) : ∃ b, K = Finsupp.single b 1 := by
  have hK : K ≠ 0 := by rintro rfl; simp at h
  obtain ⟨b, hb⟩ := Finsupp.support_nonempty_iff.2 hK
  rw [Finsupp.degree_apply, ← Finset.add_sum_erase _ _ hb] at h
  have hb' := Finsupp.mem_support_iff.1 hb
  have hKb : K b = 1 := by omega
  have hrest : ∑ x ∈ K.support.erase b, K x = 0 := by omega
  refine ⟨b, ?_⟩
  ext i
  by_cases hi : i = b
  · subst hi; simp [hKb]
  · rw [Finsupp.single_apply, if_neg (Ne.symm hi)]
    by_contra hne
    have hmem : i ∈ K.support.erase b := Finset.mem_erase.2 ⟨hi, Finsupp.mem_support_iff.2 hne⟩
    exact hne (Finset.sum_eq_zero_iff.1 hrest i hmem)

theorem eq_of_subst_eq (β : σ → MvPowerSeries σ R)
    (hdet : (Matrix.of fun a b => coeff (Finsupp.single b 1) (β a)).det ≠ 0)
    {A B : σ → MvPowerSeries ι R} (hA : ∀ s, constantCoeff (A s) = 0) (hB : ∀ s, constantCoeff (B s) = 0)
    (h : ∀ i, subst A (β i) = subst B (β i)) : A = B := by
  classical
  have hsA : HasSubst A := hasSubst_of_constantCoeff_zero hA
  have hsB : HasSubst B := hasSubst_of_constantCoeff_zero hB
  have hA1 : ∀ s, order 1 (A s) := fun s => order_eq_one_of_const (hA s)
  have hB1 : ∀ s, order 1 (B s) := fun s => order_eq_one_of_const (hB s)
  have key : ∀ d, ∀ s, order d (A s - B s) := by
    intro d
    induction d with
    | zero => intro s J hJ; exact absurd hJ (Nat.not_lt_zero _)
    | succ d ih =>
      have hv : ∀ J : ι →₀ ℕ, J.degree = d → ∀ s, coeff J (A s - B s) = 0 := by
        intro J hJd
        have hM : Matrix.mulVec (Matrix.of fun a b => coeff (Finsupp.single b 1) (β a))
            (fun s => coeff J (A s - B s)) = 0 := by
          funext i
          have e1 := congrArg (coeff J) (h i)
          rw [coeff_subst hsA, coeff_subst hsB, ← sub_eq_zero,
            ← finsum_sub_distrib (coeff_subst_finite hsA _ _) (coeff_subst_finite hsB _ _)] at e1
          have e2 : ∑ᶠ K, coeff K (β i) • coeff J (monomial A K - monomial B K) = 0 := by
            rw [← e1]; refine finsum_congr fun K => ?_; rw [map_sub, smul_sub]; rfl
          rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.image fun b => Finsupp.single b 1) ?_,
            Finset.sum_image ?_] at e2
          · simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
            rw [← e2]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [mono_single, mono_single, pow_one, pow_one, smul_eq_mul]
          · intro b _ b' _ hbb
            exact Finsupp.single_left_injective one_ne_zero hbb
          · intro K hK
            rw [Function.mem_support, smul_eq_mul] at hK
            have hne := right_ne_zero_of_mul hK
            have hdeg : K.degree = 1 := by
              rcases Nat.lt_or_ge K.degree 2 with h2 | h2
              · rcases Nat.lt_or_ge K.degree 1 with h1 | h1
                · exfalso
                  have : K = 0 := (Finsupp.degree_eq_zero_iff K).1 (by omega)
                  subst this; exact hne (by simp [mono_zero])
                · omega
              · exfalso
                exact hne (order_mono_sub hA1 hB1 ih K J (by omega))
            obtain ⟨b, rfl⟩ := eq_single_of_degree_one hdeg
            simp
        have := Matrix.eq_zero_of_mulVec_eq_zero hdet hM
        intro s; exact congrFun this s
      intro s J hJ
      rcases Nat.lt_succ_iff_lt_or_eq.1 hJ with hlt | heq
      · exact ih s J hlt
      · exact hv J heq s
  funext s
  ext J
  have := key (J.degree + 1) s J (Nat.lt_succ_self _)
  rwa [map_sub, sub_eq_zero] at this

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.TangentComparison

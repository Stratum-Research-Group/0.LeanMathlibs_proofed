import Desingularization.LogResolution.FFiniteResolution.GroundChange.SeparablePairAgreement
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AffineContraction

open Finset

def castReal {ι : Type*} [Fintype ι] (x : ι → ℤ) : ι → ℝ := fun i => (x i : ℝ)

lemma norm_add_smul_sub_le {ι : Type*} [Fintype ι] (a b x : ι → ℝ) (q B : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hB : (‖a‖ + ‖b‖) / (1 - q) ≤ B) (hx : ‖x‖ ≤ B) : ‖a + q • (x - b)‖ ≤ B := by
  have h1q : 0 < 1 - q := by linarith
  have hab : ‖a‖ + ‖b‖ ≤ (1 - q) * B := by
    rw [div_le_iff₀ h1q] at hB; linarith
  calc ‖a + q • (x - b)‖ ≤ ‖a‖ + ‖q • (x - b)‖ := norm_add_le _ _
    _ = ‖a‖ + |q| * ‖x - b‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖a‖ + q * (‖x‖ + ‖b‖) := by
        rw [abs_of_nonneg hq0]; gcongr; exact norm_sub_le _ _
    _ ≤ ‖a‖ + q * B + ‖b‖ := by nlinarith [norm_nonneg b]
    _ ≤ B := by nlinarith

theorem exists_norm_castReal_le_of_affine_contraction {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ] (S0 : Finset (ι → ℤ))
    (a b : κ → (ι → ℝ)) (q : κ → ℝ) (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j < 1)
    (ρ : ℕ → ι → ℤ)
    (hρ : ∀ k, ρ k ∈ S0 ∨ ∃ k' < k, ∃ j, castReal (ρ k) = a j + q j • (castReal (ρ k') - b j)) :
    ∃ B : ℝ, ∀ k, ‖castReal (ρ k)‖ ≤ B := by
  classical
  let BS : ℝ := ∑ x ∈ S0, ‖castReal x‖
  let BA : ℝ := ∑ j, (‖a j‖ + ‖b j‖) / (1 - q j)
  have hBSn : 0 ≤ BS := Finset.sum_nonneg (fun x _ => norm_nonneg _)
  have hBAn : 0 ≤ BA := Finset.sum_nonneg
      (fun i _ => div_nonneg (by positivity) (by linarith [hq1 i]))
  refine ⟨BS + BA, ?_⟩
  have hBA : ∀ j, (‖a j‖ + ‖b j‖) / (1 - q j) ≤ BS + BA := by
    intro j
    have hj : (‖a j‖ + ‖b j‖) / (1 - q j) ≤ BA :=
      Finset.single_le_sum (f := fun j => (‖a j‖ + ‖b j‖) / (1 - q j))
        (fun i _ => div_nonneg (by positivity) (by linarith [hq1 i])) (Finset.mem_univ j)
    linarith
  have hBS : ∀ x ∈ S0, ‖castReal x‖ ≤ BS + BA := by
    intro x hx
    have := Finset.single_le_sum (f := fun x => ‖castReal x‖) (fun _ _ => norm_nonneg _) hx
    linarith
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases hρ k with h | ⟨k', hk', j, hj⟩
    · exact hBS _ h
    · rw [hj]; exact norm_add_smul_sub_le _ _ _ _ _ (hq0 j) (hq1 j) (hBA j) (ih k' hk')

lemma finite_setOf_norm_castReal_le {ι : Type*} [Fintype ι] (B : ℝ) : {x : ι → ℤ | ‖castReal x‖ ≤ B}.Finite := by
  classical
  apply (Set.finite_Icc (fun _ : ι => -⌈B⌉) (fun _ => ⌈B⌉)).subset
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  have hi : ∀ i, |(x i : ℝ)| ≤ B := by
    intro i
    have := norm_le_pi_norm (castReal x) i
    simpa [castReal, Real.norm_eq_abs] using this.trans hx
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have h := (abs_le.mp (hi i)).1
    have : (-(⌈B⌉ : ℝ)) ≤ (x i : ℝ) := by linarith [Int.le_ceil B]
    exact_mod_cast this
  · have h := (abs_le.mp (hi i)).2
    have : (x i : ℝ) ≤ (⌈B⌉ : ℝ) := by linarith [Int.le_ceil B]
    exact_mod_cast this

theorem finite_range_of_affine_contraction {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ] (S0 : Finset (ι → ℤ))
    (a b : κ → (ι → ℝ)) (q : κ → ℝ) (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j < 1)
    (ρ : ℕ → ι → ℤ)
    (hρ : ∀ k, ρ k ∈ S0 ∨ ∃ k' < k, ∃ j, castReal (ρ k) = a j + q j • (castReal (ρ k') - b j)) :
    (Set.range ρ).Finite := by
  obtain ⟨B, hB⟩ := exists_norm_castReal_le_of_affine_contraction S0 a b q hq0 hq1 ρ hρ
  exact (finite_setOf_norm_castReal_le B).subset (by rintro _ ⟨k, rfl⟩; exact hB k)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AffineContraction

open scoped BigOperators
open AddMonoidAlgebra

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IntegerPowerMonomial

noncomputable def zpowMonomial {M' ι : Type*} [Field M'] [Fintype ι] (x : ι → M') (b : ι → ℤ) : M' := ∏ i, x i ^ b i

section
variable {M' ι : Type*} [Field M'] [Fintype ι] (x : ι → M')

lemma zpowMonomial_zero : zpowMonomial x 0 = 1 := by simp [zpowMonomial]

lemma zpowMonomial_add (hx : ∀ i, x i ≠ 0) (b b' : ι → ℤ) : zpowMonomial x (b + b') = zpowMonomial x b * zpowMonomial x b' := by
  simp only [zpowMonomial, Pi.add_apply, zpow_add₀ (hx _), Finset.prod_mul_distrib]

lemma zpowMonomial_ne_zero (hx : ∀ i, x i ≠ 0) (b : ι → ℤ) : zpowMonomial x b ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hx i)

lemma zpowMonomial_nsmul (hx : ∀ i, x i ≠ 0) (n : ℕ) (b : ι → ℤ) : zpowMonomial x (n • b) = zpowMonomial x b ^ n := by
  induction n with
  | zero => simp [zpowMonomial_zero]
  | succ n ih => rw [succ_nsmul, zpowMonomial_add x hx, ih, pow_succ]

lemma zpowMonomial_sub (hx : ∀ i, x i ≠ 0) (b b' : ι → ℤ) : zpowMonomial x (b - b') = zpowMonomial x b / zpowMonomial x b' := by
  rw [eq_div_iff (zpowMonomial_ne_zero x hx b'), ← zpowMonomial_add x hx, sub_add_cancel]

lemma zpowMonomial_mem (K : Subfield M') (hx : ∀ i, x i ∈ K) (b : ι → ℤ) : zpowMonomial x b ∈ K :=
  K.prod_mem fun i _ => K.zpow_mem (hx i) _

end

structure GaussNormSetting (M' : Type*) [NormedField M'] (ι : Type*) [Fintype ι] where
  F : Subfield M'
  M : Subfield M'
  x : ι → M'
  π : Multiplicative ℝ →* M'ˣ
  hF1 : ∀ f ∈ F, f ≠ 0 → ‖f‖ = 1
  hx0 : ∀ i, x i ≠ 0
  hπ : ∀ a, ‖((π a : M'ˣ) : M')‖ = Real.exp (Multiplicative.toAdd a)
  hind : ∀ b, ‖zpowMonomial x b‖ = 1 → b = 0
  horth : ∀ (T : Finset (ι → ℤ)) (f : (ι → ℤ) → M'), (∀ b, f b ∈ F) →
    ∀ b ∈ T, ‖f b‖ * ‖zpowMonomial x b‖ ≤ ‖∑ b' ∈ T, f b' * zpowMonomial x b'‖
  F_le_M : F ≤ M
  hxM : ∀ i, x i ∈ M
  hgauss : ∀ (T : Finset ℝ) (a : ℝ → M'), (∀ γ, a γ ∈ M) →
    ∀ γ ∈ T, ‖a γ‖ * Real.exp γ ≤ ‖∑ γ' ∈ T, a γ' * ((π (Multiplicative.ofAdd γ') : M'ˣ) : M')‖

def GaussNormSetting.HasLeadingMonomial {M' : Type*} [NormedField M'] {ι : Type*} [Fintype ι] (S : GaussNormSetting M' ι) : Prop :=
  ∀ m ∈ S.M, m ≠ 0 → ∃ f ∈ S.F, ∃ β, ‖m - f * zpowMonomial S.x β‖ < ‖m‖

namespace GaussNormSetting

variable {M' : Type*} [NormedField M'] [IsUltrametricDist M'] {ι : Type*} [Fintype ι] (S : GaussNormSetting M' ι)

abbrev Exponent (ι : Type*) := (ι → ℤ) × ℝ

noncomputable def piValue (γ : ℝ) : M' := ((S.π (Multiplicative.ofAdd γ) : M'ˣ) : M')

lemma piValue_add (a b : ℝ) : S.piValue (a + b) = S.piValue a * S.piValue b := by
  simp [piValue, ofAdd_add, map_mul, Units.val_mul]

lemma piValue_zero : S.piValue 0 = 1 := by simp [piValue]

lemma norm_piValue (γ : ℝ) : ‖S.piValue γ‖ = Real.exp γ := by simpa [piValue] using S.hπ (Multiplicative.ofAdd γ)

lemma piValue_ne_zero (γ : ℝ) : S.piValue γ ≠ 0 := by simp [piValue]

noncomputable def monomial (s : Exponent ι) : M' := zpowMonomial S.x s.1 * S.piValue s.2

lemma monomial_add (s t : Exponent ι) : S.monomial (s + t) = S.monomial s * S.monomial t := by
  simp only [monomial, Prod.fst_add, Prod.snd_add, zpowMonomial_add S.x S.hx0, S.piValue_add]; ring

lemma monomial_zero : S.monomial 0 = 1 := by simp [monomial, zpowMonomial_zero, S.piValue_zero]

lemma monomial_ne_zero (s : Exponent ι) : S.monomial s ≠ 0 := mul_ne_zero (zpowMonomial_ne_zero _ S.hx0 _) (S.piValue_ne_zero _)

noncomputable def monomialHom : Multiplicative (Exponent ι) →* M' where
  toFun s := S.monomial (Multiplicative.toAdd s)
  map_one' := by simp [S.monomial_zero]
  map_mul' a b := by simp [toAdd_mul, S.monomial_add]

abbrev MonomialAlgebra := AddMonoidAlgebra S.F (Exponent ι)

noncomputable def eval : S.MonomialAlgebra →+* M' := (AddMonoidAlgebra.lift S.F M' (Exponent ι) S.monomialHom).toRingHom

lemma eval_apply (a : S.MonomialAlgebra) : S.eval a = a.coeff.sum fun s f => (f : M') * S.monomial s := by
  simp only [eval, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AddMonoidAlgebra.lift_apply]
  rfl

lemma eval_single (s : Exponent ι) (f : S.F) : S.eval (single s f) = (f : M') * S.monomial s := by
  simp only [eval, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AddMonoidAlgebra.lift_single]
  rfl

noncomputable def weight (s : Exponent ι) : ℝ := ‖S.monomial s‖

lemma weight_eq (s : Exponent ι) : S.weight s = ‖zpowMonomial S.x s.1‖ * Real.exp s.2 := by simp [weight, monomial, norm_mul, S.norm_piValue]

lemma weight_pos (s : Exponent ι) : 0 < S.weight s := norm_pos_iff.mpr (S.monomial_ne_zero s)

lemma weight_add (s t : Exponent ι) : S.weight (s + t) = S.weight s * S.weight t := by simp [weight, S.monomial_add, norm_mul]

lemma weight_nsmul (n : ℕ) (s : Exponent ι) : S.weight (n • s) = S.weight s ^ n := by
  induction n with
  | zero => simp [weight, S.monomial_zero]
  | succ n ih => rw [succ_nsmul, S.weight_add, ih, pow_succ]

lemma norm_coeff_eq_one_of_mem_support (a : S.MonomialAlgebra) (s : Exponent ι) (hs : s ∈ a.coeff.support) : ‖((a.coeff s : S.F) : M')‖ = 1 :=
  S.hF1 _ (a.coeff s).2 (by
    intro h; exact (Finsupp.mem_support_iff.mp hs) (Subtype.ext h))

lemma eval_eq_sum (a : S.MonomialAlgebra) : S.eval a = ∑ s ∈ a.coeff.support, ((a.coeff s : S.F) : M') * S.monomial s := by
  rw [S.eval_apply]; rfl

lemma norm_eval_le (a : S.MonomialAlgebra) {C : ℝ} (hC : 0 ≤ C) (h : ∀ s ∈ a.coeff.support, S.weight s ≤ C) :
    ‖S.eval a‖ ≤ C := by
  rw [S.eval_eq_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun s hs => ?_
  rw [norm_mul, S.norm_coeff_eq_one_of_mem_support a s hs, one_mul]; exact h s hs

lemma eval_mem (K : Subfield M') (hF : S.F ≤ K) (hx : ∀ i, S.x i ∈ K) (hπK : ∀ γ, S.piValue γ ∈ K) (a : S.MonomialAlgebra) :
    S.eval a ∈ K := by
  rw [S.eval_eq_sum]
  exact K.sum_mem fun s _ => K.mul_mem (hF (a.coeff s).2) (K.mul_mem (zpowMonomial_mem _ K hx _) (hπK _))

noncomputable def piCoeff (a : S.MonomialAlgebra) (γ : ℝ) : M' :=
  a.coeff.sum fun s f => if s.2 = γ then (f : M') * zpowMonomial S.x s.1 else 0

lemma piCoeff_mem_valueField (a : S.MonomialAlgebra) (γ : ℝ) : S.piCoeff a γ ∈ S.M := by
  unfold piCoeff
  refine S.M.sum_mem fun s _ => ?_
  dsimp only
  split_ifs
  · exact S.M.mul_mem (S.F_le_M (a.coeff s).2) (zpowMonomial_mem _ _ S.hxM _)
  · exact S.M.zero_mem

lemma piCoeff_add (a b : S.MonomialAlgebra) (γ : ℝ) : S.piCoeff (a + b) γ = S.piCoeff a γ + S.piCoeff b γ := by
  unfold piCoeff
  rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
  · intro s; simp
  · intro s f g; split_ifs <;> simp [add_mul]

lemma piCoeff_single (s : Exponent ι) (f : S.F) (γ : ℝ) :
    S.piCoeff (single s f) γ = if s.2 = γ then (f : M') * zpowMonomial S.x s.1 else 0 := by
  unfold piCoeff
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index]
  simp

lemma piCoeff_zero (γ : ℝ) : S.piCoeff 0 γ = 0 := by simp [piCoeff]

lemma piCoeff_sum {κ : Type*} (T : Finset κ) (a : κ → S.MonomialAlgebra) (γ : ℝ) :
    S.piCoeff (∑ k ∈ T, a k) γ = ∑ k ∈ T, S.piCoeff (a k) γ := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [S.piCoeff_zero]
  | insert k T hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, S.piCoeff_add, ih]

lemma eval_eq_sum_piCoeff (a : S.MonomialAlgebra) (T : Finset ℝ) (hT : ∀ s ∈ a.coeff.support, s.2 ∈ T) :
    S.eval a = ∑ γ ∈ T, S.piCoeff a γ * S.piValue γ := by
  classical
  rw [S.eval_eq_sum]
  unfold piCoeff
  simp only [Finsupp.sum, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.sum_ite_eq T s.2]
  rw [if_pos (hT s hs), monomial, mul_assoc]

lemma exists_piCoeff_eq_sum_zpowMonomial (a : S.MonomialAlgebra) (γ : ℝ) :
    ∃ B : Finset (ι → ℤ), (∀ β ∈ B, ((β, γ) : Exponent ι) ∈ a.coeff.support) ∧
      (∀ s ∈ a.coeff.support, s.2 = γ → s.1 ∈ B) ∧
      S.piCoeff a γ = ∑ β ∈ B, ((a.coeff (β, γ) : S.F) : M') * zpowMonomial S.x β := by
  classical
  refine ⟨(a.coeff.support.filter fun t => t.2 = γ).image Prod.fst, ?_, ?_, ?_⟩
  · intro β hβ
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hβ
    have ht' := Finset.mem_filter.mp ht
    have : ((t.1, γ) : Exponent ι) = t := Prod.ext rfl ht'.2.symm
    rw [this]; exact ht'.1
  · intro s hs h2
    exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, h2⟩, rfl⟩
  · unfold piCoeff
    rw [Finsupp.sum, ← Finset.sum_filter, Finset.sum_image]
    · refine Finset.sum_congr rfl fun t ht => ?_
      have : ((t.1, γ) : Exponent ι) = t := Prod.ext rfl (Finset.mem_filter.mp ht).2.symm
      rw [this]
    · intro t ht t' ht' h
      exact Prod.ext h ((Finset.mem_filter.mp ht).2.trans (Finset.mem_filter.mp ht').2.symm)

lemma weight_le_norm_eval (a : S.MonomialAlgebra) (s : Exponent ι) (hs : s ∈ a.coeff.support) : S.weight s ≤ ‖S.eval a‖ := by
  classical
  have hT : ∀ t ∈ a.coeff.support, t.2 ∈ a.coeff.support.image Prod.snd :=
    fun t ht => Finset.mem_image_of_mem _ ht
  have h1 := S.hgauss (a.coeff.support.image Prod.snd) (S.piCoeff a) (S.piCoeff_mem_valueField a) s.2 (hT s hs)
  have hev := S.eval_eq_sum_piCoeff a _ hT
  simp only [piValue] at hev
  rw [← hev] at h1
  obtain ⟨B, _, hB2, hcf⟩ := S.exists_piCoeff_eq_sum_zpowMonomial a s.2
  have h2 := S.horth B (fun β => ((a.coeff (β, s.2) : S.F) : M')) (fun β => (a.coeff _).2) s.1 (hB2 s hs rfl)
  rw [← hcf] at h2
  have hs' : ((s.1, s.2) : Exponent ι) = s := rfl
  rw [hs', S.norm_coeff_eq_one_of_mem_support a s hs, one_mul] at h2
  rw [S.weight_eq]
  calc ‖zpowMonomial S.x s.1‖ * Real.exp s.2 ≤ ‖S.piCoeff a s.2‖ * Real.exp s.2 :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ ≤ _ := h1

lemma exists_weight_eq_norm_eval (a : S.MonomialAlgebra) (ha : a ≠ 0) : ∃ s ∈ a.coeff.support, S.weight s = ‖S.eval a‖ := by
  have hne : a.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]; intro h; exact ha (AddMonoidAlgebra.ext (by simpa using h))
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image _ S.weight hne
  exact ⟨s, hs, le_antisymm (S.weight_le_norm_eval a s hs) (S.norm_eval_le a (S.weight_pos s).le hmax)⟩

lemma norm_eval_le_one_iff (a : S.MonomialAlgebra) : ‖S.eval a‖ ≤ 1 ↔ ∀ s ∈ a.coeff.support, S.weight s ≤ 1 :=
  ⟨fun h s hs => (S.weight_le_norm_eval a s hs).trans h, fun h => S.norm_eval_le a zero_le_one h⟩

lemma exists_eq_add_of_mem_support_mul (a b : S.MonomialAlgebra) (s : Exponent ι) (hs : s ∈ (a * b).coeff.support) :
    ∃ u ∈ a.coeff.support, ∃ t ∈ b.coeff.support, s = u + t := by
  classical
  have := AddMonoidAlgebra.support_coeff_mul_subset a b hs
  obtain ⟨u, hu, t, ht, h⟩ := Finset.mem_add.mp this
  exact ⟨u, hu, t, ht, h.symm⟩

section
variable (p : ℕ) [Fact p.Prime] [CharP M' p]

instance instCharPMonomialAlgebra : CharP S.MonomialAlgebra p :=
  charP_of_injective_algebraMap (algebraMap S.F S.MonomialAlgebra).injective p

lemma exists_eq_nsmul_of_mem_support_pow (n : ℕ) (a : S.MonomialAlgebra) (s : Exponent ι) (hs : s ∈ (a ^ p ^ n).coeff.support) :
    ∃ t ∈ a.coeff.support, s = (p ^ n) • t := by
  classical
  have ha : a = ∑ t ∈ a.coeff.support, single t (a.coeff t) := by
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single a]
    rfl
  rw [ha, sum_pow_char_pow] at hs
  simp only [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_single] at hs
  have := Finsupp.support_finsetSum hs
  obtain ⟨t, ht, hst⟩ := Finset.mem_biUnion.mp this
  refine ⟨t, ht, ?_⟩
  have := Finsupp.support_single_subset hst
  simpa using this

lemma sum_mul_sub_pow_pow_eq_sub {N c : ℕ} (d : Fin N → ℕ) (α : Fin N → ℕ → Fin c → M') (x y : Fin N → M') (b : Fin c) :
    (∑ l, ∑ i ∈ Finset.range (d l + 1), α l i b * (x l - y l) ^ p ^ i) =
      (∑ l, ∑ i ∈ Finset.range (d l + 1), α l i b * x l ^ p ^ i) -
        ∑ l, ∑ i ∈ Finset.range (d l + 1), α l i b * y l ^ p ^ i := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sub_pow_char_pow, mul_sub]

end

end GaussNormSetting
end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IntegerPowerMonomial

open scoped BigOperators
open AddMonoidAlgebra

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IntegerPowerMonomial
namespace GaussNormSetting

variable {M' : Type*} [NormedField M'] [IsUltrametricDist M'] {ι : Type*} [Fintype ι] (S : GaussNormSetting M' ι)

lemma norm_eq_of_norm_sub_lt {a e : M'} (h : ‖e - a‖ < ‖e‖) : ‖a‖ = ‖e‖ := by
  have h1 : a = e + -(e - a) := by ring
  rw [h1, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact h.ne'), norm_neg,
    max_eq_left h.le]

lemma norm_sum_lt {κ : Type*} (T : Finset κ) (f : κ → M') {R : ℝ} (hR : 0 < R)
    (h : ∀ k ∈ T, ‖f k‖ < R) : ‖∑ k ∈ T, f k‖ < R := by
  classical
  rcases T.eq_empty_or_nonempty with hT | hT
  · simp [hT, hR]
  · have : Nonempty κ := ⟨hT.choose⟩
    obtain ⟨k, hk, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le T f
    exact hle.trans_lt (h k (hk hT))

def PiExponentsMem (GG : Finset ℝ) (y : S.MonomialAlgebra) : Prop := ∀ s ∈ y.coeff.support, s.2 ∈ GG

noncomputable def piSum (GG : Finset ℝ) (m : ℝ → M') : M' := ∑ γ ∈ GG, m γ * S.piValue γ

lemma piExponentsMem_add (GG : Finset ℝ) (y z : S.MonomialAlgebra) (hy : S.PiExponentsMem GG y) (hz : S.PiExponentsMem GG z) : S.PiExponentsMem GG (y + z) := by
  classical
  intro s hs
  rw [AddMonoidAlgebra.coeff_add] at hs
  rcases Finset.mem_union.mp (Finsupp.support_add hs) with h | h
  · exact hy s h
  · exact hz s h

lemma piSum_sub_eval_eq_sum (GG : Finset ℝ) (m : ℝ → M') (y : S.MonomialAlgebra) (hy : S.PiExponentsMem GG y) :
    S.piSum GG m - S.eval y = ∑ γ ∈ GG, (m γ - S.piCoeff y γ) * S.piValue γ := by
  rw [piSum, S.eval_eq_sum_piCoeff y GG hy, ← Finset.sum_sub_distrib]; simp only [sub_mul]

lemma norm_mul_exp_le_norm_piSum_sub_eval (GG : Finset ℝ) (m : ℝ → M') (hm : ∀ γ, m γ ∈ S.M) (y : S.MonomialAlgebra) (hy : S.PiExponentsMem GG y)
    (γ : ℝ) (hγ : γ ∈ GG) : ‖m γ - S.piCoeff y γ‖ * Real.exp γ ≤ ‖S.piSum GG m - S.eval y‖ := by
  rw [S.piSum_sub_eval_eq_sum GG m y hy]
  exact S.hgauss GG (fun γ => m γ - S.piCoeff y γ) (fun γ => S.M.sub_mem (hm γ) (S.piCoeff_mem_valueField y γ)) γ hγ

lemma exists_norm_piSum_sub_eval_add_lt (hlead : S.HasLeadingMonomial) (GG : Finset ℝ) (m : ℝ → M') (hm : ∀ γ, m γ ∈ S.M) (y : S.MonomialAlgebra) (hy : S.PiExponentsMem GG y)
    (hpos : 0 < ‖S.piSum GG m - S.eval y‖) :
    ∃ Δ : S.MonomialAlgebra, S.PiExponentsMem GG Δ ∧ (∀ s ∈ Δ.coeff.support, S.weight s = ‖S.piSum GG m - S.eval y‖) ∧
      ‖S.piSum GG m - S.eval (y + Δ)‖ < ‖S.piSum GG m - S.eval y‖ := by
  classical
  set R := ‖S.piSum GG m - S.eval y‖ with hR
  set e : ℝ → M' := fun γ => m γ - S.piCoeff y γ with he
  have hem : ∀ γ, e γ ∈ S.M := fun γ => S.M.sub_mem (hm γ) (S.piCoeff_mem_valueField y γ)
  have H : ∀ γ, ∃ (f : S.F) (β : ι → ℤ), e γ ≠ 0 → ‖e γ - (f : M') * zpowMonomial S.x β‖ < ‖e γ‖ := by
    intro γ
    by_cases h0 : e γ = 0
    · exact ⟨0, 0, fun h => absurd h0 h⟩
    · obtain ⟨f, hf, β, hβ⟩ := hlead (e γ) (hem γ) h0
      exact ⟨⟨f, hf⟩, β, fun _ => hβ⟩
  choose f β hfβ using H
  have hge : ∀ γ ∈ GG, ‖e γ‖ * Real.exp γ ≤ R := fun γ hγ => S.norm_mul_exp_le_norm_piSum_sub_eval GG m hm y hy γ hγ
  set T := GG.filter (fun γ => ‖e γ‖ * Real.exp γ = R) with hT
  have heT : ∀ γ ∈ T, e γ ≠ 0 := by
    intro γ hγ h0
    have := (Finset.mem_filter.mp hγ).2
    rw [h0, norm_zero, zero_mul] at this
    exact hpos.ne this
  have hsupp : ∀ s ∈ (∑ γ ∈ T, single (β γ, γ) (f γ) : S.MonomialAlgebra).coeff.support,
      ∃ γ ∈ T, s = (β γ, γ) ∧ f γ ≠ 0 := by
    intro s hs
    rw [AddMonoidAlgebra.coeff_sum] at hs
    obtain ⟨γ, hγ, hs'⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hs)
    rw [AddMonoidAlgebra.coeff_single] at hs'
    refine ⟨γ, hγ, Finset.mem_singleton.mp (Finsupp.support_single_subset hs'), ?_⟩
    intro h0; rw [h0, Finsupp.single_zero] at hs'; simp at hs'
  have hTS : S.PiExponentsMem GG (∑ γ ∈ T, single (β γ, γ) (f γ)) := by
    intro s hs
    obtain ⟨γ, hγ, rfl, _⟩ := hsupp s hs
    exact (Finset.mem_filter.mp hγ).1
  refine ⟨∑ γ ∈ T, single (β γ, γ) (f γ), hTS, ?_, ?_⟩
  · intro s hs
    obtain ⟨γ, hγ, rfl, hf0⟩ := hsupp s hs
    have h2 := norm_eq_of_norm_sub_lt (hfβ γ (heT γ hγ))
    have hf1 : ‖((f γ : S.F) : M')‖ = 1 := S.hF1 _ (f γ).2 (fun h => hf0 (Subtype.ext h))
    rw [norm_mul, hf1, one_mul] at h2
    rw [S.weight_eq]; simp only
    rw [h2]; exact (Finset.mem_filter.mp hγ).2
  · have hcf : ∀ γ, S.piCoeff (y + ∑ γ ∈ T, single (β γ, γ) (f γ)) γ =
        S.piCoeff y γ + if γ ∈ T then (f γ : M') * zpowMonomial S.x (β γ) else 0 := by
      intro γ
      rw [S.piCoeff_add, S.piCoeff_sum]
      simp only [S.piCoeff_single]
      rw [Finset.sum_ite_eq' T γ (fun γ' => (f γ' : M') * zpowMonomial S.x (β γ'))]
    rw [S.piSum_sub_eval_eq_sum GG m _ (S.piExponentsMem_add GG _ _ hy hTS)]
    refine norm_sum_lt _ _ hpos fun γ hγ => ?_
    rw [hcf, norm_mul, S.norm_piValue]
    by_cases hγT : γ ∈ T
    · rw [if_pos hγT]
      have h1 := hfβ γ (heT γ hγT)
      have h3 : m γ - (S.piCoeff y γ + (f γ : M') * zpowMonomial S.x (β γ)) = e γ - (f γ : M') * zpowMonomial S.x (β γ) := by
        simp only [he]; ring
      rw [h3, ← (Finset.mem_filter.mp hγT).2]
      exact mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
    · rw [if_neg hγT, add_zero]
      have hne : ‖e γ‖ * Real.exp γ ≠ R := fun h => hγT (Finset.mem_filter.mpr ⟨hγ, h⟩)
      exact lt_of_le_of_ne (hge γ hγ) hne

section
variable (p : ℕ) [Fact p.Prime] [CharP M' p]
variable {N c : ℕ} (d : Fin N → ℕ) (GG : Fin N → Finset ℝ) (m : Fin N → ℝ → M')

noncomputable def approxDistance (y : Fin N → S.MonomialAlgebra) : ℝ := ⨆ l, ‖S.piSum (GG l) (m l) - S.eval (y l)‖ ^ p ^ d l

lemma norm_piSum_sub_eval_pow_le_approxDistance (y : Fin N → S.MonomialAlgebra) (l : Fin N) :
    ‖S.piSum (GG l) (m l) - S.eval (y l)‖ ^ p ^ d l ≤ S.approxDistance p d GG m y :=
  le_ciSup (f := fun l => ‖S.piSum (GG l) (m l) - S.eval (y l)‖ ^ p ^ d l) (Set.finite_range _).bddAbove l

lemma exists_approxDistance_add_lt (hlead : S.HasLeadingMonomial) (hm : ∀ l γ, m l γ ∈ S.M) (y : Fin N → S.MonomialAlgebra) (hy : ∀ l, S.PiExponentsMem (GG l) (y l))
    [Nonempty (Fin N)] (hpos : 0 < S.approxDistance p d GG m y) :
    ∃ Δ : Fin N → S.MonomialAlgebra, (∀ l, S.PiExponentsMem (GG l) (Δ l)) ∧
      (∀ l, ∀ s ∈ (Δ l).coeff.support, S.weight s ^ p ^ d l = S.approxDistance p d GG m y) ∧
      S.approxDistance p d GG m (y + Δ) < S.approxDistance p d GG m y := by
  have H : ∀ l, ∃ Δl : S.MonomialAlgebra, S.PiExponentsMem (GG l) Δl ∧
      (∀ s ∈ Δl.coeff.support, S.weight s ^ p ^ d l = S.approxDistance p d GG m y) ∧
      ‖S.piSum (GG l) (m l) - S.eval (y l + Δl)‖ ^ p ^ d l < S.approxDistance p d GG m y := by
    intro l
    have hp0 : p ^ d l ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    by_cases hat : ‖S.piSum (GG l) (m l) - S.eval (y l)‖ ^ p ^ d l = S.approxDistance p d GG m y
    · have hpos' : 0 < ‖S.piSum (GG l) (m l) - S.eval (y l)‖ := by
        rcases (norm_nonneg (S.piSum (GG l) (m l) - S.eval (y l))).lt_or_eq with h | h
        · exact h
        · rw [← h, zero_pow hp0] at hat; exact absurd hat hpos.ne
      obtain ⟨Δl, h1, h2, h3⟩ := S.exists_norm_piSum_sub_eval_add_lt hlead (GG l) (m l) (hm l) (y l) (hy l) hpos'
      refine ⟨Δl, h1, fun s hs => by rw [h2 s hs, hat], ?_⟩
      rw [← hat]
      exact pow_lt_pow_left₀ h3 (norm_nonneg _) hp0
    · refine ⟨0, fun s hs => by simp at hs, fun s hs => by simp at hs, ?_⟩
      rw [add_zero]
      exact lt_of_le_of_ne (S.norm_piSum_sub_eval_pow_le_approxDistance p d GG m y l) hat
  choose Δ h1 h2 h3 using H
  refine ⟨Δ, h1, h2, ?_⟩
  obtain ⟨l, hl⟩ := exists_eq_ciSup_of_finite
    (f := fun l => ‖S.piSum (GG l) (m l) - S.eval ((y + Δ) l)‖ ^ p ^ d l)
  rw [approxDistance, ← hl]
  exact h3 l

noncomputable def additiveSystem (α : Fin N → ℕ → Fin c → S.MonomialAlgebra) (y : Fin N → S.MonomialAlgebra) (b : Fin c) : S.MonomialAlgebra :=
  ∑ l, ∑ i ∈ Finset.range (d l + 1), α l i b * y l ^ p ^ i

lemma additiveSystem_add (α : Fin N → ℕ → Fin c → S.MonomialAlgebra) (y z : Fin N → S.MonomialAlgebra) (b : Fin c) :
    S.additiveSystem p d α (y + z) b = S.additiveSystem p d α y b + S.additiveSystem p d α z b := by
  simp only [additiveSystem, Pi.add_apply, add_pow_char_pow, mul_add, Finset.sum_add_distrib]

lemma additiveSystem_zero (α : Fin N → ℕ → Fin c → S.MonomialAlgebra) (b : Fin c) : S.additiveSystem p d α 0 b = 0 := by
  have hp : p.Prime := Fact.out
  simp [additiveSystem, zero_pow (pow_ne_zero _ hp.ne_zero)]

lemma additiveSystem_sum (α : Fin N → ℕ → Fin c → S.MonomialAlgebra) (T : Finset ℕ) (Y : ℕ → Fin N → S.MonomialAlgebra) (b : Fin c) :
    S.additiveSystem p d α (∑ k ∈ T, Y k) b = ∑ k ∈ T, S.additiveSystem p d α (Y k) b := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [S.additiveSystem_zero]
  | insert k T hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, S.additiveSystem_add, ih]

lemma eval_additiveSystem (α : Fin N → ℕ → Fin c → S.MonomialAlgebra) (y : Fin N → S.MonomialAlgebra) (b : Fin c) :
    S.eval (S.additiveSystem p d α y b) = ∑ l, ∑ i ∈ Finset.range (d l + 1), S.eval (α l i b) * S.eval (y l) ^ p ^ i := by
  simp [additiveSystem, map_sum, map_mul, map_pow]

lemma exists_eq_add_nsmul_of_mem_support_additiveSystem (α : Fin N → ℕ → Fin c → S.MonomialAlgebra) (y : Fin N → S.MonomialAlgebra) (b : Fin c) (s : Exponent ι)
    (hs : s ∈ (S.additiveSystem p d α y b).coeff.support) :
    ∃ l, ∃ i ≤ d l, ∃ u ∈ (α l i b).coeff.support, ∃ t ∈ (y l).coeff.support, s = u + (p ^ i) • t := by
  classical
  unfold additiveSystem at hs
  rw [AddMonoidAlgebra.coeff_sum] at hs
  obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hs)
  rw [AddMonoidAlgebra.coeff_sum] at hl
  obtain ⟨i, hi, hi'⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hl)
  obtain ⟨u, hu, t', ht', he⟩ := S.exists_eq_add_of_mem_support_mul _ _ s hi'
  obtain ⟨t, ht, rfl⟩ := S.exists_eq_nsmul_of_mem_support_pow p i (y l) t' ht'
  exact ⟨l, i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), u, hu, t, ht, he⟩

end

end GaussNormSetting
end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IntegerPowerMonomial

open scoped BigOperators
open AddMonoidAlgebra

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IntegerPowerMonomial
namespace GaussNormSetting

variable {M' : Type*} [NormedField M'] [IsUltrametricDist M'] {ι : Type*} [Fintype ι] (S : GaussNormSetting M' ι)
variable (p : ℕ) [Fact p.Prime] [CharP M' p]

theorem false_of_one_lt_norm_piSum_sub_eval (hlead : S.HasLeadingMonomial) {N c : ℕ} (d : Fin N → ℕ) (GG : Fin N → Finset ℝ) (m : Fin N → ℝ → M')
    (α : Fin N → ℕ → Fin c → S.MonomialAlgebra) (n : Fin c → S.MonomialAlgebra) (hm : ∀ l γ, m l γ ∈ S.M)
    (hw1 : ∀ l b, ∀ s ∈ (α l (d l) b).coeff.support, S.weight s = 1)
    (hle : ∀ l i b, ‖S.eval (α l i b)‖ ≤ 1)
    (han : ∀ x : Fin N → M', ∀ l₀, ∃ b, ‖x l₀‖ ^ p ^ d l₀ ≤ ‖∑ l, S.eval (α l (d l) b) * x l ^ p ^ d l‖)
    (hrhs : ∀ b, ‖(∑ l, ∑ i ∈ Finset.range (d l + 1), S.eval (α l i b) * S.piSum (GG l) (m l) ^ p ^ i) -
      S.eval (n b)‖ < 1)
    (l₀ : Fin N) (hfar : ∀ y : S.MonomialAlgebra, 1 < ‖S.piSum (GG l₀) (m l₀) - S.eval y‖) : False := by
  classical
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have : Nonempty (Fin N) := ⟨l₀⟩
  have hρ1 : ∀ y, 1 < S.approxDistance p d GG m y := fun y =>
    lt_of_lt_of_le (one_lt_pow₀ (hfar (y l₀)) (pow_ne_zero _ hp.ne_zero)) (S.norm_piSum_sub_eval_pow_le_approxDistance p d GG m y l₀)
  have hstep : ∀ y : Fin N → S.MonomialAlgebra, ∃ Δ : Fin N → S.MonomialAlgebra, (∀ l, S.PiExponentsMem (GG l) (y l)) →
      ((∀ l, S.PiExponentsMem (GG l) (Δ l)) ∧
      (∀ l, ∀ s ∈ (Δ l).coeff.support, S.weight s ^ p ^ d l = S.approxDistance p d GG m y) ∧
      S.approxDistance p d GG m (y + Δ) < S.approxDistance p d GG m y) := by
    intro y
    by_cases hy : ∀ l, S.PiExponentsMem (GG l) (y l)
    · obtain ⟨Δ, h⟩ := S.exists_approxDistance_add_lt p d GG m hlead hm y hy (zero_lt_one.trans (hρ1 y))
      exact ⟨Δ, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose Δf hΔf using hstep
  let Y : ℕ → Fin N → S.MonomialAlgebra := fun k => Nat.rec 0 (fun _ y => y + Δf y) k
  have hY0 : Y 0 = 0 := rfl
  have hYs : ∀ k, Y (k + 1) = Y k + Δf (Y k) := fun k => rfl
  have hTS : ∀ k l, S.PiExponentsMem (GG l) (Y k l) := by
    intro k; induction k with
    | zero => intro l s hs; simp [hY0] at hs
    | succ k ih => intro l; rw [hYs]; exact S.piExponentsMem_add _ _ _ (ih l) ((hΔf (Y k) ih).1 l)
  have hP := fun k => hΔf (Y k) (hTS k)
  have hanti : StrictAnti (fun k => S.approxDistance p d GG m (Y k)) := strictAnti_nat_of_succ_lt fun k => by
    show S.approxDistance p d GG m (Y (k + 1)) < S.approxDistance p d GG m (Y k)
    rw [hYs]; exact (hP k).2.2
  have hYsum : ∀ k, Y k = ∑ k' ∈ Finset.range k, Δf (Y k') := by
    intro k; induction k with
    | zero => simp [hY0]
    | succ k ih => rw [hYs, Finset.sum_range_succ, ← ih]
  have hkey : ∀ k, ∃ b, ∃ s ∈ (n b - S.additiveSystem p d α (Y k) b).coeff.support, S.weight s = S.approxDistance p d GG m (Y k) := by
    intro k
    set y := Y k with hy
    set R := S.approxDistance p d GG m y with hR
    set x : Fin N → M' := fun l => S.piSum (GG l) (m l) - S.eval (y l) with hx
    have hxle : ∀ l, ‖x l‖ ^ p ^ d l ≤ R := fun l => S.norm_piSum_sub_eval_pow_le_approxDistance p d GG m y l
    obtain ⟨l₁, hl₁⟩ := exists_eq_ciSup_of_finite (f := fun l => ‖x l‖ ^ p ^ d l)
    have hρy : ‖x l₁‖ ^ p ^ d l₁ = R := hl₁
    have hR1 : 1 < R := hρ1 y
    have hR0 : 0 < R := zero_lt_one.trans hR1
    obtain ⟨b, hb⟩ := han x l₁
    have hPp_le : ‖∑ l, S.eval (α l (d l) b) * x l ^ p ^ d l‖ ≤ R := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hR0.le fun l _ => ?_
      rw [norm_mul, norm_pow]
      calc ‖S.eval (α l (d l) b)‖ * ‖x l‖ ^ p ^ d l ≤ 1 * ‖x l‖ ^ p ^ d l :=
            mul_le_mul_of_nonneg_right (hle _ _ _) (by positivity)
        _ ≤ R := by rw [one_mul]; exact hxle l
    have hPp : ‖∑ l, S.eval (α l (d l) b) * x l ^ p ^ d l‖ = R := le_antisymm hPp_le (hρy ▸ hb)
    have hPl : ‖∑ l, ∑ i ∈ Finset.range (d l), S.eval (α l i b) * x l ^ p ^ i‖ < R := by
      refine norm_sum_lt _ _ hR0 fun l _ => norm_sum_lt _ _ hR0 fun i hi => ?_
      have hi' : i < d l := Finset.mem_range.mp hi
      rw [norm_mul, norm_pow]
      have h1 : ‖S.eval (α l i b)‖ * ‖x l‖ ^ p ^ i ≤ ‖x l‖ ^ p ^ i :=
        mul_le_of_le_one_left (by positivity) (hle _ _ _)
      refine h1.trans_lt ?_
      by_cases hx1 : ‖x l‖ ≤ 1
      · exact (pow_le_one₀ (norm_nonneg _) hx1).trans_lt hR1
      · replace hx1 := not_le.mp hx1
        exact (pow_lt_pow_right₀ hx1 (Nat.pow_lt_pow_right hp.one_lt hi')).trans_le (hxle l)
    have hsplit : (∑ l, ∑ i ∈ Finset.range (d l + 1), S.eval (α l i b) * x l ^ p ^ i) =
        (∑ l, ∑ i ∈ Finset.range (d l), S.eval (α l i b) * x l ^ p ^ i) +
          ∑ l, S.eval (α l (d l) b) * x l ^ p ^ d l := by
      simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
    have hPx : ‖∑ l, ∑ i ∈ Finset.range (d l + 1), S.eval (α l i b) * x l ^ p ^ i‖ = R := by
      rw [hsplit, add_comm, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hPp]; exact hPl.ne'),
        hPp, max_eq_left hPl.le]
    have hsub := sum_mul_sub_pow_pow_eq_sub p d (fun l i b => S.eval (α l i b)) (fun l => S.piSum (GG l) (m l))
      (fun l => S.eval (y l)) b
    have hrel : S.eval (n b - S.additiveSystem p d α y b) =
        (∑ l, ∑ i ∈ Finset.range (d l + 1), S.eval (α l i b) * x l ^ p ^ i) -
          ((∑ l, ∑ i ∈ Finset.range (d l + 1), S.eval (α l i b) * S.piSum (GG l) (m l) ^ p ^ i) -
            S.eval (n b)) := by
      rw [map_sub, S.eval_additiveSystem]
      simp only [hx]
      rw [hsub]; ring
    have hnorm : ‖S.eval (n b - S.additiveSystem p d α y b)‖ = R := by
      rw [hrel, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm, hPx, norm_neg,
        max_eq_left ((hrhs b).le.trans hR1.le)]
      rw [hPx, norm_neg]; exact (lt_trans (hrhs b) hR1).ne'
    have hne : n b - S.additiveSystem p d α y b ≠ 0 := by
      intro h; rw [h, map_zero, norm_zero] at hnorm; exact hR0.ne hnorm
    obtain ⟨s, hs, hw⟩ := S.exists_weight_eq_norm_eval _ hne
    exact ⟨b, s, hs, hw.trans hnorm⟩
  choose bk sk hsk hwk using hkey
  have hdec : ∀ k, sk k ∈ (n (bk k)).coeff.support ∨ ∃ k' < k, ∃ l, ∃ i < d l,
      ∃ u ∈ (α l i (bk k)).coeff.support, ∃ t ∈ (Δf (Y k') l).coeff.support, sk k = u + (p ^ i) • t := by
    intro k
    have hs := hsk k
    rw [hYsum k, S.additiveSystem_sum, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_sum] at hs
    rcases Finset.mem_union.mp (Finsupp.support_sub hs) with h | h
    · exact Or.inl h
    · right
      obtain ⟨k', hk', h'⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum h)
      obtain ⟨l, i, hi, u, hu, t, ht, he⟩ := S.exists_eq_add_nsmul_of_mem_support_additiveSystem p d α (Δf (Y k')) (bk k) (sk k) h'
      have hk'k := Finset.mem_range.mp hk'
      refine ⟨k', hk'k, l, i, lt_of_le_of_ne hi ?_, u, hu, t, ht, he⟩
      rintro rfl
      have h1 : S.weight (sk k) = S.approxDistance p d GG m (Y k') := by
        rw [he, S.weight_add, S.weight_nsmul, hw1 l _ u hu, one_mul, (hP k').2.1 l t ht]
      rw [hwk k] at h1
      exact (hanti hk'k).ne h1
  set Dmax := Finset.univ.sup d with hDmax
  have hdD : ∀ l, d l ≤ Dmax := fun l => Finset.le_sup (Finset.mem_univ l)
  set S0 : Finset (ι → ℤ) := Finset.univ.biUnion fun b => (n b).coeff.support.image Prod.fst with hS0
  set U : Finset (ι → ℤ) := Finset.univ.biUnion fun b => Finset.univ.biUnion fun l =>
    (Finset.range (Dmax + 1)).biUnion fun i => (α l i b).coeff.support.image Prod.fst with hU
  set Dset : Finset ℝ := (Finset.univ.biUnion fun b => (n b).coeff.support.image Prod.snd) ∪
    Finset.univ.biUnion fun b => Finset.univ.biUnion fun l => (Finset.range (Dmax + 1)).biUnion fun i =>
      ((α l i b).coeff.support ×ˢ GG l).image fun z => z.1.2 + (p : ℝ) ^ i * z.2 with hDset
  have hδ : ∀ k, (sk k).2 ∈ Dset := by
    intro k
    rcases hdec k with h | ⟨k', _, l, i, hi, u, hu, t, ht, he⟩
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨bk k, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨sk k, h, rfl⟩⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨bk k, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨i,
          Finset.mem_range.mpr (by have := hdD l; omega), Finset.mem_image.mpr ⟨(u, t.2),
            Finset.mem_product.mpr ⟨hu, (hP k').1 l t ht⟩, ?_⟩⟩⟩⟩)
      rw [he]; simp [nsmul_eq_mul]
  set V : Finset ℝ := Finset.univ.biUnion fun l =>
    (Dset ×ˢ GG l).image fun z => Real.exp (z.1 - (p : ℝ) ^ d l * z.2) with hV
  have hinj : Set.InjOn (fun ω : ι → ℤ => ‖zpowMonomial S.x ω‖) ((fun ω : ι → ℤ => ‖zpowMonomial S.x ω‖) ⁻¹' (V : Set ℝ)) := by
    intro ω _ ω' _ h
    have h1 : ‖zpowMonomial S.x (ω - ω')‖ = 1 := by
      rw [zpowMonomial_sub _ S.hx0, norm_div]
      simp only at h
      rw [h, div_self (norm_ne_zero_iff.mpr (zpowMonomial_ne_zero _ S.hx0 _))]
    exact sub_eq_zero.mp (S.hind _ h1)
  have hΩfin := Set.Finite.preimage hinj V.finite_toSet
  set Ω := hΩfin.toFinset with hΩ
  let κ := (↥U) × Fin N × Fin (Dmax + 1) × (↥Ω)
  let aa : κ → (ι → ℝ) := fun j => AffineContraction.castReal j.1.1
  let bb : κ → (ι → ℝ) := fun j => -AffineContraction.castReal j.2.2.2.1
  let qq : κ → ℝ := fun j => if (j.2.2.1 : ℕ) < d j.2.1 then (p : ℝ) ^ (j.2.2.1 : ℕ) / (p : ℝ) ^ d j.2.1 else 0
  have hq0 : ∀ j, 0 ≤ qq j := by
    intro j; simp only [qq]; split_ifs <;> positivity
  have hq1 : ∀ j, qq j < 1 := by
    intro j; simp only [qq]; split_ifs with h
    · rw [div_lt_one (by positivity)]; exact pow_lt_pow_right₀ hp1 h
    · exact zero_lt_one
  have hrec : ∀ k, (sk k).1 ∈ S0 ∨ ∃ k' < k, ∃ j, AffineContraction.castReal (sk k).1 = aa j + qq j • (AffineContraction.castReal (sk k').1 - bb j) := by
    intro k
    rcases hdec k with h | ⟨k', hk', l, i, hi, u, hu, t, ht, he⟩
    · exact Or.inl (Finset.mem_biUnion.mpr ⟨bk k, Finset.mem_univ _, Finset.mem_image.mpr ⟨sk k, h, rfl⟩⟩)
    · right
      set P := p ^ d l with hPdef
      set ω : ι → ℤ := P • t.1 - (sk k').1 with hωdef
      have hwt : S.weight t ^ P = S.weight (sk k') := by rw [(hP k').2.1 l t ht, hwk k']
      have hzω : ‖zpowMonomial S.x ω‖ = Real.exp ((sk k').2 - (p : ℝ) ^ d l * t.2) := by
        rw [S.weight_eq, S.weight_eq, mul_pow, ← Real.exp_nat_mul] at hwt
        rw [hωdef, zpowMonomial_sub _ S.hx0, zpowMonomial_nsmul _ S.hx0, norm_div, norm_pow, Real.exp_sub]
        have hz0 : ‖zpowMonomial S.x (sk k').1‖ ≠ 0 := norm_ne_zero_iff.mpr (zpowMonomial_ne_zero _ S.hx0 _)
        rw [div_eq_div_iff hz0 (Real.exp_pos _).ne']
        have : ((P : ℕ) : ℝ) * t.2 = (p : ℝ) ^ d l * t.2 := by rw [hPdef]; push_cast; ring
        rw [this] at hwt
        linarith [hwt]
      have hωΩ : ω ∈ Ω := by
        rw [hΩ, Set.Finite.mem_toFinset]
        show ‖zpowMonomial S.x ω‖ ∈ (V : Set ℝ)
        rw [hzω, Finset.mem_coe]
        exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, Finset.mem_image.mpr ⟨((sk k').2, t.2),
          Finset.mem_product.mpr ⟨hδ k', (hP k').1 l t ht⟩, rfl⟩⟩
      have huU : u.1 ∈ U := Finset.mem_biUnion.mpr ⟨bk k, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨i,
          Finset.mem_range.mpr (by have := hdD l; omega), Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩⟩⟩
      refine ⟨k', hk', (⟨u.1, huU⟩, l, ⟨i, by have := hdD l; omega⟩, ⟨ω, hωΩ⟩), ?_⟩
      simp only [aa, bb, qq, if_pos hi]
      funext r
      have h1 : (sk k).1 r = u.1 r + (p ^ i : ℕ) * t.1 r := by
        rw [he]; simp [nsmul_eq_mul]
      have h2 : ω r = (P : ℤ) * t.1 r - (sk k').1 r := by
        rw [hωdef]; simp [nsmul_eq_mul]
      simp only [AffineContraction.castReal, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_neg_eq_add]
      rw [h1, h2, hPdef]
      push_cast
      field_simp
      ring
  have hfinβ := AffineContraction.finite_range_of_affine_contraction S0 aa bb qq hq0 hq1 (fun k => (sk k).1) hrec
  have hfin : (Set.range fun k => S.approxDistance p d GG m (Y k)).Finite := by
    refine ((hfinβ.prod Dset.finite_toSet).image fun z => S.weight z).subset ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨((sk k).1, (sk k).2), Set.mem_prod.mpr ⟨⟨k, rfl⟩, hδ k⟩, ?_⟩
    simp only [Prod.mk.eta]; exact hwk k
  exact Set.infinite_range_of_injective hanti.injective hfin

end GaussNormSetting
end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IntegerPowerMonomial

open scoped BigOperators
open AddMonoidAlgebra

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IntegerPowerMonomial
namespace GaussNormSetting

variable {M' : Type*} [NormedField M'] [IsUltrametricDist M'] {ι : Type*} [Fintype ι] (S : GaussNormSetting M' ι)

def zeroDegreeSubring : Subring S.MonomialAlgebra where
  carrier := {a | ∀ s ∈ a.coeff.support, s.2 = 0}
  mul_mem' := by
    intro a b ha hb s hs
    obtain ⟨u, hu, t, ht, rfl⟩ := S.exists_eq_add_of_mem_support_mul a b s hs
    simp [ha u hu, hb t ht]
  one_mem' := by
    intro s hs
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at hs
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hs)]; rfl
  add_mem' := by
    classical
    intro a b ha hb s hs
    rw [AddMonoidAlgebra.coeff_add] at hs
    rcases Finset.mem_union.mp (Finsupp.support_add hs) with h | h
    · exact ha s h
    · exact hb s h
  zero_mem' := by intro s hs; simp at hs
  neg_mem' := by
    intro a ha s hs
    rw [AddMonoidAlgebra.coeff_neg, Finsupp.support_neg] at hs
    exact ha s hs

lemma monomial_mk_zero (β : ι → ℤ) : S.monomial ((β, 0) : Exponent ι) = zpowMonomial S.x β := by simp [monomial, S.piValue_zero]

lemma exists_leadingTerm_of_mem_zeroDegreeSubring (a : S.MonomialAlgebra) (ha0 : a ∈ S.zeroDegreeSubring) (ha : a ≠ 0) : ∃ s ∈ a.coeff.support,
    ‖S.eval a - ((a.coeff s : S.F) : M') * S.monomial s‖ < ‖S.eval a‖ ∧ ‖S.eval a‖ = S.weight s := by
  classical
  obtain ⟨s, hs, hw⟩ := S.exists_weight_eq_norm_eval a ha
  refine ⟨s, hs, ?_, hw.symm⟩
  rw [← hw, S.eval_eq_sum, ← Finset.add_sum_erase _ _ hs, add_sub_cancel_left]
  refine norm_sum_lt _ _ (S.weight_pos s) fun t ht => ?_
  have ht' := Finset.mem_of_mem_erase ht
  rw [norm_mul, S.norm_coeff_eq_one_of_mem_support a t ht', one_mul]
  refine lt_of_le_of_ne (hw ▸ S.weight_le_norm_eval a t ht') fun h => (Finset.ne_of_mem_erase ht) ?_
  have h0t : t.2 = 0 := ha0 t ht'
  have h0s : s.2 = 0 := ha0 s hs
  have h' : S.weight t = S.weight s := h
  rw [S.weight_eq, S.weight_eq, h0t, h0s] at h'
  simp only [Real.exp_zero, mul_one] at h'
  have h1 : ‖zpowMonomial S.x (t.1 - s.1)‖ = 1 := by
    rw [zpowMonomial_sub _ S.hx0, norm_div, h', div_self (norm_ne_zero_iff.mpr (zpowMonomial_ne_zero _ S.hx0 _))]
  exact Prod.ext (sub_eq_zero.mp (S.hind _ h1)) (h0t.trans h0s.symm)

lemma closure_le_map_zeroDegreeSubring :
    Subring.closure ((S.F : Set M') ∪ Set.range S.x) ≤ S.zeroDegreeSubring.map S.eval := by
  classical
  rw [Subring.closure_le]
  rintro z (hz | ⟨i, rfl⟩)
  · refine ⟨single 0 ⟨z, hz⟩, ?_, ?_⟩
    · intro s hs
      rw [AddMonoidAlgebra.coeff_single] at hs
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hs)]; rfl
    · simp [S.eval_single, S.monomial_zero]
  · refine ⟨single (Pi.single i 1, 0) 1, ?_, ?_⟩
    · intro s hs
      rw [AddMonoidAlgebra.coeff_single] at hs
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hs)]
    · rw [S.eval_single, S.monomial_mk_zero]
      simp [zpowMonomial, Pi.single_apply]

lemma exists_norm_sub_mul_zpowMonomial_lt (z : M') (hz : z ∈ Subfield.closure ((S.F : Set M') ∪ Set.range S.x)) (hz0 : z ≠ 0) :
    ∃ f ∈ S.F, ∃ β, ‖z - f * zpowMonomial S.x β‖ < ‖z‖ := by
  obtain ⟨y, hy, w', hw', rfl⟩ := Subfield.mem_closure_iff.mp hz
  obtain ⟨g, hg, rfl⟩ := S.closure_le_map_zeroDegreeSubring hy
  obtain ⟨h, hh, rfl⟩ := S.closure_le_map_zeroDegreeSubring hw'
  have hy0 : S.eval g ≠ 0 := left_ne_zero_of_mul (by simpa [div_eq_mul_inv] using hz0)
  have hw0 : S.eval h ≠ 0 := by intro h0; rw [h0, div_zero] at hz0; exact hz0 rfl
  have hg0 : g ≠ 0 := by rintro rfl; exact hy0 (map_zero _)
  have hh0 : h ≠ 0 := by rintro rfl; exact hw0 (map_zero _)
  obtain ⟨sg, hsg, hg1, hg2⟩ := S.exists_leadingTerm_of_mem_zeroDegreeSubring g hg hg0
  obtain ⟨sh, hsh, hh1, hh2⟩ := S.exists_leadingTerm_of_mem_zeroDegreeSubring h hh hh0
  set G0 := ((g.coeff sg : S.F) : M') * S.monomial sg with hG0
  set H0 := ((h.coeff sh : S.F) : M') * S.monomial sh with hH0
  have hG0n : ‖G0‖ = ‖S.eval g‖ := by rw [hG0, norm_mul, S.norm_coeff_eq_one_of_mem_support g sg hsg, one_mul, hg2]; rfl
  have hH0n : ‖H0‖ = ‖S.eval h‖ := by rw [hH0, norm_mul, S.norm_coeff_eq_one_of_mem_support h sh hsh, one_mul, hh2]; rfl
  have hH00 : H0 ≠ 0 := by intro h0; rw [h0, norm_zero] at hH0n; exact hw0 (norm_eq_zero.mp hH0n.symm)
  have hcg : ((g.coeff sg : S.F) : M') ≠ 0 := fun h0 => by
    have := S.norm_coeff_eq_one_of_mem_support g sg hsg; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hch : ((h.coeff sh : S.F) : M') ≠ 0 := fun h0 => by
    have := S.norm_coeff_eq_one_of_mem_support h sh hsh; rw [h0, norm_zero] at this; exact zero_ne_one this
  refine ⟨((g.coeff sg : S.F) : M') / ((h.coeff sh : S.F) : M'),
    S.F.div_mem (g.coeff sg).2 (h.coeff sh).2, sg.1 - sh.1, ?_⟩
  have hsg0 : sg.2 = 0 := hg sg hsg
  have hsh0 : sh.2 = 0 := hh sh hsh
  have hmon : zpowMonomial S.x (sg.1 - sh.1) = S.monomial sg / S.monomial sh := by
    rw [zpowMonomial_sub _ S.hx0]
    have e1 : sg = (sg.1, 0) := Prod.ext rfl hsg0
    have e2 : sh = (sh.1, 0) := Prod.ext rfl hsh0
    rw [e1, e2, S.monomial_mk_zero, S.monomial_mk_zero]
  have hkey : S.eval g / S.eval h - ((g.coeff sg : S.F) : M') / ((h.coeff sh : S.F) : M') *
      zpowMonomial S.x (sg.1 - sh.1) = ((S.eval g - G0) * H0 - G0 * (S.eval h - H0)) / (S.eval h * H0) := by
    rw [hmon, hG0, hH0]
    have := S.monomial_ne_zero sh
    field_simp
    ring
  rw [hkey, norm_div, norm_mul, hH0n, norm_div, div_lt_div_iff₀ (by positivity) (norm_pos_iff.mpr hw0)]
  have hpy := norm_pos_iff.mpr hy0
  have hpw := norm_pos_iff.mpr hw0
  have h1 : ‖(S.eval g - G0) * H0‖ < ‖S.eval g‖ * ‖S.eval h‖ := by
    rw [norm_mul, hH0n]; exact mul_lt_mul_of_pos_right hg1 hpw
  have h2 : ‖G0 * (S.eval h - H0)‖ < ‖S.eval g‖ * ‖S.eval h‖ := by
    rw [norm_mul, hG0n]; exact mul_lt_mul_of_pos_left hh1 hpy
  have h3 : ‖(S.eval g - G0) * H0 - G0 * (S.eval h - H0)‖ < ‖S.eval g‖ * ‖S.eval h‖ :=
    by rw [sub_eq_add_neg]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 (by rw [norm_neg]; exact h2))
  calc ‖(S.eval g - G0) * H0 - G0 * (S.eval h - H0)‖ * ‖S.eval h‖ < ‖S.eval g‖ * ‖S.eval h‖ * ‖S.eval h‖ :=
        mul_lt_mul_of_pos_right h3 hpw
    _ = ‖S.eval g‖ * (‖S.eval h‖ * ‖S.eval h‖) := by ring

lemma hasLeadingMonomial_of_immediate_of_dense (K₂ : Subfield M') (himm : ∀ m ∈ S.M, m ≠ 0 → ∃ c ∈ K₂, ‖m - c‖ < ‖m‖)
    (happ : ∀ y ∈ K₂, ∀ ε > 0, ∃ z ∈ Subfield.closure ((S.F : Set M') ∪ Set.range S.x), ‖y - z‖ < ε) :
    S.HasLeadingMonomial := by
  intro m hm hm0
  obtain ⟨c, hc, hmc⟩ := himm m hm hm0
  have hcn : ‖c‖ = ‖m‖ := norm_eq_of_norm_sub_lt hmc
  have hc0 : 0 < ‖c‖ := hcn ▸ norm_pos_iff.mpr hm0
  obtain ⟨z, hz, hcz⟩ := happ c hc ‖c‖ hc0
  have hzn : ‖z‖ = ‖c‖ := norm_eq_of_norm_sub_lt hcz
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hzn; exact hc0.ne hzn
  obtain ⟨f, hf, β, hfβ⟩ := S.exists_norm_sub_mul_zpowMonomial_lt z hz hz0
  refine ⟨f, hf, β, ?_⟩
  have e : m - f * zpowMonomial S.x β = (m - c) + (c - z) + (z - f * zpowMonomial S.x β) := by ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hmc ?_)
    rw [← hcn]; exact hcz
  · rw [← hcn, ← hzn]; exact hfβ

end GaussNormSetting
end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IntegerPowerMonomial

open scoped BigOperators
open AddMonoidAlgebra

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IntegerPowerMonomial
namespace GaussNormSetting

variable {M' : Type*} [NormedField M'] [IsUltrametricDist M'] {ι : Type*} [Fintype ι] (S : GaussNormSetting M' ι)

noncomputable def piHom : Multiplicative ℝ →* M' := (Units.coeHom M').comp S.π

abbrev SectionPolyAlgebra := AddMonoidAlgebra S.M ℝ

noncomputable def evalPiPolynomial : S.SectionPolyAlgebra →+* M' := (AddMonoidAlgebra.lift S.M M' ℝ S.piHom).toRingHom

lemma evalPiPolynomial_eq_sum (a : S.SectionPolyAlgebra) : S.evalPiPolynomial a = ∑ γ ∈ a.coeff.support, ((a.coeff γ : S.M) : M') * S.piValue γ := by
  simp only [evalPiPolynomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AddMonoidAlgebra.lift_apply]
  rfl

lemma evalPiPolynomial_single (γ : ℝ) (m : S.M) : S.evalPiPolynomial (single γ m) = (m : M') * S.piValue γ := by
  simp only [evalPiPolynomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AddMonoidAlgebra.lift_single]
  rfl

noncomputable def subringAdjoinPi : Subring M' := S.evalPiPolynomial.range

lemma piValue_mem_subringAdjoinPi (γ : ℝ) : S.piValue γ ∈ S.subringAdjoinPi := ⟨single γ 1, by rw [S.evalPiPolynomial_single]; simp⟩

lemma mem_subringAdjoinPi_of_mem_valueField (m : M') (hm : m ∈ S.M) : m ∈ S.subringAdjoinPi := ⟨single 0 ⟨m, hm⟩, by rw [S.evalPiPolynomial_single, S.piValue_zero, mul_one]⟩

lemma eval_mem_subringAdjoinPi (a : S.MonomialAlgebra) : S.eval a ∈ S.subringAdjoinPi := by
  rw [S.eval_eq_sum]
  refine S.subringAdjoinPi.sum_mem fun s _ => ?_
  rw [monomial, ← mul_assoc]
  exact S.subringAdjoinPi.mul_mem (S.mem_subringAdjoinPi_of_mem_valueField _ (S.M.mul_mem (S.F_le_M (a.coeff s).2) (zpowMonomial_mem _ _ S.hxM _))) (S.piValue_mem_subringAdjoinPi _)

lemma coe_piUnits_eq_piValue (a : Multiplicative ℝ) : ((S.π a : M'ˣ) : M') = S.piValue (Multiplicative.toAdd a) := by
  simp [piValue]

lemma closure_le_subringAdjoinPi :
    Subring.closure ((S.M : Set M') ∪ Set.range fun a => ((S.π a : M'ˣ) : M')) ≤ S.subringAdjoinPi := by
  rw [Subring.closure_le]
  rintro z (hz | ⟨a, rfl⟩)
  · exact S.mem_subringAdjoinPi_of_mem_valueField z hz
  · have h := S.piValue_mem_subringAdjoinPi (Multiplicative.toAdd a); rw [← S.coe_piUnits_eq_piValue] at h; exact h

lemma exists_sum_piValue_of_mem_subringAdjoinPi (z : M') (hz : z ∈ S.subringAdjoinPi) :
    ∃ (T : Finset ℝ) (c : ℝ → M'), (∀ γ, c γ ∈ S.M) ∧ z = ∑ γ ∈ T, c γ * S.piValue γ := by
  obtain ⟨a, rfl⟩ := hz
  exact ⟨a.coeff.support, fun γ => ((a.coeff γ : S.M) : M'), fun γ => (a.coeff γ).2, S.evalPiPolynomial_eq_sum a⟩

lemma eval_single_zero_one_eq_piValue (γ : ℝ) : S.eval (single ((0 : ι → ℤ), γ) 1) = S.piValue γ := by
  rw [S.eval_single]; simp [monomial, zpowMonomial_zero]

lemma exists_norm_eval_mul_eq_one (h0 : S.MonomialAlgebra) (hh : S.eval h0 ≠ 0) : ∃ t : S.MonomialAlgebra, ‖S.eval (h0 * t)‖ = 1 ∧ S.eval t ≠ 0 := by
  refine ⟨single ((0 : ι → ℤ), -Real.log ‖S.eval h0‖) 1, ?_, ?_⟩
  · rw [map_mul, S.eval_single_zero_one_eq_piValue, norm_mul, S.norm_piValue, Real.exp_neg, Real.exp_log (norm_pos_iff.mpr hh)]
    exact mul_inv_cancel₀ (norm_ne_zero_iff.mpr hh)
  · rw [S.eval_single_zero_one_eq_piValue]; exact S.piValue_ne_zero _

lemma closure_le_range_eval :
    Subring.closure ((S.F : Set M') ∪ Set.range S.x ∪ Set.range fun a => ((S.π a : M'ˣ) : M')) ≤
      S.eval.range := by
  classical
  rw [Subring.closure_le]
  rintro z ((hz | ⟨i, rfl⟩) | ⟨a, rfl⟩)
  · exact ⟨single 0 ⟨z, hz⟩, by simp [S.eval_single, S.monomial_zero]⟩
  · refine ⟨single (Pi.single i 1, 0) 1, ?_⟩
    rw [S.eval_single, S.monomial_mk_zero]
    simp [zpowMonomial, Pi.single_apply]
  · exact ⟨_, (S.eval_single_zero_one_eq_piValue (Multiplicative.toAdd a)).trans (S.coe_piUnits_eq_piValue a).symm⟩

lemma exists_eval_div_approx_of_subset_closure (K1 K₂ : Subfield M')
    (hK1sub : (K1 : Set M') ⊆ closure ((K₂ ⊔ Subfield.closure (Set.range fun a => ((S.π a : M'ˣ) : M')) :
      Subfield M') : Set M'))
    (happ : ∀ y ∈ K₂, ∀ ε > 0, ∃ z ∈ Subfield.closure ((S.F : Set M') ∪ Set.range S.x), ‖y - z‖ < ε) :
    ∀ z ∈ K1, ∀ η > 0, ∃ g h : S.MonomialAlgebra, ‖S.eval h‖ = 1 ∧ ‖z - S.eval g / S.eval h‖ < η := by
  set Cs := Subfield.closure ((S.F : Set M') ∪ Set.range S.x ∪ Set.range fun a => ((S.π a : M'ˣ) : M'))
    with hCs
  have hK₂ : K₂ ≤ Cs.topologicalClosure := by
    intro y hy
    show y ∈ closure (Cs : Set M')
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨z, hz, hyz⟩ := happ y hy ε hε
    exact ⟨z, Subfield.closure_mono Set.subset_union_left hz, by rw [dist_eq_norm]; exact hyz⟩
  have hπC : Subfield.closure (Set.range fun a => ((S.π a : M'ˣ) : M')) ≤ Cs.topologicalClosure :=
    (Subfield.closure_mono Set.subset_union_right).trans (Subfield.le_topologicalClosure _)
  have hcl : ∀ y ∈ K1, y ∈ closure (Cs : Set M') := by
    intro y hy
    replace hy := hK1sub hy
    exact closure_minimal (fun w hw => (sup_le hK₂ hπC) hw) (Subfield.isClosed_topologicalClosure _) hy
  intro z hz η hη
  obtain ⟨u, hu, hzu⟩ := Metric.mem_closure_iff.mp (hcl z hz) η hη
  rw [dist_eq_norm] at hzu
  obtain ⟨y', hy', w', hw', rfl⟩ := Subfield.mem_closure_iff.mp hu
  obtain ⟨g, rfl⟩ := S.closure_le_range_eval hy'
  obtain ⟨h, rfl⟩ := S.closure_le_range_eval hw'
  by_cases hw0 : S.eval h = 0
  · refine ⟨0, 1, by simp, ?_⟩
    rw [hw0, div_zero] at hzu; simpa using hzu
  · obtain ⟨t, ht1, ht0⟩ := S.exists_norm_eval_mul_eq_one h hw0
    refine ⟨g * t, h * t, ht1, ?_⟩
    rw [map_mul, map_mul, mul_div_mul_right _ _ ht0]; exact hzu

lemma exists_subringAdjoinPi_div_approx_of_dense (hlead : S.HasLeadingMonomial)
    (hdense : ∀ y : M', ∀ ε > 0, ∃ z ∈ S.M ⊔ Subfield.closure (Set.range fun a => ((S.π a : M'ˣ) : M')),
      ‖y - z‖ < ε) :
    ∀ y : M', ∀ η > 0, ∃ G ∈ S.subringAdjoinPi, ∃ h : S.MonomialAlgebra, ‖S.eval h‖ = 1 ∧ ‖y - G / S.eval h‖ < η := by
  classical
  intro y η hη
  obtain ⟨z, hz, hyz⟩ := hdense y (η / 2) (by positivity)
  rw [← Subfield.closure_eq S.M, ← Subfield.closure_union] at hz
  obtain ⟨u, hu, v, hv, rfl⟩ := Subfield.mem_closure_iff.mp hz
  have hu' := S.closure_le_subringAdjoinPi hu
  have hv' := S.closure_le_subringAdjoinPi hv
  by_cases hv0 : v = 0
  · refine ⟨0, S.subringAdjoinPi.zero_mem, 1, by simp, ?_⟩
    rw [hv0, div_zero] at hyz; rw [zero_div]; linarith
  obtain ⟨T, cc, hcc, hvT⟩ := S.exists_sum_piValue_of_mem_subringAdjoinPi v hv'
  set R := ‖v‖ with hR
  have hR0 : 0 < R := norm_pos_iff.mpr hv0
  have hge : ∀ γ ∈ T, ‖cc γ‖ * Real.exp γ ≤ R := by
    intro γ hγ
    rw [hR, hvT]; exact S.hgauss T cc hcc γ hγ
  have H : ∀ γ, ∃ (f : S.F) (β : ι → ℤ), cc γ ≠ 0 → ‖cc γ - (f : M') * zpowMonomial S.x β‖ < ‖cc γ‖ := by
    intro γ
    by_cases h0 : cc γ = 0
    · exact ⟨0, 0, fun h => absurd h0 h⟩
    · obtain ⟨f, hf, β, hβ⟩ := hlead (cc γ) (hcc γ) h0
      exact ⟨⟨f, hf⟩, β, fun _ => hβ⟩
  choose f β hfβ using H
  set Ta := T.filter (fun γ => ‖cc γ‖ * Real.exp γ = R) with hTa
  have hcT : ∀ γ ∈ Ta, cc γ ≠ 0 := by
    intro γ hγ h0
    have := (Finset.mem_filter.mp hγ).2
    rw [h0, norm_zero, zero_mul] at this
    exact hR0.ne this
  set h₀ : S.MonomialAlgebra := ∑ γ ∈ Ta, single (β γ, γ) (f γ) with hh₀
  have hv₀ : S.eval h₀ = ∑ γ ∈ T, (if γ ∈ Ta then (f γ : M') * zpowMonomial S.x (β γ) else 0) * S.piValue γ := by
    rw [hh₀, map_sum]
    simp only [S.eval_single, monomial, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun γ _ => by ring
    ext γ; simp [hTa]
  have hdiff : ‖v - S.eval h₀‖ < R := by
    rw [hv₀, hvT, ← Finset.sum_sub_distrib]
    simp only [← sub_mul]
    refine norm_sum_lt _ _ hR0 fun γ hγ => ?_
    rw [norm_mul, S.norm_piValue]
    by_cases hγa : γ ∈ Ta
    · rw [if_pos hγa, ← (Finset.mem_filter.mp hγa).2]
      exact mul_lt_mul_of_pos_right (hfβ γ (hcT γ hγa)) (Real.exp_pos _)
    · rw [if_neg hγa, sub_zero]
      exact lt_of_le_of_ne (hge γ hγ) fun h => hγa (Finset.mem_filter.mpr ⟨hγ, h⟩)
  have hv₀n : ‖S.eval h₀‖ = R := norm_eq_of_norm_sub_lt hdiff
  have hv₀0 : S.eval h₀ ≠ 0 := by intro h; rw [h, norm_zero] at hv₀n; exact hR0.ne hv₀n
  set θ := ‖S.eval h₀ - v‖ / R with hθ
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one hR0, norm_sub_rev]; exact hdiff
  have hθ0 : 0 ≤ θ := by positivity
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (x := η / 2 / (‖u / v‖ + 1)) (by positivity) hθ1
  set v₀ := S.eval h₀ with hv₀def
  set Sg := ∑ i ∈ Finset.range K, v₀ ^ i * (v₀ - v) ^ (K - 1 - i) with hSg
  have hgeom : Sg * v = v₀ ^ K - (v₀ - v) ^ K := by
    have := geom_sum₂_mul v₀ (v₀ - v) K
    rw [sub_sub_cancel] at this; exact this
  have hSgm : Sg ∈ S.subringAdjoinPi := S.subringAdjoinPi.sum_mem fun i _ =>
    S.subringAdjoinPi.mul_mem (S.subringAdjoinPi.pow_mem (S.eval_mem_subringAdjoinPi h₀) _) (S.subringAdjoinPi.pow_mem (S.subringAdjoinPi.sub_mem (S.eval_mem_subringAdjoinPi h₀) hv') _)
  have happrox : ‖u / v - u * Sg / v₀ ^ K‖ < η / 2 := by
    have e : u / v - u * Sg / v₀ ^ K = u / v * ((v₀ - v) ^ K / v₀ ^ K) := by
      have hvK : v₀ ^ K ≠ 0 := pow_ne_zero _ hv₀0
      have e0 : (v₀ - v) ^ K = v₀ ^ K - Sg * v := by rw [hgeom]; ring
      rw [e0]
      field_simp
    have hn : ‖u / v - u * Sg / v₀ ^ K‖ = ‖u / v‖ * θ ^ K := by
      rw [e, norm_mul, norm_div ((v₀ - v) ^ K), norm_pow, norm_pow, hv₀n, hθ, div_pow]
    rw [hn]
    have h1 : ‖u / v‖ * θ ^ K ≤ (‖u / v‖ + 1) * θ ^ K :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hθ0 K)
    have h2 : (‖u / v‖ + 1) * θ ^ K < η / 2 := by
      rw [lt_div_iff₀ (by positivity)] at hK; linarith [hK]
    linarith
  obtain ⟨t, ht1, ht0⟩ := S.exists_norm_eval_mul_eq_one (h₀ ^ K) (by rw [map_pow]; exact pow_ne_zero _ hv₀0)
  refine ⟨u * Sg * S.eval t, S.subringAdjoinPi.mul_mem (S.subringAdjoinPi.mul_mem hu' hSgm) (S.eval_mem_subringAdjoinPi t), h₀ ^ K * t, ht1, ?_⟩
  rw [map_mul, map_pow, mul_div_mul_right _ _ ht0, ← hv₀def]
  have e2 : y - u * Sg / v₀ ^ K = (y - u / v) + (u / v - u * Sg / v₀ ^ K) := by ring
  rw [e2]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (by linarith) (by linarith))

end GaussNormSetting
end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IntegerPowerMonomial

open scoped BigOperators
open AddMonoidAlgebra

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IntegerPowerMonomial

lemma exists_lt_one_forall_le_of_lt_one {τ : Type*} [Fintype τ] (f : τ → ℝ) (h : ∀ t, f t < 1) :
    ∃ q < 1, ∀ t, f t ≤ q := by
  classical
  rcases isEmpty_or_nonempty τ with hτ | hτ
  · exact ⟨0, zero_lt_one, fun t => (IsEmpty.false t).elim⟩
  · refine ⟨Finset.univ.sup' Finset.univ_nonempty f, ?_, fun t => Finset.le_sup' f (Finset.mem_univ t)⟩
    rw [Finset.sup'_lt_iff]; exact fun t _ => h t

lemma exists_one_lt_mul_pow_lt_one {q : ℝ} (hq : q < 1) (P : ℕ) : ∃ E : ℝ, 1 < E ∧ q * E ^ P < 1 := by
  rcases le_or_gt q 0 with hq0 | hq0
  · exact ⟨2, one_lt_two, lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hq0 (by positivity)) one_pos⟩
  · have hq' : 1 < 1 / q := by rw [lt_div_iff₀ hq0]; linarith
    refine ⟨(1 / q) ^ (1 / ((P : ℝ) + 1)), Real.one_lt_rpow hq' (by positivity), ?_⟩
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have h1 : (1 / q) ^ (1 / ((P : ℝ) + 1) * P) < (1 / q) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hq' (by rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith)
    rw [Real.rpow_one] at h1
    calc q * (1 / q) ^ (1 / ((P : ℝ) + 1) * P) < q * (1 / q) := mul_lt_mul_of_pos_left h1 hq0
      _ = 1 := by field_simp

namespace GaussNormSetting

variable {M' : Type*} [NormedField M'] [IsUltrametricDist M'] {ι : Type*} [Fintype ι] (S : GaussNormSetting M' ι)

lemma exists_weight_eq_one_approx_of_dense (K1 : Subfield M')
    (hdK1 : ∀ z ∈ K1, ∀ η > 0, ∃ g h : S.MonomialAlgebra, ‖S.eval h‖ = 1 ∧ ‖z - S.eval g / S.eval h‖ < η)
    {N c : ℕ} (D : ℕ) (β0 : Fin N → Fin (D + 1) → Fin c → M') (hβK : ∀ l i b, β0 l i b ∈ K1)
    (hβ1 : ∀ l i b, ‖β0 l i b‖ ≤ 1) :
    ∃ h : Fin c → S.MonomialAlgebra, (∀ b, ‖S.eval (h b)‖ = 1) ∧ ∃ a : Fin N → Fin (D + 1) → Fin c → S.MonomialAlgebra,
      (∀ l i b, ∀ s ∈ (a l i b).coeff.support, S.weight s = 1) ∧
      ∃ q < 1, ∀ l i b, ‖S.eval (h b) * β0 l i b - S.eval (a l i b)‖ ≤ q := by
  classical
  have H := fun l i b => hdK1 (β0 l i b) (hβK l i b) (1 / 2) (by norm_num)
  choose g hh hhh hgh using H
  set h : Fin c → S.MonomialAlgebra := fun b => ∏ li : Fin N × Fin (D + 1), hh li.1 li.2 b with hdef
  have hnorm1 : ∀ (b : Fin c) (T : Finset (Fin N × Fin (D + 1))), ‖S.eval (∏ li ∈ T, hh li.1 li.2 b)‖ = 1 := by
    intro b T
    rw [map_prod, norm_prod]; exact Finset.prod_eq_one fun li _ => hhh _ _ _
  have hh1 : ∀ b, ‖S.eval (h b)‖ = 1 := fun b => hnorm1 b _
  set G : Fin N → Fin (D + 1) → Fin c → S.MonomialAlgebra := fun l i b =>
    g l i b * ∏ li ∈ Finset.univ.erase (l, i), hh li.1 li.2 b with hGdef
  have hGerr : ∀ l i b, ‖S.eval (h b) * β0 l i b - S.eval (G l i b)‖ < 1 / 2 := by
    intro l i b
    have e1 : h b = hh l i b * ∏ li ∈ Finset.univ.erase (l, i), hh li.1 li.2 b :=
      (Finset.mul_prod_erase Finset.univ (fun li : Fin N × Fin (D + 1) => hh li.1 li.2 b)
        (Finset.mem_univ (l, i))).symm
    have hne : S.eval (hh l i b) ≠ 0 := by
      intro h0; have := hhh l i b; rw [h0, norm_zero] at this; exact zero_ne_one this
    have e2 : S.eval (h b) * β0 l i b - S.eval (G l i b) = S.eval (∏ li ∈ Finset.univ.erase (l, i), hh li.1 li.2 b) *
        (S.eval (hh l i b) * (β0 l i b - S.eval (g l i b) / S.eval (hh l i b))) := by
      rw [e1, hGdef]; simp only [map_mul]; field_simp
    rw [e2, norm_mul, norm_mul, hnorm1, hhh, one_mul, one_mul]; exact hgh l i b
  have hGle : ∀ l i b, ∀ s ∈ (G l i b).coeff.support, S.weight s ≤ 1 := by
    intro l i b
    rw [← S.norm_eval_le_one_iff]
    have e : S.eval (G l i b) = S.eval (h b) * β0 l i b - (S.eval (h b) * β0 l i b - S.eval (G l i b)) := by ring
    rw [e]
    refine le_trans (by rw [sub_eq_add_neg]; exact IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
    · rw [norm_mul, hh1, one_mul]; exact hβ1 l i b
    · rw [norm_neg]; linarith [hGerr l i b]
  set a : Fin N → Fin (D + 1) → Fin c → S.MonomialAlgebra := fun l i b =>
    AddMonoidAlgebra.ofCoeff ((G l i b).coeff.filter fun s => S.weight s = 1) with hadef
  have ha1 : ∀ l i b, ∀ s ∈ (a l i b).coeff.support, S.weight s = 1 := by
    intro l i b s hs
    simp only [hadef, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.support_filter, Finset.mem_filter] at hs
    exact hs.2
  have hrest : ∀ l i b, ‖S.eval (G l i b - a l i b)‖ < 1 := by
    intro l i b
    have hco : (G l i b - a l i b).coeff = (G l i b).coeff.filter fun s => ¬ S.weight s = 1 := by
      have hac : (a l i b).coeff = (G l i b).coeff.filter (fun s => S.weight s = 1) := rfl
      rw [AddMonoidAlgebra.coeff_sub, hac]
      rw [sub_eq_iff_eq_add, add_comm, Finsupp.filter_add_filter_not]
    have hlt : ∀ s ∈ (G l i b - a l i b).coeff.support, S.weight s < 1 := by
      intro s hs
      rw [hco, Finsupp.support_filter, Finset.mem_filter] at hs
      exact lt_of_le_of_ne (hGle l i b s hs.1) hs.2
    obtain ⟨q1, hq1, hq1'⟩ := exists_lt_one_forall_le_of_lt_one (τ := ↥(G l i b - a l i b).coeff.support)
      (fun s => S.weight s) fun s => hlt s s.2
    exact lt_of_le_of_lt (S.norm_eval_le _ (le_max_right q1 0) fun s hs =>
      (hq1' ⟨s, hs⟩).trans (le_max_left _ _)) (max_lt hq1 zero_lt_one)
  refine ⟨h, hh1, a, ha1, ?_⟩
  obtain ⟨q, hq, hq'⟩ := exists_lt_one_forall_le_of_lt_one (τ := Fin N × Fin (D + 1) × Fin c)
    (fun t => ‖S.eval (h t.2.2) * β0 t.1 t.2.1 t.2.2 - S.eval (a t.1 t.2.1 t.2.2)‖) (fun t => by
      have e : S.eval (h t.2.2) * β0 t.1 t.2.1 t.2.2 - S.eval (a t.1 t.2.1 t.2.2) =
          (S.eval (h t.2.2) * β0 t.1 t.2.1 t.2.2 - S.eval (G t.1 t.2.1 t.2.2)) +
            S.eval (G t.1 t.2.1 t.2.2 - a t.1 t.2.1 t.2.2) := by rw [map_sub]; ring
      rw [e]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
        (max_lt (by linarith [hGerr t.1 t.2.1 t.2.2]) (hrest _ _ _)))
  exact ⟨q, hq, fun l i b => hq' (l, i, b)⟩

end GaussNormSetting
end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IntegerPowerMonomial

open scoped BigOperators
open AddMonoidAlgebra

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IntegerPowerMonomial
namespace GaussNormSetting

variable {M' : Type*} [NormedField M'] [IsUltrametricDist M'] {ι : Type*} [Fintype ι] (S : GaussNormSetting M' ι)
variable (p : ℕ) [Fact p.Prime] [CharP M' p]

lemma distToSubfield_le (x : M') (K : Subfield M') (c : M') (hc : c ∈ K) : Desingularization.LogResolution.AlgClosedValuedFields.distToSubfield x K ≤ ‖x - c‖ :=
  ciInf_le (f := fun c : K => ‖x - (c : M')‖) ⟨0, by rintro _ ⟨c, rfl⟩; exact norm_nonneg _⟩ ⟨c, hc⟩

lemma exists_norm_sub_lt_of_distToSubfield_lt (x : M') (K : Subfield M') {r : ℝ} (h : Desingularization.LogResolution.AlgClosedValuedFields.distToSubfield x K < r) : ∃ c ∈ K, ‖x - c‖ < r := by
  obtain ⟨⟨c, hc⟩, h'⟩ := exists_lt_of_ciInf_lt (f := fun c : K => ‖x - (c : M')‖) h
  exact ⟨c, hc, h'⟩

theorem distLtOneOfAdditiveSystem_of_hasLeadingMonomial (hlead : S.HasLeadingMonomial) (K1 : Subfield M') (hevK1 : ∀ a, S.eval a ∈ K1)
    (hK1imm : ∀ x : M', x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖)
    (hdK1 : ∀ z ∈ K1, ∀ η > 0, ∃ g h : S.MonomialAlgebra, ‖S.eval h‖ = 1 ∧ ‖z - S.eval g / S.eval h‖ < η)
    (hdM : ∀ y : M', ∀ η > 0, ∃ G ∈ S.subringAdjoinPi, ∃ h : S.MonomialAlgebra, ‖S.eval h‖ = 1 ∧ ‖y - G / S.eval h‖ < η) :
    Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.DistLtOneOfAdditiveSystem p K1 := by
  classical
  intro N c d α hα han ξ hdd hrhs l₀
  by_contra hcon
  have hp : p.Prime := Fact.out
  set D := Finset.univ.sup d with hD
  have hdD : ∀ l, d l ≤ D := fun l => Finset.le_sup (Finset.mem_univ l)
  obtain ⟨h, hh1, a', ha'1, q0, hq01, hq0⟩ := S.exists_weight_eq_one_approx_of_dense K1 hdK1 D (fun l i b => α l i b)
    (fun l i b => (hα l i b).1) (fun l i b => (hα l i b).2)
  set q := max q0 0 with hqdef
  have hq1 : q < 1 := max_lt hq01 zero_lt_one
  have hqnn : 0 ≤ q := le_max_right _ _
  let a : Fin N → ℕ → Fin c → S.MonomialAlgebra := fun l i b =>
    if hi : i ≤ D then a' l ⟨i, Nat.lt_succ_of_le hi⟩ b else 0
  have ha1 : ∀ l i b, ∀ s ∈ (a l i b).coeff.support, S.weight s = 1 := by
    intro l i b s hs
    by_cases hi : i ≤ D
    · simp only [a, dif_pos hi] at hs; exact ha'1 _ _ _ s hs
    · simp [a, dif_neg hi] at hs
  have haq : ∀ l i b, i ≤ D → ‖S.eval (h b) * α l i b - S.eval (a l i b)‖ ≤ q := by
    intro l i b hi
    simp only [a, dif_pos hi]
    exact (hq0 l ⟨i, Nat.lt_succ_of_le hi⟩ b).trans (le_max_left _ _)
  have hale : ∀ l i b, ‖S.eval (a l i b)‖ ≤ 1 := fun l i b =>
    S.norm_eval_le _ zero_le_one fun s hs => (ha1 l i b s hs).le
  set P := p ^ D with hP
  obtain ⟨E, hE1, hqE⟩ := exists_one_lt_mul_pow_lt_one hq1 P
  have hc : ∀ l, ∃ cl ∈ K1, ‖ξ l - cl‖ < E := fun l =>
    exists_norm_sub_lt_of_distToSubfield_lt (ξ l) K1 ((hdd l).trans_lt hE1)
  choose cc hcc hccE using hc
  set ξ1 : Fin N → M' := fun l => ξ l - cc l with hξ1
  have hn : ∀ b, ∃ nb ∈ K1, ‖(∑ l, ∑ i ∈ Finset.range (d l + 1), α l i b * ξ l ^ p ^ i) - nb‖ < 1 :=
    fun b => exists_norm_sub_lt_of_distToSubfield_lt _ K1 (hrhs b)
  choose nb hnb hnbl using hn
  set P1 : (Fin N → M') → Fin c → M' := fun z b =>
    ∑ l, ∑ i ∈ Finset.range (d l + 1), S.eval (a l i b) * z l ^ p ^ i with hP1
  set n1 : Fin c → M' := fun b =>
    S.eval (h b) * (nb b - ∑ l, ∑ i ∈ Finset.range (d l + 1), α l i b * cc l ^ p ^ i) with hn1
  have hn1K : ∀ b, n1 b ∈ K1 := by
    intro b
    refine K1.mul_mem (hevK1 _) (K1.sub_mem (hnb b) (K1.sum_mem fun l _ => K1.sum_mem fun i _ =>
      K1.mul_mem (hα l i b).1 (K1.pow_mem (hcc l) _)))
  have hP1n1 : ∀ b, ‖P1 ξ1 b - n1 b‖ < 1 := by
    intro b
    have hsub : (∑ l, ∑ i ∈ Finset.range (d l + 1), α l i b * ξ1 l ^ p ^ i) =
        (∑ l, ∑ i ∈ Finset.range (d l + 1), α l i b * ξ l ^ p ^ i) -
          ∑ l, ∑ i ∈ Finset.range (d l + 1), α l i b * cc l ^ p ^ i := sum_mul_sub_pow_pow_eq_sub p d α ξ cc b
    have hs2 : (∑ l, ∑ i ∈ Finset.range (d l + 1), -(S.eval (h b) * α l i b - S.eval (a l i b)) * ξ1 l ^ p ^ i) =
        P1 ξ1 b - S.eval (h b) * ∑ l, ∑ i ∈ Finset.range (d l + 1), α l i b * ξ1 l ^ p ^ i := by
      simp only [hP1, neg_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    have e : P1 ξ1 b - n1 b = (∑ l, ∑ i ∈ Finset.range (d l + 1),
        -(S.eval (h b) * α l i b - S.eval (a l i b)) * ξ1 l ^ p ^ i) +
        S.eval (h b) * ((∑ l, ∑ i ∈ Finset.range (d l + 1), α l i b * ξ l ^ p ^ i) - nb b) := by
      rw [hs2, hsub]
      simp only [hn1]
      ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · refine norm_sum_lt _ _ one_pos fun l _ => norm_sum_lt _ _ one_pos fun i hi => ?_
      have hi' : i ≤ D := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans (hdD l)
      rw [norm_mul, norm_neg, norm_pow]
      calc ‖S.eval (h b) * α l i b - S.eval (a l i b)‖ * ‖ξ1 l‖ ^ p ^ i ≤ q * E ^ P := by
            refine mul_le_mul (haq l i b hi') ?_ (by positivity) hqnn
            calc ‖ξ1 l‖ ^ p ^ i ≤ E ^ p ^ i := pow_le_pow_left₀ (norm_nonneg _) (hccE l).le _
              _ ≤ E ^ P := pow_le_pow_right₀ hE1.le (Nat.pow_le_pow_right hp.pos hi')
        _ < 1 := hqE
    · rw [norm_mul, hh1, one_mul]; exact hnbl b
  have happ : ∀ l, ∃ G ∈ S.subringAdjoinPi, ∃ k : S.MonomialAlgebra, ‖S.eval k‖ = 1 ∧ ‖ξ1 l - G / S.eval k‖ < 1 :=
    fun l => hdM (ξ1 l) 1 one_pos
  choose G hG k hk1 hkG using happ
  have happ' : ∀ b, ∃ g k : S.MonomialAlgebra, ‖S.eval k‖ = 1 ∧ ‖n1 b - S.eval g / S.eval k‖ < 1 :=
    fun b => hdK1 (n1 b) (hn1K b) 1 one_pos
  choose g' k' hk'1 hk'g using happ'
  have hne : ∀ z : S.MonomialAlgebra, ‖S.eval z‖ = 1 → S.eval z ≠ 0 := fun z hz h0 => by
    rw [h0, norm_zero] at hz; exact zero_ne_one hz
  set f : S.MonomialAlgebra := (∏ l, k l) * ∏ b, k' b with hf
  have hf1 : ‖S.eval f‖ = 1 := by
    rw [hf, map_mul, map_prod, map_prod, norm_mul, norm_prod, norm_prod,
      Finset.prod_eq_one fun l _ => hk1 l, Finset.prod_eq_one fun b _ => hk'1 b, one_mul]
  have hf0 : S.eval f ≠ 0 := hne f hf1
  have hfK : S.eval f ∈ K1 := hevK1 f
  set fl : Fin N → S.MonomialAlgebra := fun l => (∏ l' ∈ Finset.univ.erase l, k l') * ∏ b, k' b with hfl
  have hffl : ∀ l, S.eval f = S.eval (k l) * S.eval (fl l) := by
    intro l
    rw [hf, hfl, ← map_mul, ← mul_assoc, Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
  set fb : Fin c → S.MonomialAlgebra := fun b => (∏ l, k l) * ∏ b' ∈ Finset.univ.erase b, k' b' with hfb
  have hffb : ∀ b, S.eval f = S.eval (k' b) * S.eval (fb b) := by
    intro b
    rw [hf, hfb, ← map_mul, ← Finset.mul_prod_erase Finset.univ k' (Finset.mem_univ b)]
    ring_nf
  set e : Fin N → ℕ := fun l => p ^ (D - d l) with he
  have heP : ∀ l, p ^ d l * e l = P := by
    intro l; rw [he, hP, ← pow_add, Nat.add_sub_cancel' (hdD l)]
  have he1 : ∀ l, 1 ≤ e l := fun l => Nat.one_le_pow _ _ hp.pos
  set Gk : Fin N → M' := fun l => G l / S.eval (k l) with hGk
  set ξ2 : Fin N → M' := fun l => S.eval f ^ (e l - 1) * G l * S.eval (fl l) with hξ2
  have hξ2' : ∀ l, ξ2 l = S.eval f ^ e l * Gk l := by
    intro l
    have hk0 := hne (k l) (hk1 l)
    simp only [hξ2, hGk]
    rw [hffl l]
    conv_rhs => rw [← Nat.sub_add_cancel (he1 l), pow_succ]
    field_simp <;> ring
  have hξ2SR : ∀ l, ξ2 l ∈ S.subringAdjoinPi := fun l =>
    S.subringAdjoinPi.mul_mem (S.subringAdjoinPi.mul_mem (S.subringAdjoinPi.pow_mem (S.eval_mem_subringAdjoinPi f) _) (hG l)) (S.eval_mem_subringAdjoinPi _)
  have hrep : ∀ l, ∃ (T : Finset ℝ) (m : ℝ → M'), (∀ γ, m γ ∈ S.M) ∧ ξ2 l = ∑ γ ∈ T, m γ * S.piValue γ :=
    fun l => S.exists_sum_piValue_of_mem_subringAdjoinPi _ (hξ2SR l)
  choose GG m hm hξrep using hrep
  have hxiv : ∀ l, S.piSum (GG l) (m l) = ξ2 l := fun l => (hξrep l).symm
  set α2 : Fin N → ℕ → Fin c → S.MonomialAlgebra := fun l i b => a l i b * f ^ (P - p ^ i * e l) with hα2
  set n2 : Fin c → S.MonomialAlgebra := fun b => g' b * fb b * f ^ (P - 1) with hn2
  have hPpos : 1 ≤ P := Nat.one_le_pow _ _ hp.pos
  have hα2d : ∀ l b, α2 l (d l) b = a l (d l) b := by
    intro l b; simp only [hα2, heP, Nat.sub_self, pow_zero, mul_one]
  have hexp : ∀ l i, i ≤ d l → P - p ^ i * e l + e l * p ^ i = P := by
    intro l i hi
    rw [mul_comm (e l), Nat.sub_add_cancel]
    rw [← heP l]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos hi)
  refine S.false_of_one_lt_norm_piSum_sub_eval p hlead d GG m α2 n2 hm ?_ ?_ ?_ ?_ l₀ ?_
  · intro l b s hs; rw [hα2d] at hs; exact ha1 l (d l) b s hs
  · intro l i b
    simp only [hα2, map_mul, map_pow, norm_mul, norm_pow, hf1, one_pow, mul_one]; exact hale l i b
  · intro x l₀'
    have : Nonempty (Fin N) := ⟨l₀'⟩
    obtain ⟨l₁, -, hl₁⟩ := Finset.exists_max_image Finset.univ (fun l => ‖x l‖ ^ p ^ d l) Finset.univ_nonempty
    obtain ⟨b, hb⟩ := han x l₁
    refine ⟨b, ?_⟩
    simp only [hα2d]
    have hX : ‖x l₀'‖ ^ p ^ d l₀' ≤ ‖x l₁‖ ^ p ^ d l₁ := hl₁ l₀' (Finset.mem_univ _)
    refine hX.trans ?_
    set X := ‖x l₁‖ ^ p ^ d l₁ with hXdef
    rcases (show 0 ≤ X by positivity).lt_or_eq with hX0 | hX0
    · have e : (∑ l, S.eval (a l (d l) b) * x l ^ p ^ d l) =
          S.eval (h b) * (∑ l, α l (d l) b * x l ^ p ^ d l) +
            ∑ l, -(S.eval (h b) * α l (d l) b - S.eval (a l (d l) b)) * x l ^ p ^ d l := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      have h1 : ‖S.eval (h b) * (∑ l, α l (d l) b * x l ^ p ^ d l)‖ ≥ X := by
        rw [norm_mul, hh1, one_mul]; exact hb
      have h2 : ‖∑ l, -(S.eval (h b) * α l (d l) b - S.eval (a l (d l) b)) * x l ^ p ^ d l‖ < X := by
        refine norm_sum_lt _ _ hX0 fun l _ => ?_
        rw [norm_mul, norm_neg, norm_pow]
        calc ‖S.eval (h b) * α l (d l) b - S.eval (a l (d l) b)‖ * ‖x l‖ ^ p ^ d l ≤ q * X :=
              mul_le_mul (haq l (d l) b (hdD l)) (hl₁ l (Finset.mem_univ _)) (by positivity) hqnn
          _ < X := by nlinarith
      rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by linarith), le_max_iff]
      exact Or.inl h1
    · rw [← hX0]; exact norm_nonneg _
  · intro b
    simp only [hxiv]
    have hterm : ∀ l i, i ∈ Finset.range (d l + 1) →
        S.eval (α2 l i b) * ξ2 l ^ p ^ i = S.eval f ^ P * (S.eval (a l i b) * Gk l ^ p ^ i) := by
      intro l i hi
      have hi' : i ≤ d l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [hξ2', hα2, map_mul, map_pow, mul_pow, ← pow_mul]
      conv_rhs => rw [← hexp l i hi', pow_add]
      ring
    have hsum : (∑ l, ∑ i ∈ Finset.range (d l + 1), S.eval (α2 l i b) * ξ2 l ^ p ^ i) =
        S.eval f ^ P * P1 Gk b := by
      simp only [hP1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i hi => hterm l i hi
    have hn2e : S.eval (n2 b) = S.eval f ^ P * (S.eval (g' b) / S.eval (k' b)) := by
      have hk0 := hne (k' b) (hk'1 b)
      simp only [hn2, map_mul, map_pow]
      rw [hffb b]
      conv_rhs => rw [← Nat.sub_add_cancel hPpos, pow_succ]
      field_simp <;> ring
    have hP1sub := sum_mul_sub_pow_pow_eq_sub p d (fun l i b => S.eval (a l i b)) ξ1 (fun l => ξ1 l - Gk l) b
    simp only [sub_sub_cancel] at hP1sub
    have hsmall : ‖P1 (fun l => ξ1 l - Gk l) b‖ < 1 := by
      refine norm_sum_lt _ _ one_pos fun l _ => norm_sum_lt _ _ one_pos fun i _ => ?_
      rw [norm_mul, norm_pow]
      calc ‖S.eval (a l i b)‖ * ‖ξ1 l - Gk l‖ ^ p ^ i ≤ 1 * ‖ξ1 l - Gk l‖ ^ p ^ i :=
            mul_le_mul_of_nonneg_right (hale l i b) (by positivity)
        _ < 1 := by
            rw [one_mul]; exact pow_lt_one₀ (norm_nonneg _) (hkG l) (pow_ne_zero _ hp.ne_zero)
    have e : (∑ l, ∑ i ∈ Finset.range (d l + 1), S.eval (α2 l i b) * ξ2 l ^ p ^ i) - S.eval (n2 b) =
        S.eval f ^ P * (((P1 ξ1 b - n1 b) + (n1 b - S.eval (g' b) / S.eval (k' b))) +
          -P1 (fun l => ξ1 l - Gk l) b) := by
      rw [hsum, hn2e]
      have : P1 Gk b = P1 ξ1 b - P1 (fun l => ξ1 l - Gk l) b := hP1sub
      rw [this]; ring
    rw [e, norm_mul, norm_pow, hf1, one_pow, one_mul]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ (by rw [norm_neg]; exact hsmall))
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hP1n1 b) (hk'g b))
  · have hge : ∀ C ∈ K1, 1 ≤ ‖ξ2 l₀ - C‖ := by
      intro C hC
      by_contra hlt
      rw [not_le] at hlt
      have hu0 : S.eval f ^ e l₀ ≠ 0 := pow_ne_zero _ hf0
      have hu1 : ‖S.eval f ^ e l₀‖ = 1 := by rw [norm_pow, hf1, one_pow]
      have hC' : cc l₀ + C / S.eval f ^ e l₀ ∈ K1 :=
        K1.add_mem (hcc l₀) (K1.div_mem hC (K1.pow_mem hfK _))
      apply hcon
      refine lt_of_le_of_lt (distToSubfield_le _ _ _ hC') ?_
      have e : ξ l₀ - (cc l₀ + C / S.eval f ^ e l₀) = (ξ1 l₀ - Gk l₀) + (ξ2 l₀ - C) / S.eval f ^ e l₀ := by
        rw [hξ2' l₀]; simp only [hξ1]; field_simp; ring
      rw [e]
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hkG l₀) ?_)
      rw [norm_div, hu1, div_one]; exact hlt
    intro y
    rw [hxiv]
    have h1 := hge (S.eval y) (hevK1 y)
    refine lt_of_le_of_ne h1 fun h1e => ?_
    have hne' : ξ2 l₀ - S.eval y ≠ 0 := by intro h0; rw [h0, norm_zero] at h1e; exact one_ne_zero h1e
    obtain ⟨c', hc', hlt⟩ := hK1imm _ hne'
    have := hge (S.eval y + c') (K1.add_mem (hevK1 y) hc')
    rw [← h1e] at hlt
    rw [← sub_sub] at this
    linarith

end GaussNormSetting
end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IntegerPowerMonomial

open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IntegerPowerMonomial

open Classical

variable {M' : Type*} [NormedField M'] {r : ℕ} (x'' : Fin r → M')

noncomputable def extendByZero (b : {l : Fin r // x'' l ≠ 0} → ℤ) : Fin r → ℤ := fun l => if h : x'' l ≠ 0 then b ⟨l, h⟩ else 0

lemma extendByZero_injective : Function.Injective (extendByZero x'') := by
  intro b b' h
  funext i
  have := congrFun h i.1
  simpa [extendByZero, dif_pos i.2] using this

lemma intMonomial_extendByZero (b : {l : Fin r // x'' l ≠ 0} → ℤ) :
    Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.intMonomial x'' (extendByZero x'' b) = zpowMonomial (fun i : {l : Fin r // x'' l ≠ 0} => x'' i.1) b := by
  classical
  unfold Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.intMonomial zpowMonomial
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun l => x'' l ≠ 0)]
  have h2 : ∏ l : {l : Fin r // ¬ x'' l ≠ 0}, x'' l.1 ^ extendByZero x'' b l.1 = 1 :=
    Finset.prod_eq_one fun l _ => by simp [extendByZero, dif_neg l.2]
  rw [h2, mul_one]
  exact Finset.prod_congr rfl fun l _ => by simp [extendByZero, dif_pos l.2]

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IntegerPowerMonomial

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IntegerPowerMonomial

theorem distLtOneOfAdditiveSystem_of_subset_closure_sup (p : ℕ) [Fact p.Prime] {M' : Type*} [NormedField M'] [IsUltrametricDist M'] [CharP M' p]
    (K₂ K1 M : Subfield M') (π : Multiplicative ℝ →* M'ˣ) (F' : Subfield M') (r : ℕ) (x'' : Fin r → M')
    (hπ : ∀ a, ‖((π a : M'ˣ) : M')‖ = Real.exp (Multiplicative.toAdd a)) (hF' : ∀ f ∈ F', f ≠ 0 → ‖f‖ = 1)
    (hF'K₂ : F' ≤ K₂) (hxK₂ : ∀ l, x'' l ∈ K₂)
    (hK₂app : ∀ y ∈ K₂, ∀ ε > 0, ∃ z ∈ Subfield.closure ((F' : Set M') ∪ Set.range x''), ‖y - z‖ < ε)
    (hmax : ∀ (N : ℕ) (f : Fin N → F') (b : Fin N → Fin r → ℤ), Function.Injective b →
      ‖∑ i, (f i : M') * intMonomial x'' (b i)‖ = ⨆ i, ‖(f i : M')‖ * ‖intMonomial x'' (b i)‖)
    (hind : ∀ b : Fin r → ℤ, ‖intMonomial x'' b‖ = 1 → b = 0)
    (hK₂M : K₂ ≤ M) (himm : ∀ x ∈ M, x ≠ 0 → ∃ c ∈ K₂, ‖x - c‖ < ‖x‖) (hgauss : IsGaussSection M π)
    (hdense : ∀ y : M', ∀ ε > 0, ∃ z ∈ M ⊔ Subfield.closure (Set.range fun a => ((π a : M'ˣ) : M')), ‖y - z‖ < ε)
    (hK₂K1 : K₂ ≤ K1) (hπK1' : ∀ a, ((π a : M'ˣ) : M') ∈ K1)
    (hK1sub : (K1 : Set M') ⊆ closure ((K₂ ⊔ Subfield.closure (Set.range fun a => ((π a : M'ˣ) : M')) :
      Subfield M') : Set M'))
    (hK1imm : ∀ x : M', x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.DistLtOneOfAdditiveSystem p K1 := by
  classical
  set ι := {l : Fin r // x'' l ≠ 0}
  set x : ι → M' := fun i => x'' i.1 with hx
  have hmax' : ∀ (T : Finset (ι → ℤ)) (f : (ι → ℤ) → M'), (∀ b, f b ∈ F') →
      ∀ b ∈ T, ‖f b‖ * ‖zpowMonomial x b‖ ≤ ‖∑ b' ∈ T, f b' * zpowMonomial x b'‖ := by
    intro T f hf b hb
    set e := T.equivFin
    have hinj : Function.Injective fun i : Fin T.card => Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IntegerPowerMonomial.extendByZero x'' (e.symm i).1 :=
      fun i j h => e.symm.injective (Subtype.ext (extendByZero_injective x'' h))
    have H := hmax T.card (fun i => ⟨f (e.symm i).1, hf _⟩) (fun i => Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IntegerPowerMonomial.extendByZero x'' (e.symm i).1) hinj
    have hs : (∑ i : Fin T.card, ((⟨f (e.symm i).1, hf _⟩ : F') : M') * intMonomial x'' (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IntegerPowerMonomial.extendByZero x'' (e.symm i).1)) =
        ∑ b' ∈ T, f b' * zpowMonomial x b' := by
      simp only [intMonomial_extendByZero]
      rw [Equiv.sum_comp e.symm (fun t : T => f t.1 * zpowMonomial x t.1), Finset.sum_coe_sort T (fun b' => f b' * zpowMonomial x b')]
    rw [hs] at H
    rw [H]
    have := le_ciSup (f := fun i : Fin T.card => ‖((⟨f (e.symm i).1, hf _⟩ : F') : M')‖ *
      ‖intMonomial x'' (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IntegerPowerMonomial.extendByZero x'' (e.symm i).1)‖) (Set.finite_range _).bddAbove (e ⟨b, hb⟩)
    have hl : (fun i : Fin T.card => ‖((⟨f (e.symm i).1, hf _⟩ : F') : M')‖ *
        ‖intMonomial x'' (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IntegerPowerMonomial.extendByZero x'' (e.symm i).1)‖) (e ⟨b, hb⟩) = ‖f b‖ * ‖zpowMonomial x b‖ := by
      simp only [Equiv.symm_apply_apply, intMonomial_extendByZero]; rfl
    exact hl ▸ this
  have hgauss' : ∀ (T : Finset ℝ) (a : ℝ → M'), (∀ γ, a γ ∈ M) →
      ∀ γ ∈ T, ‖a γ‖ * Real.exp γ ≤ ‖∑ γ' ∈ T, a γ' * ((π (Multiplicative.ofAdd γ') : M'ˣ) : M')‖ := by
    intro T a ha γ hγ
    set e := T.equivFin
    have hinj : Function.Injective fun i : Fin T.card => (e.symm i).1 :=
      fun i j h => e.symm.injective (Subtype.ext h)
    have H := hgauss T.card (fun i => ⟨a (e.symm i).1, ha _⟩) (fun i => (e.symm i).1) hinj
    have hs : (∑ i : Fin T.card, ((⟨a (e.symm i).1, ha _⟩ : M) : M') *
        ((π (Multiplicative.ofAdd (e.symm i).1) : M'ˣ) : M')) =
        ∑ γ' ∈ T, a γ' * ((π (Multiplicative.ofAdd γ') : M'ˣ) : M') := by
      rw [Equiv.sum_comp e.symm (fun t : T => a t.1 * ((π (Multiplicative.ofAdd t.1) : M'ˣ) : M')),
        Finset.sum_coe_sort T (fun γ' => a γ' * ((π (Multiplicative.ofAdd γ') : M'ˣ) : M'))]
    rw [hs] at H
    rw [H]
    have := le_ciSup (f := fun i : Fin T.card => ‖((⟨a (e.symm i).1, ha _⟩ : M) : M')‖ *
      Real.exp (e.symm i).1) (Set.finite_range _).bddAbove (e ⟨γ, hγ⟩)
    simp only [Equiv.symm_apply_apply] at this
    exact this
  let S : GaussNormSetting M' ι :=
    { F := F', M := M, x := x, π := π, hF1 := hF', hx0 := fun i => i.2, hπ := hπ
      hind := fun b hb => by
        have h1 := hind (Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IntegerPowerMonomial.extendByZero x'' b) (by rw [intMonomial_extendByZero]; exact hb)
        exact extendByZero_injective x'' (h1.trans (show (0 : Fin r → ℤ) = Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IntegerPowerMonomial.extendByZero x'' 0 by funext l; simp [Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IntegerPowerMonomial.extendByZero]))
      horth := hmax'
      F_le_M := hF'K₂.trans hK₂M
      hxM := fun i => hK₂M (hxK₂ i.1)
      hgauss := hgauss' }
  have happ' : ∀ y ∈ K₂, ∀ ε > 0, ∃ z ∈ Subfield.closure ((S.F : Set M') ∪ Set.range S.x), ‖y - z‖ < ε := by
    intro y hy ε hε
    obtain ⟨z, hz, hyz⟩ := hK₂app y hy ε hε
    refine ⟨z, Subfield.closure_mono ?_ hz, hyz⟩
    rintro w (hw | ⟨l, rfl⟩)
    · exact Or.inl hw
    · by_cases h0 : x'' l = 0
      · exact Or.inl (by rw [h0]; exact F'.zero_mem)
      · exact Or.inr ⟨⟨l, h0⟩, rfl⟩
  have hlead : S.HasLeadingMonomial := S.hasLeadingMonomial_of_immediate_of_dense K₂ himm happ'
  have hπK1 : ∀ γ, S.piValue γ ∈ K1 := fun γ => hπK1' _
  have hevK1 : ∀ a, S.eval a ∈ K1 := S.eval_mem K1 (hF'K₂.trans hK₂K1) (fun i => hK₂K1 (hxK₂ i.1)) hπK1
  exact S.distLtOneOfAdditiveSystem_of_hasLeadingMonomial p hlead K1 hevK1 hK1imm (S.exists_eval_div_approx_of_subset_closure K1 K₂ hK1sub happ') (S.exists_subringAdjoinPi_div_approx_of_dense hlead hdense)

theorem distLtOneOfAdditiveSystemCompositumClosureOfGauss (p : ℕ) [Fact p.Prime] : DistLtOneOfAdditiveSystemCompositumClosureOfGauss p := by
  intro M' _ _ _ _ K₂ K1 M π F' r x'' hπ hF' hF'K₂ hxK₂ _ hK₂app hmax hind hK₂M himm hgauss hdense hK1 hK1imm
  refine distLtOneOfAdditiveSystem_of_subset_closure_sup p K₂ K1 M π F' r x'' hπ hF' hF'K₂ hxK₂ hK₂app hmax hind hK₂M himm hgauss hdense ?_ ?_
    (le_of_eq hK1) hK1imm
  · intro y hy
    rw [← SetLike.mem_coe, hK1]
    exact subset_closure (le_sup_left (a := K₂) hy)
  · intro a
    rw [← SetLike.mem_coe, hK1]
    exact subset_closure (le_sup_right (a := K₂) (Subfield.subset_closure ⟨a, rfl⟩))

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

import Desingularization.SemistableReduction.ImmediateRadicialExtensions.SelfTaylorExpansion
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.SelfTaylorExpansion

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def GaussNormBounded (Λ : ℝ) (F : PowerSeries P) (B : ℝ) : Prop := ∀ m, ‖PowerSeries.coeff m F‖ * Λ ^ m ≤ B

variable {Λ : ℝ}

theorem gaussNormBounded_mul (hΛ : 0 < Λ) {F G : PowerSeries P} {B₁ B₂ : ℝ} (hF : GaussNormBounded Λ F B₁) (hG : GaussNormBounded Λ G B₂)
    (h₁ : 0 ≤ B₁) (h₂ : 0 ≤ B₂) : GaussNormBounded Λ (F * G) (B₁ * B₂) := by
  intro m
  have hp : 0 < Λ ^ m := pow_pos hΛ m
  rw [PowerSeries.coeff_mul, ← le_div_iff₀ hp]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg (mul_nonneg h₁ h₂) hp.le)
    fun p hp' => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp'
  rw [le_div_iff₀ hp, norm_mul, ← hp', pow_add]
  calc ‖PowerSeries.coeff p.1 F‖ * ‖PowerSeries.coeff p.2 G‖ * (Λ ^ p.1 * Λ ^ p.2)
      = (‖PowerSeries.coeff p.1 F‖ * Λ ^ p.1) * (‖PowerSeries.coeff p.2 G‖ * Λ ^ p.2) := by ring
    _ ≤ B₁ * B₂ := mul_le_mul (hF p.1) (hG p.2) (by positivity) h₁

theorem gaussNormBounded_one (hΛ : 0 < Λ) : GaussNormBounded Λ (1 : PowerSeries P) 1 := by
  intro m
  rw [PowerSeries.coeff_one]
  split_ifs with h
  · subst h; simp
  · simp

theorem gaussNormBounded_pow (hΛ : 0 < Λ) {F : PowerSeries P} {B : ℝ} (hF : GaussNormBounded Λ F B) (hB : 0 ≤ B) (e : ℕ) :
    GaussNormBounded Λ (F ^ e) (B ^ e) := by
  induction e with
  | zero => simpa using gaussNormBounded_one hΛ
  | succ e ih => rw [pow_succ, pow_succ]; exact gaussNormBounded_mul hΛ ih hF (pow_nonneg hB e) hB

theorem gaussNormBounded_X (hΛ : 0 < Λ) : GaussNormBounded Λ (PowerSeries.X : PowerSeries P) Λ := by
  intro m
  rw [PowerSeries.coeff_X]
  split_ifs with h
  · subst h; simp
  · simp [hΛ.le]

theorem gaussNormBounded_prod (hΛ : 0 < Λ) {ι : Type} (s : Finset ι) (f : ι → PowerSeries P) (B : ι → ℝ)
    (hf : ∀ i ∈ s, GaussNormBounded Λ (f i) (B i)) (hB : ∀ i ∈ s, 0 ≤ B i) :
    GaussNormBounded Λ (∏ i ∈ s, f i) (∏ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using gaussNormBounded_one hΛ
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact gaussNormBounded_mul hΛ (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hB i (Finset.mem_insert_of_mem hi)))
      (hB a (Finset.mem_insert_self a s)) (Finset.prod_nonneg fun i hi => hB i (Finset.mem_insert_of_mem hi))

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {n : ℕ}

theorem finsuppProd_pow_substVariableAndShift (δ : Fin n → PowerSeries P) (d : Option (Fin n) →₀ ℕ) :
    d.prod (fun s j => substVariableAndShift δ s ^ j) = PowerSeries.X ^ d none * ∏ i, δ i ^ d (some i) := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_option]; rfl

theorem norm_finsum_le {ι : Type} {t : ι → P} (ht : (Function.support t).Finite) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ‖t i‖ ≤ C) : ‖∑ᶠ i, t i‖ ≤ C := by
  classical
  rw [finsum_eq_sum_of_support_subset t (s := ht.toFinset) (by simp)]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC (fun i _ => h i)

theorem arcCoeffsMovedLe_of_basis_moved_le (η : K →ₐ[k] P) (φ : K →ₐ[k] PowerSeries P) (Λ : ℝ) (hΛ : 0 < Λ)
    (hφ0 : ∀ g, PowerSeries.coeff 0 (φ g) = η g)
    (hG : ∀ x m, ‖PowerSeries.coeff m (φ x)‖ * Λ ^ m ≤ ‖η x‖)
    (T : K →ₐ[k] MvPowerSeries (Fin n) K) (τ : Fin n → K)
    (hsep : ∀ g : K, IsSeparable (IntermediateField.adjoin k (Set.range τ)) g)
    (hTc : ∀ g, constantCoeff (T g) = g) (hT : ∀ i, T (τ i) = C (τ i) + X i)
    (c₁ c' : ℝ) (hc' : 0 ≤ c') (hc1 : 0 ≤ c₁) (hc : c₁ ^ 2 * c' ≤ 1)
    (hTay : ∀ g (I : Fin n →₀ ℕ),
      ‖η (coeff I (T g))‖ * ∏ i, ‖η (τ i)‖ ^ I i ≤ c₁ ^ (2 * I.degree) * ‖η g‖)
    (h : P ≃ₐ[k] P) (hfix : ∀ g, h (η g) = η g)
    (hd : ∀ i m, ‖h (PowerSeries.coeff m (φ (τ i))) - PowerSeries.coeff m (φ (τ i))‖ * Λ ^ m ≤
      c' * ‖η (τ i)‖) :
    ArcCoeffsMovedLe η φ Λ h (c₁ ^ 2 * c') := by
  classical
  intro g m
  have hδ := constantCoeff_mapArc_sub_self_eq_zero η φ hφ0 h hfix τ
  set δ : Fin n → PowerSeries P := fun i => mapArc h φ (τ i) - φ (τ i) with hδdef
  have h00 : ∀ i, constantCoeff ((fun _ : Fin n => (0 : PowerSeries P)) i) = 0 := fun _ => map_zero _
  have ha := hasSubst_substVariableAndShift δ hδ
  have ha0 := hasSubst_substVariableAndShift _ h00
  have e1 : mapArc h φ g = subst (substVariableAndShift δ) (selfTaylorExpansion φ T g) := by
    rw [mapArc_eq_selfTaylorSubstAlgHom η φ T τ hsep hTc hT hφ0 h hfix, selfTaylorSubstAlgHom_apply]
  have hmap : mapArc (AlgEquiv.refl) φ = φ := by
    refine AlgHom.ext fun x => ?_
    rw [mapArc_apply]; ext j; simp
  have e0 : φ g = subst (substVariableAndShift (fun _ : Fin n => (0 : PowerSeries P))) (selfTaylorExpansion φ T g) := by
    have := congrArg (fun ψ : K →ₐ[k] PowerSeries P => ψ g)
      (mapArc_eq_selfTaylorSubstAlgHom η φ T τ hsep hTc hT hφ0 AlgEquiv.refl (fun _ => rfl))
    simp only [selfTaylorSubstAlgHom_apply, hmap, sub_self] at this
    exact this
  set e : Unit →₀ ℕ := Finsupp.single () m
  have hce : ∀ F : PowerSeries P, PowerSeries.coeff m F = coeff e F := fun F => by
    rw [PowerSeries.coeff_def (s := e) (by simp [e])]
  have hdiff : h (PowerSeries.coeff m (φ g)) - PowerSeries.coeff m (φ g) =
      ∑ᶠ d, (coeff d (selfTaylorExpansion φ T g) • coeff e (d.prod fun s j => substVariableAndShift δ s ^ j) -
        coeff d (selfTaylorExpansion φ T g) • coeff e (d.prod fun s j => substVariableAndShift (fun _ : Fin n => (0 : PowerSeries P)) s ^ j)) := by
    rw [finsum_sub_distrib (coeff_subst_finite ha _ e) (coeff_subst_finite ha0 _ e), ← coeff_subst ha,
      ← coeff_subst ha0, ← e1, ← e0, ← hce, ← hce, mapArc_apply, PowerSeries.coeff_map]
    rfl
  rw [hdiff]
  have hnn : 0 ≤ c₁ ^ 2 * c' * ‖η g‖ := by positivity
  have hfin : (Function.support fun d : Option (Fin n) →₀ ℕ =>
      coeff d (selfTaylorExpansion φ T g) • coeff e (d.prod fun s j => substVariableAndShift δ s ^ j) -
        coeff d (selfTaylorExpansion φ T g) • coeff e (d.prod fun s j => substVariableAndShift (fun _ : Fin n => (0 : PowerSeries P)) s ^ j)).Finite :=
    ((coeff_subst_finite ha (selfTaylorExpansion φ T g) e).union (coeff_subst_finite ha0 (selfTaylorExpansion φ T g) e)).subset
      (Function.support_sub _ _)
  have hGδ : ∀ i, GaussNormBounded Λ (δ i) (c' * ‖η (τ i)‖) := fun i j => by
    simp only [δ, map_sub, mapArc_apply, PowerSeries.coeff_map]
    exact hd i j
  rw [← le_div_iff₀ (pow_pos hΛ m)]
  refine norm_finsum_le hfin (div_nonneg hnn (pow_pos hΛ m).le) fun d => ?_
  rw [le_div_iff₀ (pow_pos hΛ m), ← smul_sub, smul_eq_mul, norm_mul]
  by_cases hI : d.some = 0
  · have hds : ∀ i, d (some i) = 0 := fun i => by
      simpa [Finsupp.some_apply] using congrArg (fun f => f i) hI
    have : d.prod (fun s j => substVariableAndShift δ s ^ j) =
        d.prod (fun s j => substVariableAndShift (fun _ : Fin n => (0 : PowerSeries P)) s ^ j) := by
      rw [finsuppProd_pow_substVariableAndShift, finsuppProd_pow_substVariableAndShift]; simp [hds]
    rw [this, sub_self, norm_zero, mul_zero, zero_mul]; exact hnn
  · obtain ⟨i₀, hi₀⟩ : ∃ i, d (some i) ≠ 0 := by
      by_contra hc; push Not at hc
      exact hI (Finsupp.ext fun i => by simpa [Finsupp.some_apply] using hc i)
    have hz : d.prod (fun s j => substVariableAndShift (fun _ : Fin n => (0 : PowerSeries P)) s ^ j) = 0 := by
      rw [finsuppProd_pow_substVariableAndShift, Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀]), mul_zero]
    rw [hz, map_zero, sub_zero, coeff_selfTaylorExpansion, ← hce]
    set x := coeff d.some (T g)
    set I := d.some
    have A1 := hG x (d none)
    have A2 : GaussNormBounded Λ (d.prod fun s j => substVariableAndShift δ s ^ j)
        (Λ ^ d none * ∏ i, (c' * ‖η (τ i)‖) ^ d (some i)) := by
      rw [finsuppProd_pow_substVariableAndShift]
      exact gaussNormBounded_mul hΛ (gaussNormBounded_pow hΛ (gaussNormBounded_X hΛ) hΛ.le _)
        (gaussNormBounded_prod hΛ _ _ _ (fun i _ => gaussNormBounded_pow hΛ (hGδ i) (by positivity) _) (fun i _ => by positivity))
        (by positivity) (Finset.prod_nonneg fun i _ => by positivity)
    have A2m := A2 m
    have A3 := hTay g I
    have hQ : ∏ i, (c' * ‖η (τ i)‖) ^ d (some i) = c' ^ I.degree * ∏ i, ‖η (τ i)‖ ^ I i := by
      rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_pow]; rfl
    have hD : 1 ≤ I.degree := by
      rw [Nat.one_le_iff_ne_zero]; intro h0
      exact hI ((Finsupp.degree_eq_zero_iff _).mp h0)
    set a := ‖PowerSeries.coeff (d none) (φ x)‖
    set b := ‖PowerSeries.coeff m (d.prod fun s j => substVariableAndShift δ s ^ j)‖
    set R := ∏ i, ‖η (τ i)‖ ^ I i
    have hR : 0 ≤ R := Finset.prod_nonneg fun i _ => by positivity
    have ha0 : 0 ≤ a := norm_nonneg _
    rw [hQ] at A2m
    have hL : 0 < Λ ^ d none := pow_pos hΛ _
    calc a * b * Λ ^ m = a * (b * Λ ^ m) := by ring
      _ ≤ a * (Λ ^ d none * (c' ^ I.degree * R)) := mul_le_mul_of_nonneg_left A2m ha0
      _ = (a * Λ ^ d none) * (c' ^ I.degree * R) := by ring
      _ ≤ ‖η x‖ * (c' ^ I.degree * R) := mul_le_mul_of_nonneg_right A1 (by positivity)
      _ = c' ^ I.degree * (‖η x‖ * R) := by ring
      _ ≤ c' ^ I.degree * (c₁ ^ (2 * I.degree) * ‖η g‖) := mul_le_mul_of_nonneg_left A3 (by positivity)
      _ = (c₁ ^ 2 * c') ^ I.degree * ‖η g‖ := by rw [pow_mul, mul_pow]; ring
      _ ≤ (c₁ ^ 2 * c') ^ 1 * ‖η g‖ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) hc hD) (norm_nonneg _)
      _ = c₁ ^ 2 * c' * ‖η g‖ := by ring

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.SelfTaylorExpansion

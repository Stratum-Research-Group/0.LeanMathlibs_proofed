import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ReparametrizedCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem derivation_unit_zpow_eq_zero (D : Derivation k K K) (x : Kˣ) (hx : D (x : K) = 0) (n : ℤ) :
    D ((x ^ n : Kˣ) : K) = 0 := by
  have hinv : D ((x⁻¹ : Kˣ) : K) = 0 := by
    have h1 : D ((x : K) * ((x⁻¹ : Kˣ) : K)) = 0 := by rw [Units.mul_inv]; exact D.map_one_eq_zero
    rw [Derivation.leibniz, hx, smul_zero, add_zero, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left x.ne_zero
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one, Units.val_mul, Derivation.leibniz, ih, hx]; simp
  | pred m ih =>
    rw [zpow_sub_one, Units.val_mul, Derivation.leibniz, ih, hinv]; simp

theorem derivation_laurentMonomial_eq_zero (D : Derivation k K K) {r : ℕ} (e : Fin r → Kˣ) (he : ∀ i, D (e i : K) = 0)
    (a : Fin r → ℤ) : D (laurentMonomial e a) = 0 := by
  unfold laurentMonomial
  rw [Units.coe_prod]
  refine Finset.prod_induction _ (fun x => D x = 0) (fun x y hx hy => ?_) D.map_one_eq_zero
    (fun i _ => derivation_unit_zpow_eq_zero D (e i) (he i) (a i))
  rw [Derivation.leibniz, hx, hy]; simp

theorem derivation_monomialTerm_eq_zero (D : Derivation k K K) {r : ℕ} (e : Fin r → Kˣ) (he : ∀ i, D (e i : K) = 0)
    (q : k × (Fin r → ℤ)) : D (monomialTerm e q) = 0 := by
  unfold monomialTerm
  rw [Derivation.leibniz, D.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  have h := derivation_laurentMonomial_eq_zero D e he q.2
  unfold laurentMonomial at h
  rw [h, mul_zero]

theorem derivation_eq_zero_of_mem_monoidTermAlgebra (D : Derivation k K K) {r c d : ℕ} (e : Fin r → Kˣ) (Q : Set (k × (Fin r → ℤ)))
    (y : Fin c → K) (W : Fin d → K) (he : ∀ i, D (e i : K) = 0) (hy : ∀ i, D (y i) = 0)
    (hW : ∀ i, D (W i) = 0) : ∀ x ∈ monoidTermAlgebra (vk := vk) e Q y W, D x = 0 := by
  intro x hx
  unfold monoidTermAlgebra at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨a, -, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact derivation_monomialTerm_eq_zero D e he a
    · exact hy i
    · exact hW i
  | algebraMap c => exact D.map_algebraMap (c : k)
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy]; simp

noncomputable def linearCoeffDerivation {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (m : σ) : Derivation k K K where
  toFun f := coeff (Finsupp.single m 1) (τ f)
  map_add' f g := by simp
  map_smul' c f := by simp [LinearMap.map_smul_of_tower]
  map_one_eq_zero' := by
    classical
    simp [coeff_one]
  leibniz' f g := by
    classical
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, smul_eq_mul]
    rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
    simp [Finset.Nat.antidiagonal_succ, coeff_zero_eq_constantCoeff_apply, h0]
    ring

theorem linearCoeffDerivation_apply_e {r c d : ℕ} {e : Fin r → Kˣ} {y : Fin c → K} {W : Fin d → K}
    {τ : K →ₐ[k] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K} (hτ : IsTaylorMap (k := k) e y W 1 τ) (m) (i : Fin r) :
    linearCoeffDerivation τ hτ.1 m (e i) = if m = Sum.inl i then (e i : K) else 0 := by
  classical
  show coeff _ (τ _) = _
  rw [hτ.2.1 i]
  by_cases hm : m = Sum.inl i
  · subst hm; simp [coeff_C_mul, coeff_X, coeff_one]
  · rw [if_neg hm, coeff_C_mul, map_add, coeff_one, coeff_C_mul, coeff_X]
    simp [Finsupp.single_left_inj one_ne_zero, hm]

theorem linearCoeffDerivation_apply_y {r c d : ℕ} {e : Fin r → Kˣ} {y : Fin c → K} {W : Fin d → K}
    {τ : K →ₐ[k] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K} (hτ : IsTaylorMap (k := k) e y W 1 τ) (m) (i : Fin c) :
    linearCoeffDerivation τ hτ.1 m (y i) = if m = Sum.inr (Sum.inl i) then 1 else 0 := by
  classical
  show coeff _ (τ _) = _
  rw [hτ.2.2.1 i, map_add, coeff_C, coeff_C_mul, coeff_X]
  by_cases hm : m = Sum.inr (Sum.inl i)
  · subst hm; simp
  · simp [Finsupp.single_left_inj one_ne_zero, hm]

theorem linearCoeffDerivation_apply_W {r c d : ℕ} {e : Fin r → Kˣ} {y : Fin c → K} {W : Fin d → K}
    {τ : K →ₐ[k] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K} (hτ : IsTaylorMap (k := k) e y W 1 τ) (m) (i : Fin d) :
    linearCoeffDerivation τ hτ.1 m (W i) = if m = Sum.inr (Sum.inr i) then 1 else 0 := by
  classical
  show coeff _ (τ _) = _
  rw [hτ.2.2.2 i, map_add, coeff_C, coeff_C_mul, coeff_X]
  by_cases hm : m = Sum.inr (Sum.inr i)
  · subst hm; simp
  · simp [Finsupp.single_left_inj one_ne_zero, hm]

theorem derivation_eq_zero_of_det_ne_zero {π : IdealSheaf vk K} {A : Subalgebra vk.integer K} {r c d : ℕ} {e : Fin r → Kˣ}
    {Q : Set (k × (Fin r → ℤ))} {y : Fin c → K} {W : Fin d → K} {a₀ : k × (Fin r → ℤ)}
    (hL : IsLogChart π A e Q y W a₀) {τ : K →ₐ[k] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K}
    (hτ : IsTaylorMap (k := k) e y W 1 τ) {r' c' d' : ℕ} (e' : Fin r' → Kˣ) (y' : Fin c' → K) (W' : Fin d' → K)
    (h : (Fin r ⊕ Fin c ⊕ Fin d) ≃ (Fin r' ⊕ Fin c' ⊕ Fin d'))
    (hdet : Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (h.symm l) 1) (reparametrizedCoordinates τ e' y' W' i)) ≠ 0)
    (D : Derivation k K K) (he' : ∀ j, D (e' j) = 0) (hy' : ∀ j, D (y' j) = 0) (hW' : ∀ j, D (W' j) = 0) :
    D = 0 := by
  classical
  obtain ⟨⟨-, hfrac, -⟩, -, ⟨hPA, hEt⟩, -⟩ := hL
  set δ := linearCoeffDerivation τ hτ.1 with hδ
  let cv : (Fin r ⊕ Fin c ⊕ Fin d) → K :=
    Sum.elim (fun i => D (e i) / e i) (Sum.elim (fun i => D (y i)) (fun i => D (W i)))
  let D₂ : Derivation k K K := ∑ m, cv m • δ m
  have hsum : ∀ (s : Finset (Fin r ⊕ Fin c ⊕ Fin d)) (f : _ → Derivation k K K) (x : K),
      (∑ m ∈ s, f m) x = ∑ m ∈ s, f m x := by
    intro s f x
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Derivation.add_apply, ih]
  have hD₂ : ∀ x, D₂ x = ∑ m, cv m * δ m x := fun x => by
    rw [hsum]; rfl
  have hE : D - D₂ = 0 := by
    refine derivation_eq_zero_of_isEtaleInclusion _ A hPA hEt hfrac _ ?_
    refine derivation_eq_zero_of_mem_monoidTermAlgebra _ e Q y W (fun i => ?_) (fun i => ?_) (fun i => ?_)
    · rw [Derivation.sub_apply, hD₂, Finset.sum_eq_single (Sum.inl i)]
      · rw [linearCoeffDerivation_apply_e hτ, if_pos rfl]; simp [cv, div_mul_cancel₀ _ (e i).ne_zero]
      · intro m _ hm; rw [linearCoeffDerivation_apply_e hτ, if_neg hm, mul_zero]
      · simp
    · rw [Derivation.sub_apply, hD₂, Finset.sum_eq_single (Sum.inr (Sum.inl i))]
      · rw [linearCoeffDerivation_apply_y hτ, if_pos rfl]; simp [cv]
      · intro m _ hm; rw [linearCoeffDerivation_apply_y hτ, if_neg hm, mul_zero]
      · simp
    · rw [Derivation.sub_apply, hD₂, Finset.sum_eq_single (Sum.inr (Sum.inr i))]
      · rw [linearCoeffDerivation_apply_W hτ, if_pos rfl]; simp [cv]
      · intro m _ hm; rw [linearCoeffDerivation_apply_W hτ, if_neg hm, mul_zero]
      · simp
  have hDD : ∀ x, D x = ∑ m, cv m * δ m x := fun x => by
    rw [← hD₂]; exact sub_eq_zero.1 (congrArg (fun E : Derivation k K K => E x) hE)
  have hrow : ∀ i, ∑ m, coeff (Finsupp.single m 1) (reparametrizedCoordinates τ e' y' W' i) * cv m = 0 := by
    rintro (j | j | j)
    · have := hDD (e' j); rw [he' j] at this
      have h2 : ∀ m, coeff (Finsupp.single m 1) (reparametrizedCoordinates τ e' y' W' (Sum.inl j)) = δ m (e' j) * (e' j : K)⁻¹ := by
        intro m
        simp [reparametrizedCoordinates, coeff_mul_C, coeff_one, δ, linearCoeffDerivation]
      simp only [h2]
      rw [show (∑ m, δ m (e' j) * (e' j : K)⁻¹ * cv m) = (e' j : K)⁻¹ * ∑ m, cv m * δ m (e' j) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring), ← this, mul_zero]
    · have := hDD (y' j); rw [hy' j] at this
      have h2 : ∀ m, coeff (Finsupp.single m 1) (reparametrizedCoordinates τ e' y' W' (Sum.inr (Sum.inl j))) = δ m (y' j) := by
        intro m
        simp [reparametrizedCoordinates, coeff_C, δ, linearCoeffDerivation]
      simp only [h2]
      rw [this]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    · have := hDD (W' j); rw [hW' j] at this
      have h2 : ∀ m, coeff (Finsupp.single m 1) (reparametrizedCoordinates τ e' y' W' (Sum.inr (Sum.inr j))) = δ m (W' j) := by
        intro m
        simp [reparametrizedCoordinates, coeff_C, δ, linearCoeffDerivation]
      simp only [h2]
      rw [this]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hmul : Matrix.mulVec (Matrix.of fun i l => coeff (Finsupp.single (h.symm l) 1) (reparametrizedCoordinates τ e' y' W' i)) (cv ∘ h.symm) = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply, Pi.zero_apply]
    rw [← hrow i]
    exact Fintype.sum_equiv h.symm _ _ (fun _ => rfl)
  have hc := Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
  have hcv : ∀ m, cv m = 0 := fun m => by
    have := congrFun hc (h m); simpa using this
  refine derivation_eq_zero_of_isEtaleInclusion _ A hPA hEt hfrac _ ?_
  refine derivation_eq_zero_of_mem_monoidTermAlgebra _ e Q y W (fun i => ?_) (fun i => ?_) (fun i => ?_)
  · have := hcv (Sum.inl i); simp only [cv, Sum.elim_inl, div_eq_zero_iff] at this
    exact this.resolve_right (e i).ne_zero
  · simpa [cv] using hcv (Sum.inr (Sum.inl i))
  · simpa [cv] using hcv (Sum.inr (Sum.inr i))
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters

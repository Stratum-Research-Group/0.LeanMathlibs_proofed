import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.BasicSubstitutionProduct
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TowerInversion

variable {k : Type u} [Field k] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
  [CompleteSpace P]

def invariant (a : Fin j) (π : P) (g : series j P) : Prop :=
  ∀ x, IsInDomain x → evalAt (Function.update x a (x a + π)) g = evalAt x g

noncomputable def layerVariables (p : ℕ) (a : Fin j) (π : P) : series j P := (X a : series j P) ^ p - C (π ^ (p - 1)) * X a

lemma bdd_substFactor (p : ℕ) (a : Fin j) (π : P) : IsBounded (layerVariables p a π) :=
  hasBoundedCoeffs_sub (hasBoundedCoeffs_pow (hasBoundedCoeffs_X a) p) (hasBoundedCoeffs_mul (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X a))

lemma eval_substFactor (p : ℕ) (a : Fin j) (π : P) {x : Fin j → P} (hx : IsInDomain x) :
    evalAt x (layerVariables p a π) = x a ^ p - π ^ (p - 1) * x a := by
  rw [layerVariables, eval_sub hx (hasBoundedCoeffs_pow (hasBoundedCoeffs_X a) p) (hasBoundedCoeffs_mul (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X a)),
    eval_pow hx (hasBoundedCoeffs_X a), eval_mul hx (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X a), eval_C, eval_X]

lemma norm_lt_of_bound {π : P} (hπ : ‖π‖ < 1) (n : ℕ) : ‖(n : P) * π‖ < 1 := by
  rw [norm_mul]
  calc ‖(n : P)‖ * ‖π‖ ≤ 1 * ‖π‖ :=
        mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_natCast_le_one P n) (norm_nonneg _)
    _ < 1 := by rw [one_mul]; exact hπ

lemma mem_domain_X {x : Fin j → P} (hx : IsInDomain x) (a : Fin j) {π : P} (hπ : ‖π‖ < 1) :
    IsInDomain (Function.update x a (x a + π)) :=
  mem_domain_update hx a (lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hx a) hπ))

lemma inverse_iterate {a : Fin j} {π : P} (hπ : ‖π‖ < 1) {g : series j P} (hg : invariant a π g) {x : Fin j → P}
    (hx : IsInDomain x) (n : ℕ) :
    evalAt (Function.update x a ((n : P) * π)) g = evalAt (Function.update x a 0) g := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hy := mem_domain_update hx a (norm_lt_of_bound hπ n)
    have e := hg _ hy
    rw [Function.update_idem, Function.update_self] at e
    rw [← ih, ← e]
    congr 2
    push_cast; ring

lemma substFactor_X (p : ℕ) [hp : Fact p.Prime] [CharP P p] (a : Fin j) {π : P} (hπ : ‖π‖ < 1) {x : Fin j → P}
    (hx : IsInDomain x) : evalAt (Function.update x a (x a + π)) (layerVariables p a π) = evalAt x (layerVariables p a π) := by
  rw [eval_substFactor p a π (mem_domain_X hx a hπ), eval_substFactor p a π hx, Function.update_self, add_pow_char,
    mul_add, pow_sub_one_mul hp.out.ne_zero]
  ring

lemma substFactor_ne_zero (p : ℕ) [hp : Fact p.Prime] (a : Fin j) {π : P} (hπ : π ≠ 0) : layerVariables p a π ≠ 0 := by
  intro h
  have h1 := congrArg (coeff (Finsupp.single a 1)) h
  have hne : Finsupp.single a p ≠ Finsupp.single a 1 := by
    intro e
    have := congrArg (fun I => I a) e
    simp only [Finsupp.single_eq_same] at this
    exact hp.out.one_lt.ne' this
  rw [layerVariables, map_sub, X_pow_eq, coeff_monomial, if_neg hne.symm, coeff_C_mul, coeff_X, if_pos rfl,
    map_zero] at h1
  simp only [zero_sub, mul_one, neg_eq_zero] at h1
  exact pow_ne_zero _ hπ h1

lemma norm_castHom_le (p : ℕ) [Fact p.Prime] [CharP P p] (c : ZMod p) :
    ‖ZMod.castHom (dvd_refl p) P c‖ ≤ 1 := by
  rw [ZMod.castHom_apply, ← ZMod.natCast_val]
  exact IsUltrametricDist.norm_natCast_le_one P _

theorem approx_succ (hP : LargeAction k P) (p : ℕ) [hp : Fact p.Prime] [CharP P p] (a : Fin j) {π : P} (hπ0 : π ≠ 0)
    (hπ : ‖π‖ < 1) {g : series j P} (hg : IsBounded g) (hinv : invariant a π g) :
    ∃ q, IsBounded q ∧ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm q ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g ∧ invariant a π q ∧ g = boundedRing a 0 g + layerVariables p a π * q := by
  classical
  set ψ := ZMod.castHom (dvd_refl p) P
  have h0 : ‖(0 : P)‖ < 1 := by simp
  set g' := g - boundedRing a 0 g with hg'
  have hR := bdd_remainder hg a h0.le
  have hgb : IsBounded g' := hasBoundedCoeffs_sub hg hR
  have hbn : ∀ c : ZMod p, ‖ψ c * π‖ < 1 := fun c => by
    rw [norm_mul]
    calc ‖ψ c‖ * ‖π‖ ≤ 1 * ‖π‖ := mul_le_mul_of_nonneg_right (norm_castHom_le p c) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hπ
  have hinj : Function.Injective fun c : ZMod p => ψ c * π := fun c c' h =>
    ψ.injective (mul_right_cancel₀ hπ0 h)
  obtain ⟨q, hq, hqs, hqe⟩ := quotient_prod hP a (Finset.univ.image fun c : ZMod p => ψ c * π)
    (fun b hb => by obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hb; exact hbn c) g' hgb
    (fun b hb x hx => by
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hb
      have hy := mem_domain_update hx a (hbn c)
      rw [hg', eval_sub hy hg hR, eval_remainder hg a h0 hy, Function.update_idem]
      have : ψ c = ((c.val : ℕ) : P) := by rw [ZMod.castHom_apply, ZMod.natCast_val]
      rw [this, inverse_iterate hπ hinv hx, sub_self])
  rw [Finset.prod_image (fun c _ c' _ h => hinj h), prod_basicSubst p a π hπ0] at hqe
  change g' = layerVariables p a π * q at hqe
  refine ⟨q, hq, hqs.trans ((supNorm_sub_le hg hR).trans (max_le le_rfl (supNorm_remainder_le hg a h0.le))), ?_, ?_⟩
  · set e : Fin j → P := Function.update 0 a π
    have he : IsInDomain e := mem_domain_update (fun m => by simp) a hπ
    have hT : ∀ x : Fin j → P, (fun m => e m + x m) = Function.update x a (x a + π) := by
      intro x; funext m
      rcases eq_or_ne m a with rfl | h
      · simp [e, add_comm]
      · simp [e, Function.update_of_ne h]
    set Δ := GlobalFrames.comparison (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.recenter e) q - q
    have hΔb : IsBounded Δ := hasBoundedCoeffs_sub (isBounded_recenter he hq) hq
    have hev : ∀ x, IsInDomain x → evalAt x Δ = evalAt (Function.update x a (x a + π)) q - evalAt x q := by
      intro x hx
      rw [eval_sub hx (isBounded_recenter he hq) hq, evalAt_recenter he hx hq, hT]
    have hg'T : ∀ x, IsInDomain x → evalAt (Function.update x a (x a + π)) g' = evalAt x g' := by
      intro x hx
      have hTx := mem_domain_X hx a hπ
      rw [hg', eval_sub hTx hg hR, eval_sub hx hg hR, hinv x hx]
      congr 1
      exact eval_freeTerm (freeTerm_remainder a 0 g) (fun m hm => by rw [Function.update_of_ne hm])
    have hz : layerVariables p a π * Δ = 0 := by
      refine eq_zero_of_forall_evalAt_eq_zero_of_large hP (hasBoundedCoeffs_mul (bdd_substFactor p a π) hΔb) (fun x hx => ?_)
      have hTx := mem_domain_X hx a hπ
      have e1 := hg'T x hx
      rw [hqe, eval_mul hTx (bdd_substFactor p a π) hq, eval_mul hx (bdd_substFactor p a π) hq,
        substFactor_X p a hπ hx] at e1
      rw [eval_mul hx (bdd_substFactor p a π) hΔb, hev x hx, mul_sub, e1, sub_self]
    have hΔ : Δ = 0 := (mul_eq_zero.1 hz).resolve_left (substFactor_ne_zero p a hπ0)
    intro x hx
    have := hev x hx
    rw [hΔ, eval_zero] at this
    exact (sub_eq_zero.1 this.symm)
  · rw [← hqe, hg']; ring

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TowerInversion

import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.GluedDerivation
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseDerivatives

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p]
  [Infinite P] {β : Fin j → series j P} {T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)}
lemma two_le_pow (l : ℕ) : l + 2 ≤ p ^ (l + 1) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  induction l with
  | zero => simpa using hp2
  | succ l ih =>
    calc l + 1 + 2 ≤ 2 * (l + 2) := by omega
      _ ≤ p * p ^ (l + 1) := Nat.mul_le_mul hp2 ih
      _ = p ^ (l + 1 + 1) := by ring

variable (H : ExtensionHypotheses β T p) (i : Fin j) (N₀ : ℕ) (L : LevelData T i p N₀) (hst : stabilizer T i p N₀ L.κ)
include H hst

lemma exists_succ_approximation (l : ℕ) (x : series j P) (hx : x ∈ orderIdealSubmodule T i p (N₀ + l)) :
    ∃ c r : series j P, c ∈ orderIdealSubmodule T i p (N₀ + (l + 1)) ∧ r ∈ orderIdealSubmodule T i p (N₀ + l) ∧
      x = c + L.e L.m₀ ^ p ^ l * r := by
  haveI : CharP (series j P) p := charP_mvPowerSeries p
  obtain ⟨c, r, hc, hdc, hr, hx'⟩ := decomposition_zero (orderIdealSubmodule T i p (N₀ + l))
    (logDerivative T i p (N₀ + l) (L.κ ^ p ^ l)) (derivation_mem _ _ H.taylor_expansion H.uniq (hasBoundedCoeffs_left H i N₀ L hst l))
    (fun x hx y hy => derivation_leibniz _ _ H.taylor_expansion x y hx hy) (fun x _ => iterate_derivation_char _ _ H.taylor_expansion H.uniq x) _
    (glued_mem H i N₀ L hst l) (derivation_glued H i N₀ L hst l) x hx
  exact ⟨c, r, mem_succ_of_derivation_mem H i N₀ L hst l c hc hdc, hr, hx'⟩

theorem exists_unit (W : series j P) (hW : W ∈ orderIdealSubmodule T i p (N₀ + 1)) :
    ∃ t : series j P, t ∈ orderIdealSubmodule T i p N₀ ∧ ∀ l, W + L.e L.m₀ * t ∈ orderIdealSubmodule T i p (N₀ + l) := by
  classical
  have hp := (Fact.out : p.Prime)
  set Hh := L.e L.m₀ with hHh
  have hH0 : constantCoeff Hh = 0 := (L.crd.1.1 L.m₀).2
  have hHmem : Hh ∈ orderIdealSubmodule T i p N₀ := coordinate_eq_zero_of_vanishing L.crd L.m₀
  choose! cF rF hcF hrF hxF using exists_succ_approximation H i N₀ L hst
  let w : ℕ → series j P := fun l => Nat.rec W (fun l x => cF (l + 1) x) l
  have hws : ∀ l, w (l + 1) = cF (l + 1) (w l) := fun l => rfl
  have hwmem : ∀ l, w l ∈ orderIdealSubmodule T i p (N₀ + (l + 1)) := by
    intro l
    induction l with
    | zero => exact hW
    | succ l ih => rw [hws]; exact hcF (l + 1) (w l) ih
  have hwrel : ∀ l, w l = w (l + 1) + Hh ^ p ^ (l + 1) * rF (l + 1) (w l) := fun l => by
    rw [hws]; exact hxF (l + 1) (w l) (hwmem l)
  let tt : ℕ → series j P := fun l => -(Hh ^ (p ^ (l + 1) - 1) * rF (l + 1) (w l))
  have hpow : ∀ l, Hh ^ p ^ (l + 1) = Hh * Hh ^ (p ^ (l + 1) - 1) := fun l => by
    rw [← pow_succ']; congr 1; have := two_le_pow (p := p) l; omega
  have hstep : ∀ l, w (l + 1) = w l + Hh * tt l := fun l => by
    have h := hwrel l
    rw [hpow] at h
    simp only [tt]
    linear_combination (-1 : series j P) * h
  let TT : ℕ → series j P := fun l => ∑ k ∈ Finset.range l, tt k
  have hwT : ∀ l, w l = W + Hh * TT l := by
    intro l
    induction l with
    | zero => simp [TT, w]
    | succ l ih => rw [hstep, ih]; simp only [TT, Finset.sum_range_succ]; ring
  have httmem : ∀ l, tt l ∈ orderIdealSubmodule T i p N₀ := fun l =>
    (orderIdealSubmodule T i p N₀).neg_mem ((orderIdealSubmodule T i p N₀).mul_mem ((orderIdealSubmodule T i p N₀).pow_mem hHmem _)
      (mem_of_le H i N₀ L hst (l + 1) _ (hrF (l + 1) (w l) (hwmem l))))
  have hTTmem : ∀ l, TT l ∈ orderIdealSubmodule T i p N₀ := fun l =>
    (orderIdealSubmodule T i p N₀).sum_mem (fun k _ => httmem k)
  have httord : ∀ l, ∀ I : Fin j →₀ ℕ, I.degree < l → coeff I (tt l) = 0 := by
    intro l I hI
    simp only [tt, map_neg, neg_eq_zero]
    apply le_order_mul_pow hH0
    have := two_le_pow (p := p) l
    omega
  obtain ⟨t, ht⟩ := exists_tendsto TT (fun l I hI => by
    simp only [TT, Finset.sum_range_succ, add_sub_cancel_left]; exact httord l I hI)
  have htmem : t ∈ orderIdealSubmodule T i p N₀ :=
    ⟨isIntegral_of_tendsto t TT (fun l => (hTTmem l).1) ht,
      eq_zero_of_limit T H.taylor_expansion.1 i _ t TT (fun l => (hTTmem l).2) ht⟩
  refine ⟨t, htmem, fun l => ⟨isIntegral_add hW.1 (IntegralSubstitution.isIntegral_mul hHmem.1 htmem.1), ?_⟩⟩
  apply eq_zero_of_limit T H.taylor_expansion.1 i _ _ (fun k => w (l + k))
  · intro k
    exact mem_ker_mono i (Nat.pow_le_pow_right hp.pos (by omega)) (hwmem (l + k)).2
  · intro k I hI
    show coeff I (W + Hh * t - w (l + k)) = 0
    rw [hwT, show W + Hh * t - (W + Hh * TT (l + k)) = Hh * t - Hh * TT (l + k) by ring]
    exact limit_mul_left Hh t TT ht (l + k) I (by omega)
end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseDerivatives

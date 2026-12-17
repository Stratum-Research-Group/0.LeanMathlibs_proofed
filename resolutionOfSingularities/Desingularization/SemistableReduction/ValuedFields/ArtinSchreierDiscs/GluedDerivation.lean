import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.LogarithmicDerivation
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.VanishingSubstitution
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseDerivatives

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p]
  [Infinite P] {β : Fin j → series j P} {T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)}

def stabilizer (T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)) (i : Fin j) (p N₀ : ℕ) (κ : P) : Prop :=
  ∀ l, ∀ f, orderIdeal T i p (N₀ + l) f → ∀ I, ‖coeff I (divisor T i (p ^ (N₀ + l)) f)‖ ≤ ‖κ‖ ^ (p ^ l)

lemma le_order_mul_pow {H : series j P} (hH : constantCoeff H = 0) (n : ℕ) (r : series j P)
    (I : Fin j →₀ ℕ) (hI : I.degree < n) : coeff I (H ^ n * r) = 0 := by
  apply coeff_of_lt_order
  have h1 : (n : ℕ∞) ≤ (H ^ n).order := le_order_pow_of_constantCoeff_eq_zero n hH
  have h2 := le_order_mul (f := H ^ n) (g := r)
  calc (I.degree : ℕ∞) < n := by exact_mod_cast hI
    _ ≤ (H ^ n).order := h1
    _ ≤ (H ^ n).order + r.order := le_self_add
    _ ≤ (H ^ n * r).order := h2

variable (H : ExtensionHypotheses β T p) (i : Fin j) (N₀ : ℕ) (L : LevelData T i p N₀) (hst : stabilizer T i p N₀ L.κ)
include H hst

lemma glued_mem (l : ℕ) : L.e L.m₀ ^ p ^ l ∈ orderIdealSubmodule T i p (N₀ + l) := by
  induction l with
  | zero => rw [pow_zero, pow_one, add_zero]; exact coordinate_eq_zero_of_vanishing L.crd L.m₀
  | succ l ih =>
    rw [pow_succ, pow_mul]
    refine ⟨IntegralSubstitution.isIntegral_pow ih.1 _, ?_⟩
    show Annihilates T i (p ^ (N₀ + (l + 1))) _
    rw [← add_assoc]
    exact mem_ker_pow_char i _ _ ih.2

lemma partialDerivative_glued (l : ℕ) : divisor T i (p ^ (N₀ + l)) (L.e L.m₀ ^ p ^ l) = C (L.κ ^ p ^ l) := by
  rw [pow_add, mul_comm, partialDeriv_pow_pow, L.hH, map_pow]

lemma residue_ne_zero (l : ℕ) : L.κ ^ p ^ l ≠ 0 := pow_ne_zero _ L.hκ

lemma hasBoundedCoeffs_left (l : ℕ) (f : series j P) (hf : orderIdeal T i p (N₀ + l) f) (I : Fin j →₀ ℕ) :
    ‖coeff I (divisor T i (p ^ (N₀ + l)) f)‖ ≤ ‖L.κ ^ p ^ l‖ := by
  rw [norm_pow]; exact hst l f hf I

lemma derivation_glued (l : ℕ) : logDerivative T i p (N₀ + l) (L.κ ^ p ^ l) (L.e L.m₀ ^ p ^ l) = 1 := by
  rw [derivation_apply, partialDerivative_glued H i N₀ L hst, smul_eq_C_mul, ← map_mul, inv_mul_cancel₀ (residue_ne_zero H i N₀ L hst l),
    map_one]

lemma mem_succ_of_derivation_mem (l : ℕ) (x : series j P) (hx : x ∈ orderIdealSubmodule T i p (N₀ + l))
    (hd : logDerivative T i p (N₀ + l) (L.κ ^ p ^ l) x = 0) : x ∈ orderIdealSubmodule T i p (N₀ + (l + 1)) := by
  refine ⟨hx.1, ?_⟩
  rw [← add_assoc]
  refine mem_ker_succ H.taylor_expansion H.uniq i _ x hx.2 ?_
  rw [derivation_apply] at hd
  exact (smul_eq_zero.1 hd).resolve_left (inv_ne_zero (residue_ne_zero H i N₀ L hst l))

lemma derivation_of_succ (l : ℕ) (x : series j P) (hx : x ∈ orderIdealSubmodule T i p (N₀ + (l + 1))) :
    logDerivative T i p (N₀ + l) (L.κ ^ p ^ l) x = 0 := by
  rw [derivation_apply, ← add_assoc] at *
  rw [(mem_ker_of_succ H.taylor_expansion H.uniq i _ x hx.2).2, smul_zero]

lemma mem_of_le (l : ℕ) (x : series j P) (hx : x ∈ orderIdealSubmodule T i p (N₀ + l)) : x ∈ orderIdealSubmodule T i p N₀ := by
  refine ⟨hx.1, mem_ker_mono i ?_ hx.2⟩
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)

theorem eq_zero_of_forall_derivation (F s : series j P) (hF : ∀ l, orderIdeal T i p (N₀ + l) F) (hs : orderIdeal T i p N₀ s)
    (hFs : F = L.e L.m₀ * s) : F = 0 := by
  haveI : IsDomain (series j P) := NoZeroDivisors.to_isDomain _
  haveI : CharP (series j P) p := charP_mvPowerSeries p
  have key : ∀ l, ∃ s', s' ∈ orderIdealSubmodule T i p (N₀ + l) ∧ F = L.e L.m₀ ^ p ^ l * s' := by
    intro l
    induction l with
    | zero => exact ⟨s, hs, by simpa using hFs⟩
    | succ l ih =>
      obtain ⟨s', hs', hF'⟩ := ih
      have hd : logDerivative T i p (N₀ + l) (L.κ ^ p ^ l) (L.e L.m₀ ^ p ^ l * s') = 0 := by
        rw [← hF']; exact derivation_of_succ H i N₀ L hst l F (hF (l + 1))
      obtain ⟨x', hx', hdx', heq⟩ := decomposition_div (orderIdealSubmodule T i p (N₀ + l)) (logDerivative T i p (N₀ + l) (L.κ ^ p ^ l))
        (derivation_mem _ _ H.taylor_expansion H.uniq (hasBoundedCoeffs_left H i N₀ L hst l)) (fun x hx y hy => derivation_leibniz _ _ H.taylor_expansion x y hx hy)
        (fun x _ => iterate_derivation_char _ _ H.taylor_expansion H.uniq x) _ (glued_mem H i N₀ L hst l) (derivation_glued H i N₀ L hst l) s' hs' hd
      refine ⟨x', mem_succ_of_derivation_mem H i N₀ L hst l x' hx' hdx', ?_⟩
      rw [hF', heq, ← pow_mul, ← pow_succ]
  ext I
  obtain ⟨s', -, hF'⟩ := key (I.degree + 1)
  rw [hF', map_zero]
  apply le_order_mul_pow (L.crd.1.1 L.m₀).2
  calc I.degree < I.degree + 1 := Nat.lt_succ_self _
    _ < p ^ (I.degree + 1) := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseDerivatives

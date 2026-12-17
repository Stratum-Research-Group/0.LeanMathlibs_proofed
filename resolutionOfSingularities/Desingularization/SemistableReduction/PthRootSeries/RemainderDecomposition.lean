import Desingularization.SemistableReduction.PthRootSeries.RadicialFiberPredicates
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.VirtualCoordinateDefs
import Desingularization.CompleteValuedFields.VanishesBelowDegree
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.BaseFiberDescent
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ τ : Type} {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem norm_finsum_le {ι : Type*} {g : ι → P} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, ‖g i‖ ≤ B) :
    ‖∑ᶠ i, g i‖ ≤ B := by
  classical
  by_cases hs : (Function.support g).Finite
  · rw [finsum_eq_sum g hs]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB fun i _ => h i
  · rw [finsum_of_infinite_support hs, norm_zero]; exact hB

theorem coeffsNormLeOne_mul {f g : MvPowerSeries τ P} (hf : CoeffsNormLeOne f) (hg : CoeffsNormLeOne g) : CoeffsNormLeOne (f * g) := by
  classical
  intro I; simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le zero_le_one zero_le_one hf hg I

theorem coeffsNormLeOne_one : CoeffsNormLeOne (1 : MvPowerSeries τ P) := by
  intro I; classical
  rw [coeff_one]; split_ifs <;> simp

theorem coeffsNormLeOne_pow {f : MvPowerSeries τ P} (hf : CoeffsNormLeOne f) (n : ℕ) : CoeffsNormLeOne (f ^ n) := by
  induction n with
  | zero => simpa using coeffsNormLeOne_one
  | succ n ih => rw [pow_succ]; exact coeffsNormLeOne_mul ih hf

theorem coeffsNormLeOne_finsuppProd_pow (a : σ → MvPowerSeries τ P) (ha : ∀ s, CoeffsNormLeOne (a s)) (d : σ →₀ ℕ) :
    CoeffsNormLeOne (d.prod fun s e => a s ^ e) := by
  classical
  unfold Finsupp.prod
  exact Finset.prod_induction _ (fun f => CoeffsNormLeOne f) (fun f g hf hg => coeffsNormLeOne_mul hf hg) coeffsNormLeOne_one
    (fun s _ => coeffsNormLeOne_pow (ha s) _)

theorem norm_coeff_subst_le [Finite σ] {a : σ → MvPowerSeries τ P} (ha0 : ∀ s, constantCoeff (a s) = 0)
    (ha : ∀ s, CoeffsNormLeOne (a s)) {f : MvPowerSeries σ P} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ I, ‖coeff I f‖ ≤ B)
    (e : τ →₀ ℕ) : ‖coeff e (subst a f)‖ ≤ B := by
  rw [coeff_subst (hasSubst_of_constantCoeff_zero ha0)]
  refine norm_finsum_le hB fun d => ?_
  rw [smul_eq_mul, norm_mul]
  simpa using mul_le_mul (hf d) (coeffsNormLeOne_finsuppProd_pow a ha d e) (norm_nonneg _) hB

theorem coeffsNormLeOne_subst [Finite σ] {a : σ → MvPowerSeries τ P} (ha0 : ∀ s, constantCoeff (a s) = 0)
    (ha : ∀ s, CoeffsNormLeOne (a s)) {f : MvPowerSeries σ P} (hf : CoeffsNormLeOne f) : CoeffsNormLeOne (subst a f) :=
  norm_coeff_subst_le ha0 ha zero_le_one hf

theorem norm_det_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι P)
    (hA : ∀ a b, ‖A a b‖ ≤ 1) : ‖A.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ' _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, norm_mul]
  have h1 : ‖(((Equiv.Perm.sign σ' : ℤˣ) : ℤ) : P)‖ ≤ 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ') with h | h <;> simp [h]
  have h2 : ‖∏ i, A (σ' i) i‖ ≤ 1 := by
    rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hA _ _
  calc _ ≤ (1 : ℝ) * 1 := by
        refine mul_le_mul ?_ h2 (norm_nonneg _) zero_le_one
        simpa using h1
    _ = 1 := one_mul 1
end

section
variable {R : Type u} [CommRing R] {n : ℕ}
open Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm

theorem constantCoeff_subst_of_constantCoeff_eq_zero {m : ℕ} {a : Fin m → MvPowerSeries (Fin n) R}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (f : MvPowerSeries (Fin m) R) :
    constantCoeff (subst a f) = constantCoeff f := by
  have hs := hasSubst_of_constantCoeff_zero ha0
  have e : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  conv_lhs => rw [e]
  rw [subst_add hs, subst_C, map_add, constantCoeff_subst_eq_zero hs ha0 (by simp)]
  simp

noncomputable def scaleAddIndex (q : ℕ) (r : Fin n → Fin q) (I : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  q • I + Finsupp.equivFunOnFinite.symm fun i => (r i : ℕ)

noncomputable def decompComponent (q : ℕ) (f : MvPowerSeries (Fin n) R) (r : Fin n → Fin q) :
    MvPowerSeries (Fin n) R := fun I => coeff (scaleAddIndex q r I) f

theorem coeff_decompComponent (q : ℕ) (f : MvPowerSeries (Fin n) R) (r : Fin n → Fin q) (I : Fin n →₀ ℕ) :
    coeff I (decompComponent q f r) = coeff (scaleAddIndex q r I) f := rfl

noncomputable def monomialOfRem (q : ℕ) (r : Fin n → Fin q) : MvPowerSeries (Fin n) R :=
  monomial (Finsupp.equivFunOnFinite.symm fun i => (r i : ℕ)) 1

theorem coeff_monomialOfRem_mul_expand (q : ℕ) (hq : q ≠ 0) (r : Fin n → Fin q) (g : MvPowerSeries (Fin n) R)
    (K : Fin n →₀ ℕ) : coeff K (monomialOfRem q r * expand q hq g) =
      if ∀ i, K i % q = r i then coeff (Finsupp.equivFunOnFinite.symm fun i => K i / q) g else 0 := by
  classical
  set rf : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (r i : ℕ)
  have hrf : ∀ i, rf i = r i := fun i => by simp [rf]
  rw [monomialOfRem, coeff_monomial_mul, one_mul]
  split_ifs with h1 h2 h2
  · have hK : K - rf = q • (Finsupp.equivFunOnFinite.symm fun i => K i / q) := by
      ext i
      have e1 : (K - rf) i = K i - rf i := Finsupp.tsub_apply _ _ _
      have e2 : (q • (Finsupp.equivFunOnFinite.symm fun i => K i / q)) i = q * (K i / q) := by simp
      rw [e1, e2, hrf]
      have := Nat.div_add_mod (K i) q; rw [h2 i] at this; omega
    rw [hK, coeff_expand_smul]
  · push Not at h2
    obtain ⟨i, hi⟩ := h2
    refine coeff_expand_of_not_dvd q hq g (i := i) ?_
    intro hd
    have hle : rf i ≤ K i := h1 i
    rw [hrf] at hle
    apply hi
    have h3 : (K - rf) i = K i - r i := by rw [Finsupp.tsub_apply, hrf]
    rw [h3] at hd
    obtain ⟨c, hc⟩ := hd
    have := (r i).2
    rw [show K i = q * c + r i by omega, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt this
  · exfalso; apply h1
    intro i
    rw [hrf, ← h2 i]; exact Nat.mod_le _ _
  · rfl
end

section
variable {R : Type u} [CommRing R] {n : ℕ}

theorem coeff_scaleAddIndex_sum_monomialOfRem_mul_expand (q : ℕ) (hq : q ≠ 0) (g : (Fin n → Fin q) → MvPowerSeries (Fin n) R)
    (s : Fin n → Fin q) (I : Fin n →₀ ℕ) :
    coeff (scaleAddIndex q s I) (∑ r, monomialOfRem q r * expand q hq (g r)) = coeff I (g s) := by
  classical
  rw [map_sum, Finset.sum_eq_single s]
  · rw [coeff_monomialOfRem_mul_expand, if_pos]
    · have hI : (Finsupp.equivFunOnFinite.symm fun i => (scaleAddIndex q s I) i / q) = I := by
        ext i; simp only [scaleAddIndex, Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_add, Finsupp.coe_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Nat.mul_add_div (Nat.pos_of_ne_zero hq), Nat.div_eq_of_lt (s i).isLt, add_zero]
      rw [hI]
    · intro i; simp [scaleAddIndex, Nat.mod_eq_of_lt (s i).2]
  · intro r _ hr
    rw [coeff_monomialOfRem_mul_expand, if_neg]
    intro h; apply hr; funext i; apply Fin.ext
    have := h i; simp [scaleAddIndex, Nat.mod_eq_of_lt (s i).2] at this; omega
  · simp

theorem eq_sum_monomialOfRem_mul_expand_decompComponent (q : ℕ) (hq : q ≠ 0) (f : MvPowerSeries (Fin n) R) :
    f = ∑ r, monomialOfRem q r * expand q hq (decompComponent q f r) := by
  classical
  ext K
  set s : Fin n → Fin q := fun i => ⟨K i % q, Nat.mod_lt _ (Nat.pos_of_ne_zero hq)⟩
  set I : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => K i / q
  have hK : K = scaleAddIndex q s I := by
    ext i; simp [scaleAddIndex, s, I, Nat.div_add_mod]
  rw [hK, coeff_scaleAddIndex_sum_monomialOfRem_mul_expand, coeff_decompComponent]
end
end Desingularization.SemistableReduction.ArtinSchreierDiscs.BaseFiberDescent

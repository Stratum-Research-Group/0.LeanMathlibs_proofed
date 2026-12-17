import Desingularization.LogResolution.PurelyInseparableApproximation.OrthonormalTaylorExpansion
import Desingularization.CompleteValuedFields.BoundedCoeffs
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

namespace HasseDerivativeBounds

lemma exists_pow_le_norm_det {E : Type u} [NormedField E] {T : Type} : ∀ (m : ℕ) (r : T → Fin m → E),
    (∀ (c : Fin m → E) i (ε : ℝ), 0 < ε → ∃ I, ‖c i‖ ≤ ‖∑ i', c i' * r I i'‖ + ε) →
    ∀ θ : ℝ, 0 < θ → θ < 1 →
      ∃ f : Fin m → T, θ ^ m ≤ ‖Matrix.det (Matrix.of fun l i => r (f l) i)‖ := by
  intro m
  induction m with
  | zero => intro r _ θ _ _; exact ⟨Fin.elim0, by simp⟩
  | succ m ih =>
    intro r h θ h0 h1
    obtain ⟨I₀, hI⟩ := h (Pi.single 0 1) 0 (1 - θ) (by linarith)
    have hs : ∑ i', (Pi.single 0 1 : Fin (m + 1) → E) i' * r I₀ i' = r I₀ 0 := by
      simp [Pi.single_apply]
    rw [hs] at hI
    have hp : θ ≤ ‖r I₀ 0‖ := by
      simp only [Pi.single_eq_same, norm_one] at hI; linarith
    have hne : r I₀ 0 ≠ 0 := by
      intro h'; rw [h', norm_zero] at hp; linarith
    let ρ : Fin m → E := fun j => r I₀ j.succ / r I₀ 0
    let r' : T → Fin m → E := fun I j => r I j.succ - ρ j * r I 0
    have h' : ∀ (c : Fin m → E) i (ε : ℝ), 0 < ε →
        ∃ I, ‖c i‖ ≤ ‖∑ i', c i' * r' I i'‖ + ε := by
      intro c i ε hε
      obtain ⟨I, hI⟩ := h (Fin.cons (-∑ j, c j * ρ j) c) i.succ ε hε
      refine ⟨I, ?_⟩
      have e : ∑ i', (Fin.cons (-∑ j, c j * ρ j) c : Fin (m + 1) → E) i' * r I i' =
          ∑ i', c i' * r' I i' := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, r', mul_sub, Finset.sum_sub_distrib,
          Finset.sum_mul, mul_assoc, neg_mul]
        ring
      rw [e] at hI
      simpa using hI
    obtain ⟨f, hf⟩ := ih r' h' θ h0 h1
    refine ⟨Fin.cons I₀ f, ?_⟩
    let g : Fin (m + 1) → T := Fin.cons I₀ f
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) E :=
      Matrix.of fun l i => Fin.cases (r (g l) 0) (fun j => r' (g l) j) i
    have hdet : Matrix.det (Matrix.of fun l i => r (g l) i) = B.det := by
      rw [← Matrix.det_transpose, ← Matrix.det_transpose B]
      refine Matrix.det_eq_of_forall_row_eq_smul_add_const (Fin.cons 0 ρ) 0 (by simp) ?_
      intro i l
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [B]
      · simp [B, r']
    have hB : B.det = r I₀ 0 * Matrix.det (Matrix.of fun l j => r' (f l) j) := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      have hz : ∀ j : Fin m, B 0 j.succ = 0 := by
        intro j
        simp [B, r', g, ρ, div_mul_cancel₀ _ hne]
      have hsub : B.submatrix Fin.succ Fin.succ = Matrix.of fun l j => r' (f l) j := by
        ext l j
        simp [B, g]
      have h00 : B 0 0 = r I₀ 0 := by simp [B, g]
      simp [hz, hsub, h00]
    change θ ^ (m + 1) ≤ ‖Matrix.det (Matrix.of fun l i => r (g l) i)‖
    rw [hdet, hB, norm_mul, pow_succ, mul_comm]
    exact mul_le_mul hp hf (by positivity) (norm_nonneg _)

lemma exists_pos_lt_one_lt_mul_pow_add (m : ℕ) {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ x < x * θ ^ m + ε := by
  have hd : 0 < ((m : ℝ) + 1) * (x + 1) := by positivity
  let δ : ℝ := min (1 / 2) (ε / 2 / (((m : ℝ) + 1) * (x + 1)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ2 : δ * (((m : ℝ) + 1) * (x + 1)) ≤ ε / 2 :=
    (le_div_iff₀ hd).1 (min_le_right _ _)
  refine ⟨1 - δ, by linarith, by linarith, ?_⟩
  have hb : 1 + (m : ℝ) * (-δ) ≤ (1 + -δ) ^ m := one_add_mul_le_pow (by linarith) m
  have e : (1 : ℝ) + -δ = 1 - δ := by ring
  rw [e] at hb
  have h1 : x * (1 + (m : ℝ) * (-δ)) ≤ x * (1 - δ) ^ m := mul_le_mul_of_nonneg_left hb hx
  have h2 : x * (m : ℝ) ≤ ((m : ℝ) + 1) * (x + 1) := by
    have : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  have h3 : δ * (x * (m : ℝ)) ≤ δ * (((m : ℝ) + 1) * (x + 1)) :=
    mul_le_mul_of_nonneg_left h2 hδ0.le
  nlinarith

lemma norm_det_le_one {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {n : Type} [Fintype n]
    [DecidableEq n] (A : Matrix n n Q) (h : ∀ i j, ‖A i j‖ ≤ 1) : ‖A.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun s _ => ?_
  have hp : ‖∏ i, A (s i) i‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign s) with e | e <;> simpa [e] using hp

lemma norm_det_mul_norm_le_of_norm_sum_mul_le {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {m : ℕ}
    (N : Matrix (Fin m) (Fin m) Q) (h : ∀ l i, ‖N l i‖ ≤ 1) (c : Fin m → Q) (i : Fin m)
    {C : ℝ} (hC : 0 ≤ C) (hy : ∀ l, ‖∑ i', c i' * N l i'‖ ≤ C) : ‖N.det‖ * ‖c i‖ ≤ C := by
  have e : N.adjugate.mulVec (N.mulVec c) = N.det • c := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have e2 : N.det * c i = ∑ l, N.adjugate i l * ∑ i', c i' * N l i' := by
    have := congrFun e i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at this
    rw [← this]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [← norm_mul, e2]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun l _ => ?_
  rw [norm_mul]
  have ha : ‖N.adjugate i l‖ ≤ 1 := by
    rw [Matrix.adjugate_apply]
    refine norm_det_le_one _ fun a b => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · simp only [Pi.single_apply]
      split_ifs <;> simp
    · exact h _ _
  calc _ ≤ 1 * C := mul_le_mul ha (hy l) (norm_nonneg _) zero_le_one
    _ = C := one_mul C

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {σ : Type} [Fintype σ]

lemma coeff_hasseDeriv (I J : σ →₀ ℕ) (f : MvPowerSeries σ E) :
    coeff J (hasseDeriv I f) = (∏ s, ((J s + I s).choose (I s) : E)) * coeff (J + I) f := rfl

lemma constantCoeff_hasseDeriv (I : σ →₀ ℕ) (f : MvPowerSeries σ E) :
    constantCoeff (hasseDeriv I f) = coeff I f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_hasseDeriv]
  simp

lemma norm_coeff_hasseDeriv_le_one (I J : σ →₀ ℕ) {f : MvPowerSeries σ E} (h : ∀ I, ‖coeff I f‖ ≤ 1) :
    ‖coeff J (hasseDeriv I f)‖ ≤ 1 := by
  rw [coeff_hasseDeriv, norm_mul, norm_prod]
  refine mul_le_one₀ ?_ (norm_nonneg _) (h _)
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => IsUltrametricDist.norm_natCast_le_one E _

def boundedSubring (E : Type u) [NormedField E] [IsUltrametricDist E] (σ : Type) :
    Subring (MvPowerSeries σ E) where
  carrier := {f | HasBoundedCoeffs f}
  mul_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul
  one_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one
  add_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add
  zero_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero
  neg_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_neg

end

def boundedRingHom {E Q : Type u} [NormedField E] [NormedField Q] [IsUltrametricDist E] {σ : Type}
    (ξ : {f : MvPowerSeries σ E // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} → Q)
    (hadd : ∀ f g h, h.1 = f.1 + g.1 → ξ h = ξ f + ξ g)
    (hmul : ∀ f g h, h.1 = f.1 * g.1 → ξ h = ξ f * ξ g)
    (hiso : ∀ f, ‖ξ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm f.1) : boundedSubring E σ →+* Q where
  toFun f := ξ ⟨f.1, f.2⟩
  map_add' f g := hadd ⟨f.1, f.2⟩ ⟨g.1, g.2⟩ ⟨(f + g).1, (f + g).2⟩ rfl
  map_mul' f g := hmul ⟨f.1, f.2⟩ ⟨g.1, g.2⟩ ⟨(f * g).1, (f * g).2⟩ rfl
  map_zero' := by
    have h := hadd ⟨0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero⟩ ⟨0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero⟩ ⟨0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero⟩ (by simp)
    have h' : ξ ⟨0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero⟩ = 0 := by simpa using h
    exact h'
  map_one' := by
    have h := hmul ⟨1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one⟩ ⟨1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one⟩ ⟨1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one⟩ (by simp)
    have hn : ξ ⟨1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one⟩ ≠ 0 := by
      intro h0
      have := hiso ⟨1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one⟩
      rw [h0, norm_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_one] at this
      norm_num at this
    exact (mul_eq_left₀ hn).1 h.symm

end HasseDerivativeBounds

open Desingularization.LogResolution.DeckTransformations.HasseDerivativeBounds in
theorem orthonormalTaylorExpansion : OrthonormalTaylorExpansion.{u} := by
  intro E Q _ _ _ _ σ _ m a ξ hadd hmul hiso ha horth b hb c i ε hε
  classical
  have hr : ∀ (c : Fin m → E) i (ε : ℝ), 0 < ε →
      ∃ I : σ →₀ ℕ, ‖c i‖ ≤ ‖∑ i', c i' * coeff I (a i')‖ + ε := by
    intro c i ε hε
    have hbd : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ i', c i' • a i') :=
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i' _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (ha i').1
    obtain ⟨I, hI⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_norm_coeff_of_lt_supNorm hbd (c := Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', c i' • a i') - ε) (by linarith)
    refine ⟨I, ?_⟩
    have e : coeff I (∑ i', c i' • a i') = ∑ i', c i' * coeff I (a i') := by
      simp [map_sum]
    rw [e] at hI
    linarith [horth c i]
  obtain ⟨θ, h0, h1, hθ⟩ := exists_pos_lt_one_lt_mul_pow_add m (norm_nonneg (c i)) (half_pos hε)
  obtain ⟨f, hf⟩ := exists_pow_le_norm_det m (fun (I : σ →₀ ℕ) i => coeff I (a i)) hr θ h0 h1
  by_contra hcon
  push Not at hcon
  let x := boundedRingHom ξ hadd hmul hiso
  let M : Matrix (Fin m) (Fin m) (boundedSubring E σ) := Matrix.of fun l i => ⟨(b i (f l)).1, (b i (f l)).2⟩
  let N : Matrix (Fin m) (Fin m) Q := x.mapMatrix M
  have hN : ∀ l i, N l i = ξ (b i (f l)) := fun _ _ => rfl
  have hD : x M.det = N.det := RingHom.map_det x M
  let κ : boundedSubring E σ →+* E := (constantCoeff (R := E)).comp (boundedSubring E σ).subtype
  have hκ : κ M.det = Matrix.det (Matrix.of fun l i => coeff (f l) (a i)) := by
    rw [RingHom.map_det]
    congr 1
    ext l i
    change constantCoeff (b i (f l)).1 = coeff (f l) (a i)
    rw [hb, constantCoeff_hasseDeriv]
  have hlow : θ ^ m ≤ ‖N.det‖ := by
    rw [← hD]
    change θ ^ m ≤ ‖ξ ⟨M.det.1, M.det.2⟩‖
    rw [hiso]
    refine hf.trans ?_
    rw [← hκ]
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (M.det.2 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs M.det.1) 0
    simpa [κ] using this
  have hent : ∀ l i, ‖N l i‖ ≤ 1 := by
    intro l i
    rw [hN, hiso, hb]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one fun J => norm_coeff_hasseDeriv_le_one _ _ fun I => ?_
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (ha i).1 I).trans (ha i).2
  have hC : 0 ≤ ‖c i‖ - ε := by
    have := hcon 0
    linarith [norm_nonneg (∑ i', c i' * ξ (b i' 0))]
  have hcr := norm_det_mul_norm_le_of_norm_sum_mul_le N hent c i hC fun l => by
    have := hcon (f l)
    simp only [hN]
    linarith
  have h2 : θ ^ m * ‖c i‖ ≤ ‖N.det‖ * ‖c i‖ := mul_le_mul_of_nonneg_right hlow (norm_nonneg _)
  nlinarith [mul_comm (θ ^ m) ‖c i‖]

end Desingularization.LogResolution.DeckTransformations

import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.HasseDerivCoeff
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BlockCoefficients
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.HasseDerivatives

variable {F Q : Type u} [NormedField F] [IsUltrametricDist F] [NormedField Q] [IsUltrametricDist Q]
  {σ : Type} [Fintype σ]

lemma intCast_sum (Z : {f : MvPowerSeries σ F // IsBounded f} → Q)
    (hadd : ∀ f g h, h.1 = f.1 + g.1 → Z h = Z f + Z g)
    (hmul : ∀ f g h, h.1 = f.1 * g.1 → Z h = Z f * Z g)
    (Ψ : F →+* Q) (hC : ∀ (c : F) f, f.1 = C c → Z f = Ψ c)
    {ι : Type*} (s : Finset ι) (c : ι → F) (g : ι → MvPowerSeries σ F) (hg : ∀ i, IsBounded (g i))
    (G : {f : MvPowerSeries σ F // IsBounded f}) (hG : G.1 = ∑ i ∈ s, c i • g i) :
    Z G = ∑ i ∈ s, Ψ (c i) * Z ⟨g i, hg i⟩ := by
  classical
  induction s using Finset.induction_on generalizing G with
  | empty =>
    rw [Finset.sum_empty]
    rw [hC 0 G (by rw [hG, Finset.sum_empty, map_zero]), map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hG ⊢
    let g1 : {f : MvPowerSeries σ F // IsBounded f} := ⟨c a • g a, hasBoundedCoeffs_smul _ (hg a)⟩
    let g2 : {f : MvPowerSeries σ F // IsBounded f} :=
      ⟨∑ i ∈ s, c i • g i, hasBoundedCoeffs_sum _ _ fun i _ => hasBoundedCoeffs_smul _ (hg i)⟩
    let gc : {f : MvPowerSeries σ F // IsBounded f} := ⟨C (c a), hasBoundedCoeffs_C _⟩
    have h1 := hadd g1 g2 G hG
    have h2 := hmul gc ⟨g a, hg a⟩ g1 (by show c a • g a = C (c a) * g a; rw [smul_eq_C_mul])
    have h3 := hC (c a) gc rfl
    rw [h1, h2, h3, ih g2 rfl]

theorem norm_blockCoeff_le (hT : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.taylorIso.{u}) (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete F)
    (hval : ∀ d : ℝ, 0 < d → ∃ μ : F, ‖μ‖ = d)
    (Z : {f : MvPowerSeries σ F // IsBounded f} → Q)
    (hadd : ∀ f g h, h.1 = f.1 + g.1 → Z h = Z f + Z g)
    (hmul : ∀ f g h, h.1 = f.1 * g.1 → Z h = Z f * Z g) (hiso : ∀ f, ‖Z f‖ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f.1)
    (Ψ : F →+* Q) (hΨ : ∀ x, ‖Ψ x‖ = ‖x‖) (hC : ∀ (c : F) f, f.1 = C c → Z f = Ψ c)
    {r : ℕ} (φ : Fin r → MvPowerSeries σ F) (hφ : ∀ s, IsBounded (φ s)) (c : Fin r → Q) {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    (∀ J, ‖∑ s, c s * Z ⟨hasseDeriv J (φ s), isBounded_hasseDeriv J (hφ s)⟩‖ ≤ ρ) ↔
      ∀ I, ‖∑ s, c s * Ψ (coeff I (φ s))‖ ≤ ρ := by
  classical
  let x : Fin r → boundedSubring F σ := fun s => ⟨φ s, hφ s⟩
  let N : boundedSubring F σ → ℝ := fun v => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (v : MvPowerSeries σ F)
  have hNadd : ∀ v w : boundedSubring F σ, N (v + w) ≤ max (N v) (N w) := fun v w => supNorm_add_le v.2 w.2
  have hNsmul : ∀ (a : F) (v : boundedSubring F σ), N (a • v) = ‖a‖ * N v := fun a v => supNorm_smul a v.2
  have hNdef : ∀ v : boundedSubring F σ, N v = 0 → v = 0 := fun v h =>
    Subtype.ext ((supNorm_eq_zero_iff v.2).1 h)
  obtain ⟨m, zv, hspan, hz1, hzon⟩ := gaussNorm_eq_sup hNadd hNsmul hNdef hsph hval r x
  let z : Fin m → MvPowerSeries σ F := fun i => (zv i : MvPowerSeries σ F)
  have hzb : ∀ i, IsBounded (z i) := fun i => (zv i).2
  have hcoe : ∀ d : Fin m → F, ((∑ i, d i • zv i : boundedSubring F σ) : MvPowerSeries σ F) = ∑ i, d i • z i := by
    intro d; simp [z]
  have horth : ∀ (d : Fin m → F) i, ‖d i‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ i', d i' • z i') := by
    intro d i; rw [← hcoe]; exact hzon d i
  choose B hB using fun s => (Submodule.mem_span_range_iff_exists_fun F).1 (hspan s)
  have hφz : ∀ s, φ s = ∑ b, B s b • z b := by
    intro s
    have := congrArg (fun v : boundedSubring F σ => (v : MvPowerSeries σ F)) (hB s)
    rw [hcoe] at this
    exact this.symm
  let y : Fin m → Q := fun b => ∑ s, c s * Ψ (B s b)
  have hI : ∀ I, ∑ s, c s * Ψ (coeff I (φ s)) = ∑ b, y b * Ψ (coeff I (z b)) := by
    intro I
    simp only [hφz, map_sum, coeff_smul, map_mul, Finset.mul_sum, y, Finset.sum_mul,
      mul_assoc]
    exact Finset.sum_comm
  have hJ : ∀ J, ∑ s, c s * Z ⟨hasseDeriv J (φ s), isBounded_hasseDeriv J (hφ s)⟩ =
      ∑ b, y b * Z ⟨hasseDeriv J (z b), isBounded_hasseDeriv J (hzb b)⟩ := by
    intro J
    have e : ∀ s, Z ⟨hasseDeriv J (φ s), isBounded_hasseDeriv J (hφ s)⟩ =
        ∑ b, Ψ (B s b) * Z ⟨hasseDeriv J (z b), isBounded_hasseDeriv J (hzb b)⟩ := by
      intro s
      refine intCast_sum Z hadd hmul Ψ hC Finset.univ (B s) (fun b => hasseDeriv J (z b))
        (fun b => isBounded_hasseDeriv J (hzb b)) _ ?_
      show hasseDeriv J (φ s) = _
      rw [hφz s, hasseDeriv_sum_smul]
    simp only [e, Finset.mul_sum, y, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hent1 : ∀ I b, ‖Ψ (coeff I (z b))‖ ≤ 1 := fun I b => by
    rw [hΨ]; exact (norm_coeff_le_supNorm (hzb b) I).trans (hz1 b)
  have hent2 : ∀ J b, ‖Z ⟨hasseDeriv J (z b), isBounded_hasseDeriv J (hzb b)⟩‖ ≤ 1 := fun J b => by
    rw [hiso]
    exact supNorm_le zero_le_one fun K => TaylorIsomorphism.norm_coeff_hasseDeriv_le _ _ fun I =>
      (norm_coeff_le_supNorm (hzb b) I).trans (hz1 b)
  have hup : ∀ (e : Fin m → Q), (∀ b, ‖e b‖ ≤ 1) → (∀ b, ‖y b‖ ≤ ρ) → ‖∑ b, y b * e b‖ ≤ ρ := by
    intro e he hy
    refine norm_sum_le_sup_norm _ _ hρ fun b _ => ?_
    rw [norm_mul]
    calc ‖y b‖ * ‖e b‖ ≤ ρ * 1 := mul_le_mul (hy b) (he b) (_root_.norm_nonneg _) hρ
      _ = ρ := mul_one ρ
  constructor
  · intro h
    have hy : ∀ b, ‖y b‖ ≤ ρ := by
      intro b
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨J, hJ'⟩ := hT F Q σ m z Z hadd hmul hiso (fun i => ⟨hzb i, hz1 i⟩) horth
        (fun i I => ⟨hasseDeriv I (z i), isBounded_hasseDeriv I (hzb i)⟩) (fun _ _ => rfl) y b ε hε
      have := h J
      rw [hJ] at this
      linarith
    intro I; rw [hI]; exact hup _ (fun b => hent1 I b) hy
  · intro h
    have hy : ∀ b, ‖y b‖ ≤ ρ := fun b =>
      coeff_map_eq Ψ hΨ z (fun i => ⟨hzb i, hz1 i⟩) horth y hρ (fun I => by rw [← hI]; exact h I) b
    intro J; rw [hJ]; exact hup _ (fun b => hent2 J b) hy

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.BlockCoefficients

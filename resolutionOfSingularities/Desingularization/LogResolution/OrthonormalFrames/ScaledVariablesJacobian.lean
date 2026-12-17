import Desingularization.LogResolution.OrthonormalFrames.ExpansionOnField
import Desingularization.CompleteValuedFields.SeparableZerosDefs
import Desingularization.LogResolution.IsometricExtensions.JacobianEvaluationBounds
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.ModelCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

noncomputable def scaleVars (π : Q) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun I => π ^ I.degree * coeff I g

lemma coeff_scaleVars (π : Q) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (I : Fin j →₀ ℕ) : coeff I (scaleVars π g) = π ^ I.degree * coeff I g := rfl

lemma evalTsum_scaleVars (π : Q) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (b : Fin j → Q) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b (scaleVars π g) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => π * b m) g := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  congr 1; funext I
  rw [coeff_scaleVars, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_const_mul]; ring

lemma isRestricted_scaleVars {π : Q} (hπ : ‖π‖ < 1) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.IsRestricted (scaleVars π g) := by
  obtain ⟨C, hC⟩ := hg
  intro ε hε
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨D, hD⟩ : ∃ D : ℕ, C * ‖π‖ ^ D < ε := by
    rcases eq_or_lt_of_le hC0 with h | h
    · exact ⟨0, by rw [← h]; simpa using hε⟩
    obtain ⟨D, hD⟩ := exists_pow_lt_of_lt_one (div_pos hε h) hπ
    exact ⟨D, by rwa [lt_div_iff₀' h] at hD⟩
  apply (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le (σ := Fin j) D).subset
  intro I hI
  simp only [Set.mem_setOf_eq, coeff_scaleVars, norm_mul, norm_pow] at hI ⊢
  by_contra hlt
  push_neg at hlt
  have h1 : ‖π‖ ^ I.degree ≤ ‖π‖ ^ D := pow_le_pow_of_le_one (norm_nonneg _) hπ.le hlt.le
  have : ‖π‖ ^ I.degree * ‖coeff I g‖ ≤ C * ‖π‖ ^ D := by
    rw [mul_comm]; exact mul_le_mul (hC I) h1 (by positivity) hC0
  linarith

lemma formalPartialDeriv_scaleVars (π : Q) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (scaleVars π g) = C π * scaleVars π (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m g) := by
  ext I
  rw [coeff_C_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, coeff_scaleVars, coeff_scaleVars, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv]
  rw [map_add, Finsupp.degree_single, pow_succ]; ring

lemma evalTsum_C_mul (π : Q) (S : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (a : Fin j → Q) : Desingularization.NonarchimedeanAnalysis.evalTsum a (C π * S) = π * Desingularization.NonarchimedeanAnalysis.evalTsum a S := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← tsum_mul_left]
  congr 1; funext I; rw [coeff_C_mul, mul_assoc]

lemma formalPartialDeriv_sub_C (m : Fin j) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (c : Q) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (g - C c) = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m g := by
  ext I
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, map_sub, coeff_C, if_neg, sub_zero]
  intro h
  have := congrArg (fun J : Fin j →₀ ℕ => J m) h
  simp at this

end

section
variable {k : Type u} [Field k] {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [Algebra k Q]

lemma det_evalTsum_formalPartialDeriv_eq_jacobian [CompleteSpace Q] (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) {y : Fin j → Q}
    (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) :
    (Matrix.of fun i m => Desingularization.NonarchimedeanAnalysis.evalTsum y (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (β i))).det = Desingularization.NonarchimedeanAnalysis.evalTsum y (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) := by
  let M' : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) Q) := Matrix.of fun a b => ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (β a), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hβ a) b⟩
  have h1 : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β = (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) Q).val M'.det := by
    unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
    rw [AlgHom.map_det]; rfl
  have h2 : Desingularization.NonarchimedeanAnalysis.evalTsum y (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalAlgHom y hy M'.det := by rw [h1]; rfl
  rw [h2, AlgHom.map_det]; rfl

theorem countable_fiber_of_hasConstantNorm_jacobian (hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q) (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m))
    (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) (c : Fin j → Q) :
    {b : Fin j → Q | InOpenUnitPolydisc b ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum b (β m) = c m}.Countable := by
  classical
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hQ.sph
  set Z := {b : Fin j → Q | InOpenUnitPolydisc b ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum b (β m) = c m}
  have hr : ∀ N : ℕ, 0 < (1 : ℝ) - 1 / (N + 2) ∧ (1 : ℝ) - 1 / (N + 2) < 1 := by
    intro N
    have : (0 : ℝ) < N + 2 := by positivity
    constructor
    · rw [sub_pos, div_lt_one this]; linarith
    · have : 0 < 1 / ((N : ℝ) + 2) := by positivity
      linarith
  choose π hπ using fun N : ℕ => hQ.onto (1 - 1 / (N + 2)) (hr N).1.le
  let ZN : ℕ → Set (Fin j → Q) := fun N => {b ∈ Z | ∀ m, ‖b m‖ ≤ 1 - 1 / (N + 2)}
  have hcover : Z ⊆ ⋃ N, ZN N := by
    intro b hb
    obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hb.1
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - ρ))
    refine Set.mem_iUnion.2 ⟨N, hb, fun m => (hρ m).trans ?_⟩
    have h1 : 0 < 1 - ρ := by linarith
    have h2 : 1 / ((N : ℝ) + 2) ≤ 1 - ρ := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ h1] at hN
      nlinarith
    linarith
  refine Set.Countable.mono hcover (Set.countable_iUnion fun N => Set.Finite.countable ?_)
  have hπ1 : ‖π N‖ < 1 := by rw [hπ N]; exact (hr N).2
  have hπ0 : π N ≠ 0 := by
    intro h; have := hπ N; rw [h, norm_zero] at this; linarith [(hr N).1]
  let f : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun i => scaleVars (π N) (β i - C (c i))
  have hmapid : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, map (algebraMap Q Q) g = g := fun g => by ext; simp
  have hc0 : 0 < ‖π N‖ ^ j * ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖ :=
    mul_pos (pow_pos (norm_pos_iff.2 hπ0) j) (norm_pos_iff.2 hJ.1)
  have hfin := (hFZ Q Q j f _ hc0 (fun i => isRestricted_scaleVars hπ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hβ i) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _))) (by
    intro a ha
    have hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => π N * a m := fun m => by
      rw [norm_mul]; calc ‖π N‖ * ‖a m‖ ≤ ‖π N‖ * 1 := by gcongr; exact ha m
        _ < 1 := by rw [mul_one]; exact hπ1
    have e : (Matrix.of fun i m => Desingularization.NonarchimedeanAnalysis.evalTsum a (map (algebraMap Q Q) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (f i)))) =
        π N • Matrix.of fun i m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => π N * a m) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (β i)) := by
      ext i m
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hmapid, f]
      rw [formalPartialDeriv_scaleVars, evalTsum_C_mul, evalTsum_scaleVars, formalPartialDeriv_sub_C]
    rw [e, Matrix.det_smul, Fintype.card_fin, det_evalTsum_formalPartialDeriv_eq_jacobian β hβ hy, norm_mul, norm_pow,
      Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem.norm_evalTsum_of_hasConstantNorm hJ hy])).1
  refine (hfin.image fun b' m => π N * b' m).subset ?_
  intro b hb
  refine ⟨fun m => (π N)⁻¹ * b m, ⟨fun m => ?_, fun i => ?_⟩, ?_⟩
  · rw [norm_mul, norm_inv, hπ N, inv_mul_le_iff₀ (hr N).1, mul_one]; exact hb.2 m
  · rw [hmapid, evalTsum_scaleVars]
    have : (fun m => π N * ((π N)⁻¹ * b m)) = b := by funext m; field_simp
    rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hb.1.1 (hβ i) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, hb.1.2 i, sub_self]
  · funext m; field_simp

end

end Desingularization.LogResolution.DeckTransformations.ModelCoordinates

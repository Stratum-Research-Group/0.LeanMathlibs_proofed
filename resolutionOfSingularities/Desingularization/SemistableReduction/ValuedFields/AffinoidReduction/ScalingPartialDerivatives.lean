import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.ExtensionFieldLift
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.Conductor
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.BoundedSeriesJacobian
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.HullSubstitution
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

noncomputable def scale (π : Q) (g : series j Q) : series j Q := fun I => π ^ I.degree * coeff I g

lemma coeff_scale (π : Q) (g : series j Q) (I : Fin j →₀ ℕ) : coeff I (scale π g) = π ^ I.degree * coeff I g := rfl

lemma evalAt_scale (π : Q) (g : series j Q) (b : Fin j → Q) :
    evalAt b (scale π g) = evalAt (fun m => π * b m) g := by
  rw [eval_eq_tsum, eval_eq_tsum]
  congr 1; funext I
  rw [coeff_scale, monotone_scale]; ring

lemma isRestricted_scale {π : Q} (hπ : ‖π‖ < 1) {g : series j Q} (hg : IsBounded g) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (scale π g) := by
  obtain ⟨C, hC⟩ := hg
  intro ε hε
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨D, hD⟩ : ∃ D : ℕ, C * ‖π‖ ^ D < ε := by
    rcases eq_or_lt_of_le hC0 with h | h
    · exact ⟨0, by rw [← h]; simpa using hε⟩
    obtain ⟨D, hD⟩ := exists_pow_lt_of_lt_one (div_pos hε h) hπ
    exact ⟨D, by rwa [lt_div_iff₀' h] at hD⟩
  apply (finite_setOf_degree_le (σ := Fin j) D).subset
  intro I hI
  simp only [Set.mem_setOf_eq, coeff_scale, norm_mul, norm_pow] at hI ⊢
  by_contra hlt
  push_neg at hlt
  have h1 : ‖π‖ ^ I.degree ≤ ‖π‖ ^ D := pow_le_pow_of_le_one (norm_nonneg _) hπ.le hlt.le
  have : ‖π‖ ^ I.degree * ‖coeff I g‖ ≤ C * ‖π‖ ^ D := by
    rw [mul_comm]; exact mul_le_mul (hC I) h1 (by positivity) hC0
  linarith

lemma partialDeriv_scale (π : Q) (g : series j Q) (m : Fin j) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing m (scale π g) = C π * scale π (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing m g) := by
  ext I
  rw [coeff_C_mul, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.coeff_pderiv, coeff_scale, coeff_scale, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.coeff_pderiv]
  rw [map_add, Finsupp.degree_single, pow_succ]; ring

lemma evalAt_C_mul (π : Q) (S : series j Q) (a : Fin j → Q) : evalAt a (C π * S) = π * evalAt a S := by
  rw [eval_eq_tsum, eval_eq_tsum, ← tsum_mul_left]
  congr 1; funext I; rw [coeff_C_mul, mul_assoc]

lemma partialDeriv_sub_C (m : Fin j) (g : series j Q) (c : Q) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing m (g - C c) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing m g := by
  ext I
  rw [Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.coeff_pderiv, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.coeff_pderiv, map_sub, coeff_C, if_neg, sub_zero]
  intro h
  have := congrArg (fun J : Fin j →₀ ℕ => J m) h
  simp at this

end

section
variable {k : Type u} [Field k] {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [Algebra k Q]

lemma evalAt_det_partialDeriv [CompleteSpace Q] (β : Fin j → series j Q) (hβ : ∀ m, IsBounded (β m)) {y : Fin j → Q}
    (hy : IsInDomain y) :
    (Matrix.of fun i m => evalAt y (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing m (β i))).det = evalAt y (jacobian β) := by
  let M' : Matrix (Fin j) (Fin j) (bounded (Fin j) Q) := Matrix.of fun a b => ⟨Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing b (β a), isBounded_pderiv (hβ a) b⟩
  have h1 : jacobian β = (bounded (Fin j) Q).val M'.det := by
    unfold jacobian
    rw [AlgHom.map_det]; rfl
  have h2 : evalAt y (jacobian β) = evalHom y hy M'.det := by rw [h1]; rfl
  rw [h2, AlgHom.map_det]; rfl

theorem countable_zeros (hQ : LargeAction k Q) (hFZ : FiniteZeros.{u}) (β : Fin j → series j Q) (hβ : ∀ m, IsBounded (β m))
    (hJ : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (jacobian β)) (c : Fin j → Q) :
    {b : Fin j → Q | IsInDomain b ∧ ∀ m, evalAt b (β m) = c m}.Countable := by
  classical
  have := completeSpace_of_sphericallyComplete hQ.sph
  set Z := {b : Fin j → Q | IsInDomain b ∧ ∀ m, evalAt b (β m) = c m}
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
    obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_radius hb.1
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
  let f : Fin j → series j Q := fun i => scale (π N) (β i - C (c i))
  have hmapid : ∀ g : series j Q, map (algebraMap Q Q) g = g := fun g => by ext; simp
  have hc0 : 0 < ‖π N‖ ^ j * ‖constantCoeff (jacobian β)‖ :=
    mul_pos (pow_pos (norm_pos_iff.2 hπ0) j) (norm_pos_iff.2 hJ.1)
  have hfin := (hFZ Q Q j f _ hc0 (fun i => isRestricted_scale hπ1 (hasBoundedCoeffs_sub (hβ i) (hasBoundedCoeffs_C _))) (by
    intro a ha
    have hy : IsInDomain fun m => π N * a m := fun m => by
      rw [norm_mul]; calc ‖π N‖ * ‖a m‖ ≤ ‖π N‖ * 1 := by gcongr; exact ha m
        _ < 1 := by rw [mul_one]; exact hπ1
    have e : (Matrix.of fun i m => evalAt a (map (algebraMap Q Q) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing m (f i)))) =
        π N • Matrix.of fun i m => evalAt (fun m => π N * a m) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing m (β i)) := by
      ext i m
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hmapid, f]
      rw [partialDeriv_scale, evalAt_C_mul, evalAt_scale, partialDeriv_sub_C]
    rw [e, Matrix.det_smul, Fintype.card_fin, evalAt_det_partialDeriv β hβ hy, norm_mul, norm_pow,
      Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberHomeomorphism.norm_eval_const hJ hy])).1
  refine (hfin.image fun b' m => π N * b' m).subset ?_
  intro b hb
  refine ⟨fun m => (π N)⁻¹ * b m, ⟨fun m => ?_, fun i => ?_⟩, ?_⟩
  · rw [norm_mul, norm_inv, hπ N, inv_mul_le_iff₀ (hr N).1, mul_one]; exact hb.2 m
  · rw [hmapid, evalAt_scale]
    have : (fun m => π N * ((π N)⁻¹ * b m)) = b := by funext m; field_simp
    rw [this, eval_sub hb.1.1 (hβ i) (hasBoundedCoeffs_C _), eval_C, hb.1.2 i, sub_self]
  · funext m; field_simp

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.HullSubstitution

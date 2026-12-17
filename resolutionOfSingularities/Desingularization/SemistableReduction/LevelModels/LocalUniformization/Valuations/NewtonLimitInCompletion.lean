import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.NewtonIteration
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.JacobianSeparability
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.AbsoluteValueCompletion
open MvPolynomial Filter Topology
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.MultivariateHensel
open Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.ClosureInCompletion

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {n : ℕ}

theorem eval_map_ringHom {A : Type*} [CommRing A] (f : Ω →+* A) (y : Fin n → Ω) (P : MvPolynomial (Fin n) Ω) :
    eval (fun j => f (y j)) (map f P) = f (eval y P) := by
  rw [eval_map]
  show _ = f (eval₂ (RingHom.id Ω) y P)
  rw [eval₂_comp_left]; rfl

theorem dist_toCompletion (a b : Ω) : dist (toCompletion w a) (toCompletion w b) = w (a - b) := by
  rw [dist_eq_norm, ← map_sub, norm_toCompletion]

theorem exists_tendsto_toCompletion_of_geometric (x : ℕ → Fin n → Ω) (r t : ℝ≥0) (ht : t < 1)
    (hx : ∀ m j, w (x (m + 1) j - x m j) ≤ r * t ^ (m + 1)) :
    ∃ Y : Fin n → Completion w, (∀ j, Tendsto (fun m => toCompletion w (x m j)) atTop (𝓝 (Y j))) ∧
      ∀ m j, ‖Y j - toCompletion w (x m j)‖ ≤ r * t ^ (m + 1) := by
  have hb : ∀ m j m', m ≤ m' → w (x m' j - x m j) ≤ r * t ^ (m + 1) := by
    intro m j m' hm
    induction m', hm using Nat.le_induction with
    | base => simp
    | succ m' hm ih =>
      have e : x (m' + 1) j - x m j = (x (m' + 1) j - x m' j) + (x m' j - x m j) := by ring
      rw [e]
      refine (w.map_add _ _).trans (max_le ((hx m' j).trans ?_) ih)
      exact mul_le_mul' le_rfl (pow_le_pow_of_le_one (by positivity) ht.le (by omega))
  have hc : ∀ j, CauchySeq fun m => toCompletion w (x m j) := fun j => by
    refine cauchySeq_of_le_geometric (t : ℝ) (r * t) (by exact_mod_cast ht) fun m => ?_
    rw [dist_comm, dist_toCompletion]
    have := hx m j
    calc ((w (x (m + 1) j - x m j) : ℝ≥0) : ℝ) ≤ ((r * t ^ (m + 1) : ℝ≥0) : ℝ) := by exact_mod_cast this
      _ = r * t * t ^ m := by push_cast; ring
  choose Y hY using fun j => cauchySeq_tendsto_of_complete (hc j)
  refine ⟨Y, hY, fun m j => ?_⟩
  have h1 : Tendsto (fun m' => ‖toCompletion w (x m' j) - toCompletion w (x m j)‖) atTop (𝓝 ‖Y j - toCompletion w (x m j)‖) :=
    ((hY j).sub_const _).norm
  refine le_of_tendsto h1 (eventually_atTop.2 ⟨m, fun m' hm => ?_⟩)
  rw [← map_sub, norm_toCompletion]
  exact_mod_cast hb m j m' hm

theorem tendsto_toCompletion_eval (x : ℕ → Fin n → Ω) (Y : Fin n → Completion w)
    (hY : ∀ j, Tendsto (fun m => toCompletion w (x m j)) atTop (𝓝 (Y j))) (P : MvPolynomial (Fin n) Ω) :
    Tendsto (fun m => toCompletion w (eval (x m) P)) atTop (𝓝 (eval Y (map (toCompletion w) P))) := by
  have h : Tendsto (fun m => fun j => toCompletion w (x m j)) atTop (𝓝 Y) := tendsto_pi_nhds.2 hY
  have := ((continuous_eval (map (toCompletion w) P)).tendsto Y).comp h
  refine this.congr fun m => ?_
  simp only [Function.comp_apply]
  exact eval_map_ringHom (toCompletion w) (x m) P

theorem eval_map_toCompletion_eq_zero_of_tendsto (x : ℕ → Fin n → Ω) (Y : Fin n → Completion w)
    (hY : ∀ j, Tendsto (fun m => toCompletion w (x m j)) atTop (𝓝 (Y j))) (P : MvPolynomial (Fin n) Ω) (b : ℕ → ℝ)
    (hb : ∀ m, (w (eval (x m) P) : ℝ) ≤ b m) (hb0 : Tendsto b atTop (𝓝 0)) :
    eval Y (map (toCompletion w) P) = 0 := by
  have h0 : Tendsto (fun m => toCompletion w (eval (x m) P)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun m => by rw [norm_toCompletion]; exact hb m) hb0
  exact tendsto_nhds_unique (tendsto_toCompletion_eval w x Y hY P) h0

noncomputable def jacobianMatrixCompletion (G : Fin n → MvPolynomial (Fin n) Ω) (Y : Fin n → Completion w) :
    Matrix (Fin n) (Fin n) (Completion w) :=
  Matrix.of fun i j => eval Y (pderiv j (map (toCompletion w) (G i)))

theorem norm_det_jacobianMatrixCompletion_of_tendsto (G : Fin n → MvPolynomial (Fin n) Ω) (x : ℕ → Fin n → Ω) (Y : Fin n → Completion w)
    (hY : ∀ j, Tendsto (fun m => toCompletion w (x m j)) atTop (𝓝 (Y j))) (r : ℝ≥0)
    (hr : ∀ m, w (jacobianMatrix G (x m)).det = r) : ‖(jacobianMatrixCompletion w G Y).det‖ = r := by
  let Dp : MvPolynomial (Fin n) Ω := (Matrix.of fun i j => pderiv j (G i)).det
  have hD : ∀ y : Fin n → Ω, eval y Dp = (jacobianMatrix G y).det := fun y => by
    rw [RingHom.map_det]; rfl
  have hDC : eval Y (map (toCompletion w) Dp) = (jacobianMatrixCompletion w G Y).det := by
    rw [RingHom.map_det, RingHom.map_det]
    congr 1; ext i j
    simp [jacobianMatrixCompletion, pderiv_map]
  have h := (tendsto_toCompletion_eval w x Y hY Dp).norm
  simp only [norm_toCompletion, hD, hr] at h
  rw [← hDC]
  exact tendsto_nhds_unique h tendsto_const_nhds

end Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.MultivariateHensel

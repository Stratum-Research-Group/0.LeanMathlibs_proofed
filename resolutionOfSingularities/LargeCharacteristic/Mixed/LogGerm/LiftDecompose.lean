import LargeCharacteristic.Mixed.LogGerm.Cone
import LargeCharacteristic.Mixed.LogGerm.Basic
import LargeCharacteristic.Mixed.LogGerm.Compare
import LargeCharacteristic.Mixed.LogGerm.CompareLevels

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

section LogLiftDecompose

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {p₀ N₀ : ℕ}
  {Ng : ℕ} (g : Gauge Ng)

theorem logLiftDecompose_Y_mem {a : ℕ} {Y : Fin a → D} {ω : Fin a → ℝ} {ε : Fin s → ℝ} (j : Fin a) :
    Y j ∈ valuativeLevel (Fin.append Y e) (Fin.append ω ε) (ω j) := by
  intro v _ _ r _ hz
  have h := hz (Fin.castAdd s j)
  simpa only [Fin.append_left] using h

theorem logLiftDecompose_filt_le {m a : ℕ} (x : Fin m → D) (Y : Fin a → D) (w : Fin a → ℚ)
    (ε ε' : Fin s → ℝ) (r : ℝ) :
    logFiltration (e := e) x Y w ε r ≤
      logFiltration (e := e) x Y w ε' r ⊔ Ideal.span (Set.range e) := by
  classical
  rw [logFiltration, Ideal.span_le]
  rintro _ ⟨α, β, γ, hW, rfl⟩
  by_cases hγ : ∀ j, γ j = 0
  · apply Ideal.mem_sup_left
    refine Ideal.subset_span ⟨α, β, γ, ?_, rfl⟩
    simpa [hγ] using hW
  · push Not at hγ
    obtain ⟨j, hj⟩ := hγ
    apply Ideal.mem_sup_right
    refine Ideal.mul_mem_left _ _ ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun k => e k ^ γ k) (Finset.mem_univ j)]
    exact Ideal.mul_mem_right _ _
      (Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self j)) _ (Nat.pos_of_ne_zero hj))

variable {m₀ a₀ f₀ m₁ a₁ f₁ : ℕ} {x₀ : Fin m₀ → D} {Y₀ : Fin a₀ → D} {u₀ : Fin f₀ → D}
  {w₀ : Fin a₀ → ℚ} {x₁ : Fin m₁ → D} {Y₁ : Fin a₁ → D} {u₁ : Fin f₁ → D} {w₁ : Fin a₁ → ℚ}

theorem logLiftDecompose_level (hD : IsLogGerm D e p₀ N₀) [NeZero Ng] (hNg : Ng = N₀)
    (hg : g.Good (ringChar (ResidueField D))) (hL₀ : IsLogGermLift (e := e) g x₀ Y₀ u₀ w₀)
    (hL₁ : IsLogGermLift (e := e) g x₁ Y₁ u₁ w₁) {ε' : Fin s → ℝ}
    (hε' : ε' ∈ logOmega (e := e) x₁ Y₁ w₁) :
    ∃ M : ℝ, (fun _ => M) ∈ logOmega (e := e) x₀ Y₀ w₀ ∧
      ∀ r : ℝ, 0 < r → r ≤ 1 →
        valuativeLevel (Fin.append Y₀ e) (Fin.append (fun j => (w₀ j : ℝ)) fun _ => M) r ≤
          valuativeLevel (Fin.append Y₁ e) (Fin.append (fun j => (w₁ j : ℝ)) ε') r ⊔
            Ideal.span (Set.range e) := by
  obtain ⟨M₀, hM₀⟩ := logOmega_const_mem g hD hL₀
  obtain ⟨M₁, hM₁⟩ := logOmega_const_mem g hD hL₁
  have h0 := hM₀ (max M₀ M₁) (le_max_left _ _)
  have h1 := hM₁ (max M₀ M₁) (le_max_right _ _)
  refine ⟨max M₀ M₁, h0, fun r hr hr1 => ?_⟩
  rw [logCompare_levels g hD hL₀ hNg hg hL₁ h0 h1 r, logLevel_eq_logFiltration g hD hL₁ h1 hr hr1]
  refine (logLiftDecompose_filt_le x₁ Y₁ w₁ _ ε' r).trans (sup_le_sup_right ?_ _)
  exact logCompareChange_filt_le_level x₁ Y₁ w₁ ε' _ _ hε'.2 (fun j => logLiftDecompose_Y_mem j)
    (fun j => compareLevels_e_mem j le_rfl) r

theorem logLiftDecompose_main (hD : IsLogGerm D e p₀ N₀) [NeZero Ng] (hNg : Ng = N₀)
    (hg : g.Good (ringChar (ResidueField D))) (hL₀ : IsLogGermLift (e := e) g x₀ Y₀ u₀ w₀)
    (hL₁ : IsLogGermLift (e := e) g x₁ Y₁ u₁ w₁) {ε' : Fin s → ℝ}
    (hε' : ε' ∈ logOmega (e := e) x₁ Y₁ w₁) :
    (∀ i, ∃ y ∈ valuativeLevel (Fin.append Y₁ e) (Fin.append (fun j => (w₁ j : ℝ)) ε') 1,
      ∃ h ∈ Ideal.span (Set.range e), x₀ i = y + h) ∧
    (∀ j, ∃ y ∈ valuativeLevel (Fin.append Y₁ e) (Fin.append (fun j => (w₁ j : ℝ)) ε') (w₀ j),
      ∃ h ∈ Ideal.span (Set.range e), Y₀ j = y + h) := by
  obtain ⟨M, hM, hle⟩ := logLiftDecompose_level g hD hNg hg hL₀ hL₁ hε'
  have split : ∀ (r : ℝ) (z : D), 0 < r → r ≤ 1 →
      z ∈ valuativeLevel (Fin.append Y₀ e) (Fin.append (fun j => (w₀ j : ℝ)) fun _ => M) r →
      ∃ y ∈ valuativeLevel (Fin.append Y₁ e) (Fin.append (fun j => (w₁ j : ℝ)) ε') r,
        ∃ h ∈ Ideal.span (Set.range e), z = y + h := by
    intro r z hr hr1 hz
    obtain ⟨y, hy, h, hh, hyh⟩ := Submodule.mem_sup.1 (hle r hr hr1 hz)
    exact ⟨y, hy, h, hh, hyh.symm⟩
  refine ⟨fun i => split 1 _ one_pos le_rfl (hM.2 i), fun j => ?_⟩
  exact split _ _ (by exact_mod_cast (hL₀.2.2.1 j).1) (by exact_mod_cast (hL₀.2.2.1 j).2)
    (logLiftDecompose_Y_mem j)

theorem logLiftDecompose_of_good [NeZero N₀] {g : Gauge N₀} (hD : IsLogGerm D e p₀ N₀)
    (hg : ∀ p, p₀ ≤ p → g.Good p) (hL₀ : IsLogGermLift (e := e) g x₀ Y₀ u₀ w₀)
    (hL₁ : IsLogGermLift (e := e) g x₁ Y₁ u₁ w₁) {ε' : Fin s → ℝ}
    (hε' : ε' ∈ logOmega (e := e) x₁ Y₁ w₁) :
    (∀ i, ∃ y ∈ valuativeLevel (Fin.append Y₁ e) (Fin.append (fun j => (w₁ j : ℝ)) ε') 1,
      ∃ h ∈ Ideal.span (Set.range e), x₀ i = y + h) ∧
    (∀ j, ∃ y ∈ valuativeLevel (Fin.append Y₁ e) (Fin.append (fun j => (w₁ j : ℝ)) ε') (w₀ j),
      ∃ h ∈ Ideal.span (Set.range e), Y₀ j = y + h) := by
  exact logLiftDecompose_main g hD rfl (hg _ hD.le_residueChar) hL₀ hL₁ hε'

end LogLiftDecompose

end LargeCharacteristic.Mixed

end

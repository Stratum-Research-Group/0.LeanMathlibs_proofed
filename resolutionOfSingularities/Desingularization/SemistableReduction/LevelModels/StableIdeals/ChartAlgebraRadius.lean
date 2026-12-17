import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FunctionFieldForm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.FramesAndCubes
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationAxioms
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.LevelSubrings

theorem exists_algebraMap_eq_radius_mul_mem_chartAlgebra {kk : Type u} [Field kk] {g : ValuedGround kk} (hBS : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE)
    (m : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PresentationFamily A.F.X) (hm : m ∈ A.c.M) (i : m.ι) :
    ∃ (c : g.Eb) (b : A.K), c ≠ 0 ∧ b ∈ m.A i ∧ algebraMap g.Eb A.K c = (m.p i).T * b := by
  set A₀ := m.A i with hA₀
  set T := (m.p i).T with hT
  set w : A.K := algebraMap g.Eb A.K A.F.ϖ with hwdef
  have hϖ1 : g.vE A.F.ϖ ≤ 1 := by
    have : ((g.vE A.F.ϖ : ℝ≥0) : ℝ) ≤ 1 := by rw [A.F.nrm, Real.exp_le_one_iff]; norm_num
    exact_mod_cast this
  have hϖ0 : A.F.ϖ ≠ 0 := by
    intro h0
    have := A.F.nrm
    rw [h0, map_zero, NNReal.coe_zero] at this
    exact (Real.exp_pos (-1)).ne this
  have hw : w ∈ A₀ := A₀.algebraMap_mem (⟨A.F.ϖ, hϖ1⟩ : g.vE.integer)
  have hloc : ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A₀, ∃ b ∈ A₀, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R b ∧
      ∃ n : ℕ, b * w ^ n ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A₀ {T} := by
    intro R hR
    have hRX : R ∈ A.F.X := (m.chart i).2.1 hR
    have hmono := A.c.rad m hm i R hR
    have hwp : w ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.F.X A.F.π R := by
      apply Submodule.subset_span
      exact ⟨R, hRX, ⟨le_rfl, subset_rfl⟩, by rw [A.F.const R hRX]; exact Submodule.subset_span rfl⟩
    obtain ⟨-, n, hn⟩ := hmono.2.2 hwp
    obtain ⟨b, hb, hbU, hb'⟩ := (hBS.span_loc ((hBS.spec_iff.1 hR).2)).1 hn
    exact ⟨b, hb, hbU, n, hb'⟩
  set I : Set A.K := {d | d ∈ A₀ ∧ ∃ n : ℕ, d * w ^ n ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A₀ {T}} with hI
  have h1 : (1 : A.K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A₀ I := by
    refine hBS.span_local.2 fun R hR => ?_
    obtain ⟨b, hb, hbU, n, hbn⟩ := hloc R hR
    have hbI : b ∈ I := ⟨hb, n, hbn⟩
    have := Submodule.smul_mem (Submodule.span R I) (⟨b⁻¹, hbU.2.2⟩ : R) (Submodule.subset_span hbI)
    rwa [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel₀ hbU.2.1] at this
  have smulW : ∀ (k : ℕ) {y : A.K}, y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A₀ {T} →
      w ^ k * y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A₀ {T} := by
    intro k y hy
    have := Submodule.smul_mem (Submodule.span A₀ {T}) (⟨w ^ k, A₀.pow_mem hw k⟩ : A₀) hy
    rwa [Subalgebra.smul_def, smul_eq_mul] at this
  have key : ∀ x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A₀ I, ∃ n : ℕ, x * w ^ n ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A₀ {T} := by
    intro x hx
    refine Submodule.span_induction
      (p := fun x _ => ∃ n : ℕ, x * w ^ n ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A₀ {T}) ?_ ?_ ?_ ?_ hx
    · rintro x ⟨-, n, hn⟩
      exact ⟨n, hn⟩
    · exact ⟨0, by rw [zero_mul]; exact Submodule.zero_mem _⟩
    · rintro x y - - ⟨n, hn⟩ ⟨k, hk⟩
      refine ⟨n + k, ?_⟩
      have e : (x + y) * w ^ (n + k) = w ^ k * (x * w ^ n) + w ^ n * (y * w ^ k) := by ring
      rw [e]
      exact Submodule.add_mem _ (smulW k hn) (smulW n hk)
    · rintro a x - ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have e : (a • x) * w ^ n = (a : A.K) * (x * w ^ n) := by
        rw [Subalgebra.smul_def, smul_eq_mul]; ring
      rw [e]
      have := Submodule.smul_mem (Submodule.span A₀ {T}) a hn
      rwa [Subalgebra.smul_def, smul_eq_mul] at this
  obtain ⟨n, hn⟩ := key 1 h1
  rw [one_mul] at hn
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hn
  refine ⟨A.F.ϖ ^ n, a, pow_ne_zero _ hϖ0, a.2, ?_⟩
  rw [map_pow, ← ha, Subalgebra.smul_def, smul_eq_mul, mul_comm]

end Desingularization.SemistableReduction.LevelSubrings

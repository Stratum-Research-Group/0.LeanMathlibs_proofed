import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.FractionSubalgebraScaling
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.UnitScalingRadical
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CoefficientSubring
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubeLogBlowupDeformation
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {K : Type u} [Field K]

noncomputable def singleVariableSubst {n : ℕ} (j0 : Fin n) : Fin n → MvPowerSeries Unit K :=
  fun j => if j = j0 then X () else 0

theorem singleVariableSubst_hasCoeffsInWithoutConstant {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Algebra k K] {n : ℕ} (j0 : Fin n) (S : Subalgebra vk.integer K) : HasCoeffsInWithoutConstant (S : Set K) (singleVariableSubst (K := K) j0) := by
  intro j
  unfold singleVariableSubst; split_ifs
  · exact ⟨hasCoeffsIn_X S (), by simp⟩
  · exact ⟨fun d => by rw [map_zero]; exact S.zero_mem, map_zero _⟩

theorem singleVariableSubst_hasSubst {n : ℕ} (j0 : Fin n) : HasSubst (singleVariableSubst (K := K) j0) :=
  hasSubst_of_constantCoeff_zero (fun j => by unfold singleVariableSubst; split_ifs <;> simp)

theorem subst_prod_one_add_X_pow {n : ℕ} (j0 : Fin n) (e : Fin n → ℕ) :
    substAlgHom (singleVariableSubst_hasSubst (K := K) j0) (∏ j, (1 + X j) ^ e j : MvPowerSeries (Fin n) K) =
      (1 + X ()) ^ e j0 := by
  rw [map_prod, Finset.prod_eq_single j0]
  · rw [map_pow, map_add, map_one, substAlgHom_apply, subst_X (singleVariableSubst_hasSubst j0)]; simp [singleVariableSubst]
  · intro j _ hj
    rw [map_pow, map_add, map_one, substAlgHom_apply, subst_X (singleVariableSubst_hasSubst j0)]; simp [singleVariableSubst, hj]
  · intro h; exact absurd (Finset.mem_univ _) h

end

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem torusMapsCoeffsIntoNormalizedBlowup (hN : CommutativeAlgebra.NormalizedBlowupProperties vk) (hI : CommutativeAlgebra.IdealSheafProperties vk) (hT : BallFamilies.TorusPresentationProperties vk) (hK : BallFamilies.CoeffPreservationProperties vk)
    (hA : BallFamilies.CoeffSpanProperties vk) (hB : BallFamilies.PowerSeriesExtensionProperties vk) : CubeSquareResolves.TorusMapsCoeffsIntoNormalizedBlowup vk := by
  intro A B i ι _ _ v N hc W x a θ hW hx hθi hθv
  classical
  obtain ⟨_, _, hNj, hw⟩ := B.c.isTor
  obtain ⟨σ, hσ⟩ := hc.wt
  let j0 : Fin B.c.tor.N := Fin.cast hNj.symm (σ.symm (Sum.inr a))
  have hj0 : σ (Fin.cast hNj j0) = Sum.inr a := by simp [j0]
  have hcs : HasSubst (singleVariableSubst (K := B.K) j0) := singleVariableSubst_hasSubst j0
  let φ := substAlgHom (R := B.K) hcs
  let θ' : PowerSeriesHom vk B.K Unit := (φ.restrictScalars k).comp B.c.tor.τ
  have hθ' : ∀ f, θ' f = φ (B.c.tor.τ f) := fun f => rfl
  have key : ∀ (l : Fin B.j → ℤ) (f : B.K), f ∈ B.F.G.pc l →
      θ' f * (1 + X ()) ^ (-l (Fin.cast hNj j0)).toNat = C f * (1 + X ()) ^ (l (Fin.cast hNj j0)).toNat := by
    intro l f hf
    have h1 := congrArg φ (hw l f hf)
    rw [map_mul, map_mul, subst_prod_one_add_X_pow j0 (fun j => (-l (Fin.cast hNj j)).toNat),
      subst_prod_one_add_X_pow j0 (fun j => (l (Fin.cast hNj j)).toNat)] at h1
    rw [hθ', h1]
    congr 1
    show substAlgHom (R := B.K) hcs (C f) = C f
    rw [substAlgHom_apply, subst_C]
  have hIf : ∀ (l : Fin A.j → ℤ) (f : A.K), f ∈ A.F.G.pc l → θ' (i f) = C (i f) := by
    intro l f hf
    have hmem : i f ∈ B.F.G.pc (fun b => Sum.elim l (0 : ι → ℤ) (σ b)) := by
      have := hσ l 0 f hf
      rwa [show (∏ a, v a ^ (0 : ι → ℤ) a) = 1 by simp, mul_one] at this
    have := key _ _ hmem
    simp only [hj0, Sum.elim_inr, Pi.zero_apply, neg_zero, Int.toNat_zero, pow_zero, mul_one] at this
    exact this
  have hV : ∀ b, θ' (v b) = if b = a then C (v b) * (1 + X ()) else C (v b) := by
    intro b
    have hmem : v b ∈ B.F.G.pc (fun b' => Sum.elim (0 : Fin A.j → ℤ) (Pi.single b 1) (σ b')) := by
      have := hσ 0 (Pi.single b 1) 1 A.F.G.one
      rwa [map_one, one_mul, Finset.prod_eq_single b (fun c _ hc => by simp [hc]) (by simp),
        Pi.single_eq_same, zpow_one] at this
    have := key _ _ hmem
    simp only [hj0, Sum.elim_inr] at this
    by_cases hb : b = a
    · subst hb; simp at this; rw [if_pos rfl]; exact this
    · rw [if_neg hb]; simp [Ne.symm hb] at this; exact this
  have hS : IntermediateField.adjoin k (i '' {f | ∃ l, f ∈ A.F.G.pc l} ∪ Set.range v) = ⊤ := by
    rw [eq_top_iff, ← hc.gen, IntermediateField.adjoin_le_iff]
    rintro _ (⟨f, rfl⟩ | ⟨b, rfl⟩)
    · obtain ⟨p, hp, q, hq, _, rfl⟩ := A.F.G.frac f
      have hsum : ∀ g ∈ ⨆ l, A.F.G.pc l,
          i g ∈ IntermediateField.adjoin k (i '' {f | ∃ l, f ∈ A.F.G.pc l} ∪ Set.range v) := by
        intro g hg
        refine Submodule.iSup_induction _ (motive := fun g =>
          i g ∈ IntermediateField.adjoin k (i '' {f | ∃ l, f ∈ A.F.G.pc l} ∪ Set.range v)) hg ?_ ?_ ?_
        · intro l g hg; exact IntermediateField.subset_adjoin k _ (Or.inl ⟨g, ⟨l, hg⟩, rfl⟩)
        · rw [map_zero]; exact zero_mem _
        · intro x y hx hy; rw [map_add]; exact add_mem hx hy
      rw [map_div₀]; exact div_mem (hsum p hp) (hsum q hq)
    · exact IntermediateField.subset_adjoin k _ (Or.inr ⟨b, rfl⟩)
  have : IsDomain (MvPowerSeries Unit B.K) := NoZeroDivisors.to_isDomain _
  have heq : θ = θ' := hB.hom_ext _ θ θ' hS (by
    rintro _ (⟨f, ⟨l, hl⟩, rfl⟩ | ⟨b, rfl⟩)
    · rw [hθi, hIf l f hl]
    · rw [hθv, hV])
  have hθeq : ∀ f, θ f = subst (singleVariableSubst j0) (B.c.tor.τ f) := fun f => by rw [heq, hθ', substAlgHom_apply]
  have hQ := hW.1
  have hvar := hN.var B.F.var hQ.1
  have hinvsp : B.F.G.IsCoveredByHomogeneousCharts (normalizedBlowup B.variety W) := hvar.2.2.2 B.F.G B.F.inv hQ.2.1
  have htx : MapsCoeffsInto B.c.tor.τ (x : Set B.K) := hT.keeps_sp B.c.isTor hinvsp x hx
  have hkeep : MapsCoeffsInto θ (x : Set B.K) := by
    intro f hf
    rw [hθeq]
    have := hA.coefIn_subst (R := x) (S := (x : Set B.K)) (singleVariableSubst_hasCoeffsInWithoutConstant j0 x)
      (by rw [span_coe_eq_self]; exact htx f hf)
    rwa [span_coe_eq_self] at this
  refine ⟨hkeep, fun m hm => ?_⟩
  have hmove : IsDeformationMap (θ : B.K → MvPowerSeries Unit B.K) := fun f => by
    rw [hθeq, (hA.subst_lin (B.c.tor.τ f) () (fun j => (singleVariableSubst_hasCoeffsInWithoutConstant j0 x j).2)).1]; exact B.c.tor.id0 f
  set G0 : Set B.K := {f | ∃ R ∈ B.F.X, Dominates x R ∧ f ∈ B.F.π R} with hG0
  have hπx : B.boundaryIdeal x = span x G0 := rfl
  have hlev : MapsFieldOfDefinitionToPowerSeries vk ⇑θ := by
    obtain ⟨K₀, hK₀, htor, -⟩ := B.c.lev
    refine ⟨K₀, hK₀, fun f hf d => ?_⟩
    rw [hθeq]
    exact (show ∀ d, coeff d (subst (singleVariableSubst j0) (B.c.tor.τ f)) ∈ K₀.toSubring from
      BallFamilies.VanishesBelowDegree.subst_mem_coeffSubring K₀.toSubring hcs (fun j => by
        intro e
        unfold singleVariableSubst; split_ifs
        · rw [coeff_X]; split_ifs
          exacts [K₀.toSubring.one_mem, K₀.toSubring.zero_mem]
        · rw [map_zero]; exact K₀.toSubring.zero_mem) (by intro e; exact htor f hf e)) d
  have hϖ0 : B.F.ϖ ≠ 0 := by
    intro h0
    have h1 := B.F.nrm
    rw [h0, map_zero, NNReal.coe_zero] at h1
    exact (Real.exp_pos _).ne h1
  have hϖπ : algebraMap k B.K B.F.ϖ ∈ B.boundaryIdeal x := by
    obtain ⟨R0, hR0, _, _, _, _, _, _, hdom⟩ := hx
    rw [hπx]
    exact subset_span _ _ ⟨R0, hR0, hdom, by rw [B.F.const R0 hR0]; exact subset_span _ _ rfl⟩
  exact BallFamilies.ScalesByUnit.scalesByUnit_of_const_mem_radical hK θ hmove hlev (isPoint_of_mem_of_isSeparatedVariety hvar.1 hx) hkeep hm.1 hϖ0 (hm.2.2 hϖπ)
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CubeLogBlowupDeformation

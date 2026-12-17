import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushedValuationInduction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.MonomialDenominatorsAffineModel
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FamilyCast
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.StableChartHahnComponents
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace PushedValuationInduction
namespace PushedTower

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem apply_mem_adjoinParams (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) (i : Fin j) : T i ∈ adjoinParams K₀ T :=
  (le_sup_right : adjoin k (Set.range T) ≤ adjoinParams K₀ T) (subset_adjoin k _ ⟨i, rfl⟩)

end

theorem exists_one_lt_forall_mul_lt_one {m : ℕ} (c : Fin m → ℝ≥0) (hc : ∀ l, c l < 1) :
    ∃ ρ₀ : ℝ≥0, 1 < ρ₀ ∧ ∀ l, c l * ρ₀ < 1 := by
  set M : ℝ≥0 := Finset.univ.sup c with hMdef
  have hM : M < 1 := (Finset.sup_lt_iff (by simp : (⊥ : ℝ≥0) < 1)).2 fun l _ => hc l
  have hcM : ∀ l, c l ≤ M := fun l => Finset.le_sup (f := c) (Finset.mem_univ l)
  have h1M : (0 : ℝ≥0) < 1 + M := by positivity
  refine ⟨2 / (1 + M), ?_, fun l => ?_⟩
  · rw [lt_div_iff₀ h1M]
    rw [← NNReal.coe_lt_coe] at hM ⊢
    push_cast at hM ⊢
    linarith
  · rw [← mul_div_assoc, div_lt_one h1M]
    have := hcM l
    rw [← NNReal.coe_lt_coe] at hM ⊢
    rw [← NNReal.coe_le_coe] at this
    push_cast at hM ⊢
    linarith

end PushedTower

section
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction.PushedTower

theorem towerWithPushedValuationOfTowerExists : InductionOnCorank.TowerWithPushedValuationOfTowerExists.{u} := by
  intro hTow hPushed kk _ _ gr κ _ _ _ _ p _ _ hrk hH hAxisLetter hAxisFacts hTorELU
  intro _ _ p' _ _ _ _ hBig K₀ j T N a n St t₀ j₀ sd hS hc M g A Ψ hC
  have hpp : p = p' := by
    have h1 : CharP gr.Eb p := charP_of_injective_algebraMap (algebraMap kk gr.Eb).injective p
    exact CharP.eq gr.Eb h1 (by assumption)
  subst hpp
  classical
  obtain ⟨hEF, hInd, hMonomialLocalUnifBase, hValFieldFiniteType, hFull, -, hGa⟩ := hS
  obtain ⟨-, hMtr, -, hA, -⟩ := hC
  have hMonomialLocalUniformization : HasMonomialLocalUniformization (normValuation _) (adjoinParams K₀ T) :=
    (hTorELU K₀ j T N a hEF hInd hGa (fun i => let ⟨_, ht⟩ := St.tori i; ⟨_, ht⟩)).2 (StabilizingGaussExtensionCorankSucc.hasMonomialLocalUniformization_of_everywhere hMonomialLocalUnifBase)
  have hPos := StabilizingGaussExtensionCorankSucc.hasPositiveCorank_of_corank_pos (adjoinParams K₀ T) hc
  set nt : Finset (Fin St.m) := Finset.univ.filter fun l => ¬ (St.Ax l).IsTightAt (St.Ax l).radius with hnt
  let lA : Fin nt.card → Fin St.m := fun i => (nt.equivFin.symm i).1
  have hlA : ∀ i, ¬ (St.Ax (lA i)).IsTightAt (St.Ax (lA i)).radius := fun i =>
    (Finset.mem_filter.1 (nt.equivFin.symm i).2).2
  have hlet : ∀ i, ∃ ℓ : EntireLetter gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T)) (AbsorbingWords.RealHahnSeriesField κ) 1,
      IsLetterOfFamily (St.family (St.fam (lA i))) (St.par (lA i)) ℓ ∧
      ∀ P s, PreservesValuation (normValuation _) P → (∀ i, ‖s i‖ ≤ 1) → ∀ (f : adjoinParams K₀ T), (f : AbsorbingWords.RealHahnSeriesField κ) ∈ (St.Ax (lA i)).Sg →
        HasSum (fun e => P (PowerSeries.coeff e ((St.Ax (lA i)).τ f)) *
          (P ⟨T (St.var (lA i)), apply_mem_adjoinParams K₀ T _⟩ * s 0) ^ e) (ℓ.act P s f) := by
    intro i
    have hth := (hAxisFacts hBig (adjoinParams K₀ T) (St.Ax (lA i))).1
    have hn : ‖T (St.var (lA i))‖₊ = (St.Ax (lA i)).radius := St.var_norm _
    have hlt : (St.Ax (lA i)).radius < 1 := lt_of_le_of_lt (min_le_left _ _) (St.Ax (lA i)).cap_lt
    rw [← hn] at hlt
    exact hAxisLetter hBig (adjoinParams K₀ T) (St.Ax (lA i)) N a ⟨T (St.var (lA i)), apply_mem_adjoinParams K₀ T _⟩ (St.par (lA i))
      (St.family (St.fam (lA i))) hGa (St.isAx _) (by rw [hn]; exact hth)
      (by rw [← coe_nnnorm]; exact_mod_cast hlt) (by rw [hn]; exact hlA i)
  choose ℓA hℓA using hlet
  choose B hB using fun l => (St.Ax l).Sg_aff
  obtain ⟨A', P, hA', -, -, hP, hden⟩ := exists_isAffineModel_ge_hasMonomialDenominatorsOver hA B (fun l => (hB l).1)
  obtain ⟨ρ₀, hρ₀, hρ⟩ := exists_one_lt_forall_mul_lt_one (fun l => (St.Ax l).cap) (fun l => (St.Ax l).cap_lt)
  have hDmem : ∀ d ∈ Finset.univ.image (fun i => T (St.var (lA i))), d ∈ adjoinParams K₀ T ∧ d ≠ 0 ∧ ‖d‖₊ * ρ₀ < 1 := by
    intro d hd
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hd
    have hn : ‖T (St.var (lA i))‖₊ = (St.Ax (lA i)).radius := St.var_norm _
    have hth : 0 < (St.Ax (lA i)).radius := (hAxisFacts hBig (adjoinParams K₀ T) (St.Ax (lA i))).2.1 hFull hMonomialLocalUniformization
    refine ⟨apply_mem_adjoinParams K₀ T _, fun h0 => ?_, ?_⟩
    · rw [h0, nnnorm_zero] at hn
      exact hth.ne hn
    · rw [hn]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (hρ (lA i))
  obtain ⟨C₁, ρA, hC₁A', hC₁P, hρA, hρA₀, hX⟩ := hTow kk gr κ p hrk hH (adjoinParams K₀ T) hValFieldFiniteType hMonomialLocalUniformization hFull hPos N a hGa n St.family
    St.grp t₀ j₀ sd nt.card ℓA (fun i => ⟨_, _, (hℓA i).1⟩) A' hA' P hP ρ₀ hρ₀ _ hDmem
  have hd := hden C₁ hC₁A' (fun x hx => (hC₁P x hx).1)
  refine ⟨nt.card, lA, ℓA, C₁, ρA, ?_, ?_, ?_, hρA, ?_, hd.1, ?_, ?_⟩
  · intro i i' h
    exact nt.equivFin.symm.injective (Subtype.ext h)
  · intro l
    refine ⟨fun h => ⟨nt.equivFin ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩, by simp [lA]⟩, ?_⟩
    rintro ⟨i, rfl⟩
    exact hlA i
  · intro i
    refine ⟨(hℓA i).1, fun P s hP hs f z hz hf => ?_⟩
    have hz' : z = ⟨T (St.var (lA i)), apply_mem_adjoinParams K₀ T _⟩ := Subtype.ext hz
    subst hz'
    exact (hℓA i).2 P s hP hs f hf
  · intro l
    exact lt_of_le_of_lt (mul_le_mul (min_le_left _ _) hρA₀ (by positivity) (by positivity)) (hρ l)
  · intro l B' _ hc'
    exact StabilizingGaussExtensionCorankZero.hasMonomialDenominatorsOver_of_localizationAtCenter_eq (hd.2 l) ((hB l).2.symm.trans hc')
  · intro E hE
    obtain ⟨X, hX1, hX2, hX3, hXD, hXe, hXs, hXg, -⟩ := hX E hE
    obtain ⟨Y, hY⟩ := hPushed kk gr κ p hrk hH K₀ j T hEF hInd hMonomialLocalUnifBase hValFieldFiniteType hFull N a hGa n St.family St.tori nt.card ℓA X
      hXe hXg M hMtr
    exact ⟨X, Y, hX1, hX2, hX3, hXs,
      fun i => hXD _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩), hY⟩

end
end PushedValuationInduction
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

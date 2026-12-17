import Desingularization.SemistableReduction.PushedTowers.TowerPushforward
import Desingularization.SemistableReduction.GoodOpenLoci.LetterTowerDefs
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace PushedInductionDatum

section
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
open Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum.PushedTower

theorem existsTowerOfNonTightLetters_of_tower (hrk : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite Set.univ)
    (hTow : ExistsTowerWithRadiusBound.{u}) (hPushed : ExistsPushedValuation.{u}) (hAxisLetter : ExistsLetterOfCoordinateFamilyNotTight k (Desingularization.AbsorbingWords.RealHahnSeries κ))
    (hAxisFacts : FormalFlowRadiusProperties k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hTorELU : TorusInvariantGaussAndLocalMonomialization k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : ExistsTowerOfNonTightLetters k κ := by
  intro _ _ p _ _ _ _ hBig K₀ j T N a n St t₀ j₀ sd ω hω hωs hωf hS hc M g A Ψ hC
  classical
  obtain ⟨hEF, hInd, hHasLocalMonomializationBase, hRankOneFunctionFieldVal, hFull, -, hGa⟩ := hS
  obtain ⟨-, hMtr, -, hA, -⟩ := hC
  have hHasLocalMonomialization : HasLocalMonomialization (normValuation _) (adjoinTuple K₀ T) :=
    (hTorELU K₀ j T N a hEF hInd hGa (fun i => let ⟨_, ht⟩ := St.tori i; ⟨_, ht⟩)).2
      (FlowStabilizationCorankSucc.hasLocalMonomialization_of_atAllEmbeddings hHasLocalMonomializationBase)
  have hPos := FlowStabilizationCorankSucc.hasPosCorank_of_corank_pos (adjoinTuple K₀ T) hc
  set nt : Finset (Fin St.m) := Finset.univ.filter fun l => ¬ (St.Ax l).IsTight (St.Ax l).radius with hnt
  let lA : Fin nt.card → Fin St.m := fun i => (nt.equivFin.symm i).1
  have hlA : ∀ i, ¬ (St.Ax (lA i)).IsTight (St.Ax (lA i)).radius := fun i =>
    (Finset.mem_filter.1 (nt.equivFin.symm i).2).2
  have hlet : ∀ i, ∃ ℓ : HenselianPointAction k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1,
      IsLetterOfFamily (St.family (St.fam (lA i))) (St.par (lA i)) ℓ ∧
      ∀ P s, IsOverValuation (normValuation _) P → (∀ i, ‖s i‖ ≤ 1) → ∀ (f : adjoinTuple K₀ T), (f : Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ (St.Ax (lA i)).Sg →
        HasSum (fun e => P (PowerSeries.coeff e ((St.Ax (lA i)).τ f)) *
          (P ⟨T (St.var (lA i)), mem_adjoinTuple K₀ T _⟩ * s 0) ^ e) (ℓ.act P s f) := by
    intro i
    have hth := (hAxisFacts hBig (adjoinTuple K₀ T) (St.Ax (lA i))).1
    have hn : ‖T (St.var (lA i))‖₊ = (St.Ax (lA i)).radius := St.var_norm _
    have hlt : (St.Ax (lA i)).radius < 1 := lt_of_le_of_lt (min_le_left _ _) (St.Ax (lA i)).cap_lt
    rw [← hn] at hlt
    exact hAxisLetter hBig (adjoinTuple K₀ T) (St.Ax (lA i)) N a ⟨T (St.var (lA i)), mem_adjoinTuple K₀ T _⟩
      (St.par (lA i)) (St.family (St.fam (lA i))) hGa (St.isAx _) (by rw [hn]; exact hth)
      (by rw [← coe_nnnorm]; exact_mod_cast hlt) (by rw [hn]; exact hlA i)
  choose ℓA hℓA using hlet
  choose B hB using fun l => (St.Ax l).Sg_aff
  obtain ⟨A', P, hA', -, -, hP, hden⟩ := exists_isAffineModel_forall_hasMonomialDenominatorsOver hA B (fun l => (hB l).1)
  obtain ⟨ρ₀, hρ₀, hρ⟩ := exists_one_lt_mul_lt_one (fun l => (St.Ax l).cap) (fun l => (St.Ax l).cap_lt)
  have hDmem : ∀ d ∈ Finset.univ.image (fun i => T (St.var (lA i))),
      d ∈ adjoinTuple K₀ T ∧ d ≠ 0 ∧ ‖d‖₊ * ρ₀ < 1 := by
    intro d hd
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hd
    have hn : ‖T (St.var (lA i))‖₊ = (St.Ax (lA i)).radius := St.var_norm _
    have hth : 0 < (St.Ax (lA i)).radius := (hAxisFacts hBig (adjoinTuple K₀ T) (St.Ax (lA i))).2.1 hFull hHasLocalMonomialization
    refine ⟨mem_adjoinTuple K₀ T _, fun h0 => ?_, ?_⟩
    · rw [h0, nnnorm_zero] at hn
      exact hth.ne hn
    · rw [hn]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (hρ (lA i))
  obtain ⟨C₁, ρA, hC₁A', hC₁P, hρA, hρA₀, hX⟩ := hTow k κ p hrk (adjoinTuple K₀ T) hRankOneFunctionFieldVal hHasLocalMonomialization hFull hPos N a
    hGa n St.family St.grp t₀ j₀ sd ω hω hωs hωf nt.card ℓA (fun i => ⟨_, _, (hℓA i).1⟩) A' hA' P hP ρ₀
    hρ₀ _ hDmem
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
    have hz' : z = ⟨T (St.var (lA i)), mem_adjoinTuple K₀ T _⟩ := Subtype.ext hz
    subst hz'
    exact (hℓA i).2 P s hP hs f hf
  · intro l
    exact lt_of_le_of_lt (mul_le_mul (min_le_left _ _) hρA₀ (by positivity) (by positivity)) (hρ l)
  · intro l B' _ hc'
    exact FlowStabilizationCorankZero.hasMonomialDenominatorsOver_of_localizationAtCenter_eq (hd.2 l) ((hB l).2.symm.trans hc')
  · intro E hE
    obtain ⟨X, hX1, hX2, hX3, hXD, hXe, hXs, hXg, -⟩ := hX E hE
    obtain ⟨Y, hY⟩ := hPushed k κ p hrk K₀ j T hEF hInd hHasLocalMonomializationBase hRankOneFunctionFieldVal hFull N a hGa n St.family St.tori
      nt.card ℓA X hXe hXg M hMtr
    exact ⟨X, Y, hX1, hX2, hX3, hXs,
      fun i => hXD _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩), hY⟩

end
end PushedInductionDatum
end Desingularization.SemistableReduction.FormalFlows

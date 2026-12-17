import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.SharpCenterAlgebra
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.StableSncMonomialIdeal
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras

universe u
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem adjoinSet_fg {A : Subalgebra vk.integer K} (hA : A.FG) {T : Set K} (hT : T.Finite) : (adjoinSet A T).FG := by
  obtain ⟨s, hs, hsA⟩ := Subalgebra.fg_def.1 hA
  refine Subalgebra.fg_def.2 ⟨s ∪ T, hs.union hT, le_antisymm ?_ ?_⟩
  · refine Algebra.adjoin_le (Set.union_subset (fun z hz => ?_) (fun z hz => Algebra.subset_adjoin (Or.inr hz)))
    have : z ∈ A := by rw [← hsA]; exact Algebra.subset_adjoin hz
    exact Algebra.subset_adjoin (Or.inl this)
  · refine Algebra.adjoin_le (Set.union_subset (fun z hz => ?_) (fun z hz => Algebra.subset_adjoin (Or.inr hz)))
    rw [SetLike.mem_coe, ← hsA] at hz
    exact Algebra.adjoin_mono Set.subset_union_left hz

theorem div_mem_of_mem_span_of_le_of_forall_div_mem {R O : Subalgebra vk.integer K} (hR : R ≤ O) {T : Set K} {j : K} (hT : ∀ f ∈ T, f / j ∈ O) {m : K} (hm : m ∈ span R T) : m / j ∈ O := by
  refine Submodule.span_induction (p := fun x _ => x / j ∈ O) hT (by rw [zero_div]; exact zero_mem _) (fun x y _ _ hx hy => by rw [add_div]; exact add_mem hx hy)
    (fun a x _ hx => ?_) hm
  show (a : K) * x / j ∈ O
  rw [mul_div_assoc]
  exact mul_mem (hR a.2) hx

theorem centerOn_le_centerOn_of_le {R' C E : Subalgebra vk.integer K} (hR' : IsLocalSubalgebra R') (h : C ≤ R') (hE : E ≤ centerOn R' C) : centerOn R' E ≤ centerOn R' C :=
  adjoin_le hE (by rintro x ⟨b, hb, hu, rfl⟩; exact ((isUnitIn_centerOn_iff hR' h (hE hb)).2 hu).2.2)

theorem le_centerOn_of_mem_spec {R' C A R : Subalgebra vk.integer K} (hR' : IsLocalSubalgebra R') (h : C ≤ R') (hAC : A ≤ C) (hR : R ∈ spec A) (hRR' : R ≤ R') : R ≤ centerOn R' C := by
  intro x hx
  obtain ⟨a, ha, b, hb, hu, rfl⟩ := (mem_spec_iff.1 hR).2.2 x hx
  exact (mem_centerOn_iff hR' h).2 ⟨a, hAC ha, b, hAC hb, IsUnitIn.mono hRR' hu, rfl⟩
end

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem isCoherentIdeal_initialIdeal [Desingularization.PerfectBaseField kk] (hR : PreimageIntegralClosureGood g) {X : DilatationContext g} {𝒬 : List X.L.FormField} (hX : X.Hypotheses 𝒬) (s d : ℕ) : IsCoherentIdealSheaf X.Y (X.baseIdeal s d) :=
  (hR X.A X.L X.𝔰 X.G X.Y X.ξ X.φ X.K' X.ρ X.F' X.c' _ hX.set hX.res hX.resV
    (stableBoundaryPowMulIntegralClosure kk ⟨X.K', X.A.j, X.F', X.c', hX.pp⟩ X.a s d hX.st)).idl

theorem existsFiniteTypeChart_of_coherent [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hC : ClosureIsGoodIdeal g) (hR : PreimageIntegralClosureGood g) : ExistsFiniteTypeChart g := by
  intro X D P co h M' ν hS
  have hAt := hS.loc
  have hR' := isLocalSubalgebra_point hAt
  obtain ⟨A, hA, hRA, hAY⟩ := hS.hyp.set.op.2 P.R hAt.memY
  obtain ⟨S0, hS0f, -, -, hS0⟩ := isCoherentIdeal_initialIdeal hR hS.hyp P.s P.d A hA hAY
  obtain ⟨S1, hS1f, -, -, hS1⟩ := (hC X.A X.L X.𝔰 X.G X.Y X.ξ X.φ hS.hyp.set).idl A hA hAY
  have h0 : P.baseIdealAt = span P.R S0 := hS0 P.R hRA
  have h1 : P.idealInMaximal = span P.R S1 := hS1 P.R hRA
  set T : Set X.L.FormField := (fun f => f / P.j) '' S0 ∪ (fun f => f / P.j ^ (2 * P.e)) '' S1 ∪ Set.range (fun k => normalizedMonomial D co h (D.q k)) with hT
  have hTf : T.Finite := ((hS0f.image _).union (hS1f.image _)).union (Set.finite_range _)
  have hAR : A ≤ P.R := le_of_mem_spec hRA
  have hRB1 : P.R ≤ P.centerDilatedAlgebra := base_le_chartAlgebra.trans chartAlgebra_le_chartLocalRing
  have hO'B1 : P.blowupChartAlgebra ≤ P.centerDilatedAlgebra := (le_adjoin _ _).trans (le_centerOn _ _)
  have hCX : adjoinSet A T ≤ adjoinSet P.centerDilatedAlgebra (Set.range fun k => normalizedMonomial D co h (D.q k)) := by
    refine adjoin_le ((hAR.trans hRB1).trans (le_adjoin _ _)) ?_
    rintro _ ((⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩) | hx)
    · refine le_adjoin _ _ (hO'B1 (subset_adjoin _ _ ⟨f, ?_, rfl⟩))
      rw [h0]; exact mem_span_of_mem hf
    · refine le_adjoin _ _ (le_centerOn _ _ (subset_adjoin _ _ ⟨f, ?_, rfl⟩))
      rw [h1]; exact mem_span_of_mem hf
    · exact subset_adjoin _ _ hx
  have hCR' : adjoinSet A T ≤ P.R' := hCX.trans hS.adjoinSet_dilatedMonomials_le_blowupPoint
  refine ⟨adjoinSet A T, adjoinSet_fg hA.1 hTf, fun x => ?_, ?_⟩
  · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 x
    exact ⟨a, le_adjoin _ _ ha, b, le_adjoin _ _ hb, hb0, rfl⟩
  have hRle : P.R ≤ centerOn P.R' (adjoinSet A T) := le_centerOn_of_mem_spec hR' hCR' (le_adjoin _ _) hRA hAt.dom.1
  have hO' : P.blowupChartAlgebra ≤ centerOn P.R' (adjoinSet A T) := by
    refine adjoin_le hRle ?_
    rintro _ ⟨f, hf, rfl⟩
    rw [h0] at hf
    exact div_mem_of_mem_span_of_le_of_forall_div_mem hRle (fun s hs => le_centerOn _ _ (subset_adjoin _ _ (Or.inl (Or.inl ⟨s, hs, rfl⟩)))) hf
  have hC1 : P.adjoinIdealQuotient ≤ centerOn P.R' (adjoinSet A T) := by
    refine adjoin_le hO' ?_
    rintro _ ⟨f, hf, rfl⟩
    rw [h1] at hf
    exact div_mem_of_mem_span_of_le_of_forall_div_mem hRle (fun s hs => le_centerOn _ _ (subset_adjoin _ _ (Or.inl (Or.inr ⟨s, hs, rfl⟩)))) hf
  have hB1 : P.centerDilatedAlgebra ≤ centerOn P.R' (adjoinSet A T) := centerOn_le_centerOn_of_le hR' hCR' hC1
  have hX2 : adjoinSet P.centerDilatedAlgebra (Set.range fun k => normalizedMonomial D co h (D.q k)) ≤ centerOn P.R' (adjoinSet A T) :=
    adjoin_le hB1 fun x hx => le_centerOn _ _ (subset_adjoin _ _ (Or.inr hx))
  have hEq : sharpCenterAlgebra D co h = centerOn P.R' (adjoinSet A T) := le_antisymm (centerOn_le_centerOn_of_le hR' hCR' hX2) (centerOn_mono _ hCX)
  rw [hEq]
  exact centerOn_mem_spec hR' hCR'

end Desingularization.SemistableReduction.LevelIdeals.Dilatation

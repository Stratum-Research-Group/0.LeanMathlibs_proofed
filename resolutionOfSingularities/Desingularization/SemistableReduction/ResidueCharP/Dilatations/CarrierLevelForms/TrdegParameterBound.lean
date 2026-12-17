import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.TrdegDerivationBounds
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.EtalenessOverLogCoordinates
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.LogChartUnitExponents
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem trdeg_le_numFreeParameters_add_numResidueLifts {K : Type u} [Field K] [Algebra g.Eb K] {K' : Type u} [Field K'] [Algebra kk K'] [Algebra.EssFiniteType kk K']
    (hB : SpecLocalizationProperties g.vE) {R₀ Ξ : Subalgebra g.vE.integer K} (hle : R₀ ≤ Ξ) (hspec : Ξ ∈ spec R₀) (hpt : IsPoint R₀)
    (ρo : Ξ →+* K') (hsurj : Function.Surjective ρo)
    (hconst : ∀ c : g.vE.integer, ρo (algebraMap g.vE.integer Ξ c) = algebraMap kk K' (g.ρ c))
    (hnz : ∀ x : Ξ, (x : K) ∈ nonunitsIn Ξ → ρo x = 0)
    {πR : Set K} (c : LogCoordinates R₀ πR) (hm : c.m ≠ 0)
    (hcut : ∀ q ∈ c.monoid, q.1 ≠ 0 → (q.1⁻¹, -q.2) ∉ c.monoid → monomialTerm c.e q ∈ nonunitsIn Ξ) :
    Algebra.trdeg kk K' ≤ ((c.c + c.d : ℕ) : Cardinal.{u}) := by
  classical
  set P := monoidTermAlgebra (vk := g.vE) c.e c.monoid c.y c.W with hPdef
  have hPR : P ≤ R₀ := monoidTermAlgebra_le _ _ _ _ _ (fun q hq => monomialTerm_mem c hq) (freeParameters_mem c) (residueLifts_mem c)
  set G0 : Set K := {f | ∃ q ∈ c.monoid, q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∉ c.monoid ∧ f = monomialTerm c.e q} ∪ Set.range c.y
  have hG0P : G0 ⊆ P := by
    rintro f (⟨a, ha, -, -, rfl⟩ | ⟨i, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ha, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
  have hWP : ∀ i, c.W i ∈ P := fun i => Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  have hUR := formallyUnramified_of_isPoint hB hPR hpt hG0P (nonunitGenerators_subset_nonunitsIn c) c.maxl.subset hWP c.sep
  obtain ⟨p, hpP, -, -, hIsLoc⟩ := hB.atPrime hle hspec
  let _ : Algebra P R₀ := (Subalgebra.inclusion hPR).toRingHom.toAlgebra
  let _ : Algebra R₀ Ξ := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  let _ : Algebra P Ξ := (Subalgebra.inclusion (hPR.trans hle)).toRingHom.toAlgebra
  let _ : Algebra Ξ K' := ρo.toAlgebra
  let _ : Algebra P K' := (ρo.comp (Subalgebra.inclusion (hPR.trans hle)).toRingHom).toAlgebra
  have : IsScalarTower P R₀ Ξ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower P Ξ K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallyUnramified P R₀ := hUR
  have : IsLocalization.AtPrime Ξ p := hIsLoc
  have : Algebra.FormallyUnramified R₀ Ξ := Algebra.FormallyUnramified.of_isLocalization p.primeCompl
  have : Algebra.FormallyUnramified P Ξ := Algebra.FormallyUnramified.comp P R₀ Ξ
  have : Algebra.FormallyUnramified P K' := Algebra.FormallyUnramified.of_surjective (IsScalarTower.toAlgHom P Ξ K') hsurj
  let x : Fin c.c ⊕ Fin c.d → K' := Sum.elim (fun i => ρo ⟨c.y i, hle (freeParameters_mem c i)⟩) (fun i => ρo ⟨c.W i, hle (residueLifts_mem c i)⟩)
  set E := IntermediateField.adjoin kk (Set.range x)
  have hkey : ∀ z ∈ P, ∃ h : z ∈ Ξ, ρo ⟨z, h⟩ ∈ E := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with (⟨q, hq, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · refine ⟨hle (monomialTerm_mem c hq), ?_⟩
        by_cases h0 : q.1 = 0
        · have e : (⟨monomialTerm c.e q, hle (monomialTerm_mem c hq)⟩ : Ξ) = 0 := Subtype.ext (by
            obtain ⟨a, b⟩ := q; simp only at h0; subst h0; exact monomialTerm_zero_fst _ _)
          rw [e, map_zero]; exact E.zero_mem
        by_cases hu : (q.1⁻¹, -q.2) ∈ c.monoid
        · have h2 : q.2 = 0 := c.sharp q hq h0 hu
          obtain ⟨a, b⟩ := q; simp only at h2; subst h2
          have hs := hq ⟨0, Nat.pos_of_ne_zero hm⟩
          simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, Units.val_one, mul_one] at hs
          have e : (⟨monomialTerm c.e (a, 0), hle (monomialTerm_mem c hq)⟩ : Ξ) = algebraMap g.vE.integer Ξ ⟨a, hs⟩ := Subtype.ext (by
            show monomialTerm c.e (a, 0) = _
            rw [monomialTerm_const]; rfl)
          rw [e, hconst]; exact E.algebraMap_mem _
        · rw [hnz _ (hcut q hq h0 hu)]; exact E.zero_mem
      · exact ⟨hle (freeParameters_mem c i), IntermediateField.subset_adjoin _ _ ⟨Sum.inl i, rfl⟩⟩
      · exact ⟨hle (residueLifts_mem c i), IntermediateField.subset_adjoin _ _ ⟨Sum.inr i, rfl⟩⟩
    | algebraMap a =>
      refine ⟨Ξ.algebraMap_mem a, ?_⟩
      rw [show (⟨algebraMap g.vE.integer K a, Ξ.algebraMap_mem a⟩ : Ξ) = algebraMap g.vE.integer Ξ a from rfl, hconst]
      exact E.algebraMap_mem _
    | add a b _ _ h1 h2 =>
      obtain ⟨ha, e1⟩ := h1
      obtain ⟨hb, e2⟩ := h2
      refine ⟨Ξ.add_mem ha hb, ?_⟩
      rw [show (⟨a + b, Ξ.add_mem ha hb⟩ : Ξ) = ⟨a, ha⟩ + ⟨b, hb⟩ from rfl, RingHom.map_add]
      exact E.add_mem e1 e2
    | mul a b _ _ h1 h2 =>
      obtain ⟨ha, e1⟩ := h1
      obtain ⟨hb, e2⟩ := h2
      refine ⟨Ξ.mul_mem ha hb, ?_⟩
      rw [show (⟨a * b, Ξ.mul_mem ha hb⟩ : Ξ) = ⟨a, ha⟩ * ⟨b, hb⟩ from rfl, map_mul]
      exact E.mul_mem e1 e2
  have h := trdeg_le_card_of_formallyUnramified_mem_adjoin (P := P) x (fun z => (hkey z z.2).2)
  rwa [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h

end Desingularization.SemistableReduction.LevelIdeals.LogChartUnitExponents

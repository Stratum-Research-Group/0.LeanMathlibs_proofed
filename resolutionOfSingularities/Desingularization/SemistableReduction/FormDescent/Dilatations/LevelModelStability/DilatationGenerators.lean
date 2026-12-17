import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueGenerator
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.MonomialResidueCoordinates
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.GroundResidueMap
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersOverIntegers
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.LevelPropertiesAtEveryLevel
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation
open Desingularization.SemistableReduction.LevelIdeals.Dilatation
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

section
variable {X : DilatationContext g}

theorem eq_of_liesOver_of_dominates [Desingularization.PerfectBaseField kk] (hNb : NormalizedBlowupAtEveryLevel g) {D : MonomialData X.L} (hX : X.Hypotheses D.monomialList) {P : LocalData X} (hP : P.IsAdapted D.monomialLevelList)
    {R'' : Subalgebra kk X.K'} (hTloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra P.residueImage) (hdom : Desingularization.LogRegularModels.Dominates P.residueImage R'') {R₁ : Subalgebra X.L.valuation.integer X.L.FormField}
    (hB : LiesOverLevelPoint X.Y X.ρ R'' R₁) : R₁ = P.R := by
  have hρ := hX.res
  have hW : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (levelModel X.A X.L X.𝔰) := ((hNb X.L).var hX.set.ok.var hX.set.mod.idl).1
  have hYW := hX.set.op.1
  have hlocS := isLocalSubalgebra_residuePreimage hρ hTloc
  obtain ⟨O, hO, hOS⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers.exists_isValuationSubalgebra_dominates hlocS
  have hlocY : ∀ R ∈ X.Y, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R := fun R hR => by
    obtain ⟨A, -, hA, -⟩ := hX.set.op.2 R hR
    exact (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_iff.1 hA).1
  have hSR : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates (residuePreimage hρ P.residueImage) P.R := by
    refine ⟨fun f hf => ?_, fun f hf => ⟨?_, fun hu => ?_⟩⟩
    · have hfB : f ∈ P.centerDilatedAlgebra := chartAlgebra_le_chartLocalRing (base_le_chartAlgebra hf)
      exact (mem_residuePreimage_iff hρ).2 ⟨_, Algebra.subset_adjoin ⟨⟨f, hP.le (chartLocalRing_le_point hP hfB)⟩, hfB, rfl⟩, lift_residue _⟩
    · have hfB : f ∈ P.centerDilatedAlgebra := chartAlgebra_le_chartLocalRing (base_le_chartAlgebra hf.1)
      exact (mem_residuePreimage_iff hρ).2 ⟨_, Algebra.subset_adjoin ⟨⟨f, hP.le (chartLocalRing_le_point hP hfB)⟩, hfB, rfl⟩, lift_residue _⟩
    · obtain ⟨z, hl, hz⟩ := exists_isLiftOf_isUnitIn_of_isUnitIn_residuePreimage hρ hu
      have hfB : f ∈ P.centerDilatedAlgebra := chartAlgebra_le_chartLocalRing (base_le_chartAlgebra hf.1)
      have h1 := isUnitIn_chartLocalRing_of_lift_isUnitIn hρ hP hfB hl hz
      exact (hP.dom.2 hf).2 (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.mono (chartLocalRing_le_point hP) h1)
  have hSR₁ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates (residuePreimage hρ P.residueImage) R₁ := by
    have hmem : ∀ f ∈ R₁, f ∈ residuePreimage hρ P.residueImage := fun f hf =>
      (mem_residuePreimage_iff hρ).2 ⟨_, hdom.1 (hB.2.2.1 (Algebra.subset_adjoin ⟨⟨f, hB.2.1 hf⟩, hf, rfl⟩)), lift_residue _⟩
    refine ⟨hmem, fun f hf => ⟨hmem f hf.1, fun hu => ?_⟩⟩
    obtain ⟨z, hl, hz⟩ := exists_isLiftOf_isUnitIn_of_isUnitIn_residuePreimage hρ hu
    have hzR : z ∈ imageSubalgebra X.ρ R₁ := (mem_residueImage_iff_exists_lift hρ).2 ⟨f, hf.1, hl⟩
    have hzN : z ∈ Desingularization.LogRegularModels.nonUnits (imageSubalgebra X.ρ R₁) := by
      refine ⟨hzR, fun hzu => ?_⟩
      obtain ⟨b, hb, hbl⟩ := (mem_residueImage_iff_exists_lift hρ).1 hzu.2.2
      have h1 : X.IsLiftOf (1 - f * b) 0 := by
        have := lift_sub lift_one (lift_mul hl hbl)
        rwa [mul_inv_cancel₀ hzu.2.1, sub_self] at this
      rcases hlocY R₁ hB.1 (f * b) (mul_mem hf.1 hb) with h | h
      · exact hf.2 (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.of_mul_left h hf.1 hb)
      · exact ((lift_zero_iff_mem_nonunitsIn hρ).1 h1).2 (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.mono hB.2.1 h)
    exact (hdom.2 (hB.2.2.2 hzN)).2 hz
  exact hW.2 R₁ (hYW hB.1) P.R (hYW hP.memY) O hO (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.dominates_trans hOS hSR₁) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.dominates_trans hOS hSR)
end

theorem dilatationGenerators_of_deltaIdealStable [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hNb : NormalizedBlowupAtEveryLevel g) (hHD : HIdealDivMemBelow g) (hDS : DeltaIdealStable g) : ExistsResidueGenerator g := by
  intro X D hD hX Hf hHf P M₁ co hP hS1 x hx
  have hρ := hX.res
  have hxM : x ∈ monomialsAtPoint X.L X.ξ := hD.monomialList_subset_monomialsAtPoint x hx
  have hx0 : x ≠ 0 := hxM.2.1
  have hRξ : P.R ≤ X.ξ := hP.dom.1.trans hP.le
  set T := P.residueImage with hTdef
  have hT := hS1.T_mem
  have hpt := isPoint_of_mem_normalizedBlowup hX hT
  have hTloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra T := ((Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.subalgebraSpectrumProperties kk).pt hpt).1
  obtain ⟨R'', hR''X, -, -, -, -, -, -, hdom⟩ := hT
  have hR''res := hR''X
  rw [hX.resV.X_eq] at hR''res
  obtain ⟨R₂, hB₂, -⟩ := hR''res
  have hBR : LiesOverLevelPoint X.Y X.ρ R'' P.R := by
    rw [← Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation.eq_of_liesOver_of_dominates hNb hX hP hTloc hdom hB₂]; exact hB₂
  obtain ⟨g₀, hg₀⟩ := (hX.snc _ hS1.T_mem).2
  rw [(Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.idealSheafAxioms kk).pull_at X.F'.var hR''X hTloc hdom] at hg₀
  have hg₀' : Submodule.span T (deltaProdIdeal X.Y X.ρ D.monomialList R'') = Submodule.span T {g₀} := by
    have := congrArg (Submodule.span T) hg₀
    rwa [span_spanIn le_rfl, span_spanIn le_rfl] at this
  have hidl := (hDS X.A X.L X.𝔰 X.G X.Y X.ξ X.φ X.K' X.ρ X.F' X.c' D.monomialList hX.set hX.res hX.resV hD.monomialList_subset_monomialsAtPoint).1.1
  have hopen : Desingularization.LogRegularModels.IsOpenSubspace X.F'.X X.F'.X := ⟨subset_rfl, fun R hR => (Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.normalVarietyProperties kk).pt X.F'.var hR⟩
  obtain ⟨-, -, T₀, -, ⟨f, hfT₀, hf0⟩, hJ⟩ := (Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.idealSheafAxioms kk).at_pt hopen hidl hR''X
  have hg0 : g₀ ≠ 0 := by
    rintro rfl
    have hfmem : f ∈ Submodule.span T (deltaProdIdeal X.Y X.ρ D.monomialList R'') := by
      apply Submodule.subset_span; rw [hJ]; exact Submodule.subset_span hfT₀
    rw [hg₀', Submodule.span_singleton_eq_bot.2 rfl] at hfmem
    exact hf0 ((Submodule.mem_bot _).1 hfmem)
  obtain ⟨c, hc0, hc⟩ := exists_span_eq_singleton_of_span_foldr_mulIdeal hdom.1 hTloc (deltaInvProdIdeal X.Y X.ρ) D.monomialList g₀ hg0 hg₀' x hx
  set Δ := deltaGenerators X.Y X.ρ x R'' with hΔ
  have hinv : Submodule.span T (deltaInvProdIdeal X.Y X.ρ x R'') =
      Submodule.span T Δ * Submodule.span T {z | ∀ δ' ∈ Δ, z * δ' ∈ R''} := by
    rw [deltaInvProdIdeal, Desingularization.SemistableReduction.SingularLocusIdeals.mulInvIdeal, span_spanIn hdom.1, Submodule.span_mul_span]
    congr 1
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_mul]
    constructor
    · rintro ⟨δ, hδ, z, hz, rfl⟩; exact ⟨δ, hδ, z, hz, mul_comm _ _⟩
    · rintro ⟨δ, hδ, z, hz, rfl⟩; exact ⟨δ, hδ, z, hz, mul_comm _ _⟩
  rw [hinv] at hc
  obtain ⟨c', hc'0, hc'⟩ := (Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.subalgebraSpectrumProperties kk).princ_factor hTloc hc0 hc
  set Γ : Set X.K' := {w | ∃ h, h ∈ Hf ∧ h ∈ monomialMultipleIdeal X.L X.ξ x P.R ∧ X.IsLiftOf (h / x) w} with hΓ
  have hA0 : ∀ H ∈ Submodule.span P.R (Hf ∩ monomialMultipleIdeal X.L X.ξ x P.R), ∃ w, X.IsLiftOf (H / x) w ∧ w ∈ Submodule.span T Γ := by
    intro H hH'
    induction hH' using Submodule.span_induction with
    | mem h hh =>
      have hm := hHD X.A X.L X.𝔰 X.G X.Y X.ξ X.φ hX.set x hxM P.R hP.memY hRξ h hh.2
      exact ⟨_, lift_residue hm, Submodule.subset_span ⟨h, hh.1, hh.2, lift_residue hm⟩⟩
    | zero =>
      refine ⟨0, ?_, Submodule.zero_mem _⟩
      rw [zero_div]; exact (lift_zero_iff_mem_nonunitsIn hρ).2 ⟨zero_mem _, fun hu => hu.2.1 rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨wa, hla, hwa⟩ := ha
      obtain ⟨wb, hlb, hwb⟩ := hb
      exact ⟨wa + wb, by rw [add_div]; exact lift_add hla hlb, Submodule.add_mem _ hwa hwb⟩
    | smul r a _ ha =>
      obtain ⟨wa, hla, hwa⟩ := ha
      have hrB : (r : X.L.FormField) ∈ P.centerDilatedAlgebra := chartAlgebra_le_chartLocalRing (base_le_chartAlgebra r.2)
      have hrl := lift_residue (hRξ r.2)
      have hrT : X.ρ ⟨(r : X.L.FormField), hRξ r.2⟩ ∈ T := Algebra.subset_adjoin ⟨_, hrB, rfl⟩
      refine ⟨X.ρ ⟨(r : X.L.FormField), hRξ r.2⟩ * wa, ?_, Submodule.smul_mem _ (⟨_, hrT⟩ : T) hwa⟩
      have : (r • a : X.L.FormField) / x = (r : X.L.FormField) * (a / x) := by
        rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
      rw [this]; exact lift_mul hrl hla
  have hA : ∀ H ∈ monomialMultipleIdeal X.L X.ξ x P.R, ∃ w, X.IsLiftOf (H / x) w ∧ w ∈ Submodule.span T Γ := by
    intro H hH
    have hH' : H ∈ (Submodule.span P.R (Hf ∩ monomialMultipleIdeal X.L X.ξ x P.R) : Set X.L.FormField) := by
      have e := hHf.2 x hx P.R hP.memY
      rw [e] at hH; exact hH
    exact hA0 H hH'
  have hΓΔ : Submodule.span T Γ = Submodule.span T Δ := by
    refine le_antisymm (Submodule.span_mono fun w hw => by obtain ⟨h, -, hh, hl⟩ := hw; exact ⟨P.R, hBR, h, hh, hl.1, hl.2⟩) (Submodule.span_le.2 ?_)
    rintro z ⟨R₁, hB₁, H, hH, hm, rfl⟩
    have e := Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation.eq_of_liesOver_of_dominates hNb hX hP hTloc hdom hB₁
    subst e
    obtain ⟨w, hl, hw⟩ := hA H hH
    rw [lift_unique (lift_residue hm) hl]; exact hw
  rw [← hΓΔ] at hc'
  obtain ⟨t, ⟨h, hhf, hh, hlt⟩, ht0, ht⟩ := (Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.subalgebraSpectrumProperties kk).gen_of_princ (T := Γ) hTloc hc'0 (congrArg (fun N : Submodule T X.K' => (N : Set X.K')) hc')
  refine ⟨h, ⟨hhf, hh, isUnitIn_of_lift_ne_zero hρ hlt ht0, fun H hH => ?_⟩⟩
  obtain ⟨w, hl, hw⟩ := hA H hH
  have hw' : w ∈ Submodule.span T {t} := by
    have : w ∈ Desingularization.LogRegularModels.spanIn T Γ := hw
    rw [ht] at this; exact this
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 hw'
  have hs' : (s : X.K') * t = w := by rw [← hs]; rfl
  refine ⟨s, s.2, ?_⟩
  have := lift_div hρ hl hlt ht0
  rwa [div_div_div_cancel_right₀ hx0, ← hs', mul_div_cancel_right₀ _ ht0] at this

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation

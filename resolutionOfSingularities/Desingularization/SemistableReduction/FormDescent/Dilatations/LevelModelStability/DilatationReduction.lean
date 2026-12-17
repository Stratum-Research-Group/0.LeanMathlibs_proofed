import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.GoodIdealReduction
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.DilatationSumIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.NormalizationAndDomination
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.MonomialIdealGenerators
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.LevelPropertiesAtEveryLevel
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation
open Desingularization.SemistableReduction.LevelIdeals.Dilatation

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem dilatationReduction_of_monomialIdealsCoherentStable [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hB : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hV : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation)
    (hI : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties L.valuation) (hN : NormalizedBlowupAtEveryLevel g) (hO : IsGoodIdealClosedUnderOps g) (hC : ClosureIsGoodIdeal g) (hH : MonomialIdealsCoherentStable g)
    (hR : PreimageIntegralClosureGood g) (hAu : StableBoundaryPowMulIntegralClosure kk) : ExistsLocalDataAtBlowupPoint g := by
  intro X D hD hX s d e R' hR' hle
  have hR'mem := hR'
  have hY : IsSeparatedVariety X.Y := _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation.isSeparatedVariety_of_verticalSetting hV hN hX.set
  have ptLoc : ∀ S ∈ X.Y, IsLocalSubalgebra S := by
    intro S hS
    obtain ⟨⟨c, -, -, -, hc⟩, -⟩ := hY
    rw [hc] at hS
    obtain ⟨A, -, hSA⟩ := Set.mem_iUnion₂.1 hS
    exact (mem_spec_iff.1 hSA).1
  have hlocξ := ptLoc _ hX.set.memY
  have hJ0 : IsGoodIdeal X.A X.L X.Y (X.baseIdeal s d) :=
    hR X.A X.L X.𝔰 X.G X.Y X.ξ X.φ X.K' X.ρ X.F' X.c' _ hX.set hX.res hX.resV (hAu ⟨X.K', X.A.j, X.F', X.c', hX.pp⟩ X.a s d hX.st)
  have hIc := hC X.A X.L X.𝔰 X.G X.Y X.ξ X.φ hX.set
  have hnu : ∀ x ∈ D.monomialLevelList, ¬ IsUnitIn X.ξ x.1 ∧ x.1 ∈ monomialsAtPoint X.L X.ξ := by
    intro x hx
    obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    exact ⟨fun hu => hD.ne k (hD.inj _ hu), hD.mono _ (hD.mem k)⟩
  have hhs : ∀ h ∈ D.monomialLevelList.map (fun x => (monomialMultipleIdeal X.L X.ξ x.1, x.2)), IsGoodIdeal X.A X.L X.Y h.1 := by
    intro h hh
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hh
    obtain ⟨a1, a2, a3, -, -⟩ := hH X.A X.L X.𝔰 X.G X.Y X.ξ X.φ hX.set x.1 (hnu x hx).2
    exact ⟨a1, a2, a3⟩
  have hJ : IsGoodIdeal X.A X.L X.Y (X.dilatationIdeal D.monomialLevelList s d e) := goodIdeal_dilatationIdeal_of_goodIdeal hO hX.set.ok hX.set.mod hX.set.op hJ0 hIc e _ hhs
  obtain ⟨R, hRY, j', hj'J, hj'0, _, rfl, hR'sp, hdom⟩ := hR'
  have hloc : IsLocalSubalgebra R' := (mem_spec_iff.1 hR'sp).1
  have hRR' : R ≤ R' := hdom.1
  have hRξ : R ≤ X.ξ := hRR'.trans hle
  have hJ0R : X.baseIdeal s d R ⊆ R := fun f hf => hf.1
  have hprinc : Submodule.span R' (X.dilatationIdeal D.monomialLevelList s d e R) = Submodule.span R' {j'} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro f hf
      have hq : f / j' ∈ R' := LocalSubalgebras.le_of_mem_spec hR'sp (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      exact ⟨⟨_, hq⟩, by change f / j' * j' = f; field_simp⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]; exact Submodule.subset_span hj'J
  set Lc := 4 * e * ((D.monomialLevelList.map fun x => (monomialMultipleIdeal X.L X.ξ x.1, x.2)).map Prod.snd).foldr max 0 with hLc
  set J2 := dilatationSumIdeal (X.baseIdeal s d) (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal X.ξ) e Lc (D.monomialLevelList.map fun x => (monomialMultipleIdeal X.L X.ξ x.1, x.2)) with hJ2def
  have hfac : Submodule.span R' (X.dilatationIdeal D.monomialLevelList s d e R) = Submodule.span R' (X.baseIdeal s d R) * Submodule.span R' (J2 R) := by
    have e1 : X.dilatationIdeal D.monomialLevelList s d e R = span R {f | ∃ a ∈ X.baseIdeal s d R, ∃ b ∈ J2 R, f = a * b} := rfl
    rw [e1, span, span_span_of_le hRR', Submodule.span_mul_span]
    congr 1
    ext f
    exact ⟨fun ⟨a, ha, b, hb, h⟩ => ⟨a, ha, b, hb, h.symm⟩, fun ⟨a, ha, b, hb, h⟩ => ⟨a, ha, b, hb, h.symm⟩⟩
  have hB' := hB X.L.toDiscreteSubfieldOver
  obtain ⟨a0, ha0, e0⟩ := hB'.princ_factor hloc hj'0 (hfac.symm.trans hprinc)
  obtain ⟨j, hjJ0, hj0, ej⟩ := hB'.gen_of_princ hloc ha0 (congrArg (fun N : Submodule R' X.L.FormField => (N : Set X.L.FormField)) e0)
  have hj : Submodule.span R' (X.baseIdeal s d R) = Submodule.span R' {j} := SetLike.coe_injective ej
  have hfac' : Submodule.span R' (J2 R) * Submodule.span R' (X.baseIdeal s d R) = Submodule.span R' {j'} := by
    rw [mul_comm, ← hfac, hprinc]
  obtain ⟨b0, hb0, e0'⟩ := hB'.princ_factor hloc hj'0 hfac'
  obtain ⟨j2, hj2J, -, ej2⟩ := hB'.gen_of_princ hloc hb0 (congrArg (fun N : Submodule R' X.L.FormField => (N : Set X.L.FormField)) e0')
  have hj2 : Submodule.span R' (J2 R) = Submodule.span R' {j2} := SetLike.coe_injective ej2
  have hdivj : ∀ f ∈ X.baseIdeal s d R, f / j ∈ R' := by
    intro f hf
    have : f ∈ Submodule.span R' {j} := hj ▸ Submodule.subset_span hf
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 this
    have e2 : c • j / j = c := by change (c : X.L.FormField) * j / j = c; field_simp
    rw [e2]; exact c.2
  have ju : IsUnitIn X.ξ j := by
    have h1ξ : (1 : X.L.FormField) ∈ X.baseIdeal s d X.ξ := one_mem_baseIdeal_of_one_mem_exceptionalIdeal hX s d hX.set.unit
    rw [(hI X.L.toDiscreteSubfieldOver).gen hY hJ0.idl hRY hX.set.memY hRξ] at h1ξ
    by_cases hall : ∃ f ∈ X.baseIdeal s d R, IsUnitIn X.ξ f
    · obtain ⟨f, hf, hfu⟩ := hall
      have hc := hdivj f hf
      have e3 : f = j * (f / j) := by field_simp
      rw [e3] at hfu
      exact IsUnitIn.of_mul_left hfu (hRξ (hJ0R hjJ0)) (hle hc)
    · push_neg at hall
      have hsub : X.baseIdeal s d R ⊆ nonunitsIn X.ξ := fun f hf => ⟨hRξ (hJ0R hf), hall f hf⟩
      have h1 : (1 : X.L.FormField) ∈ nonunitsIn X.ξ := by
        rw [← span_nonunitsIn hlocξ]; exact Submodule.span_mono hsub h1ξ
      exact (h1.2 ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩).elim
  have hmax : ∀ x ∈ D.monomialLevelList, x.2 ≤ ((D.monomialLevelList.map fun x => (monomialMultipleIdeal X.L X.ξ x.1, x.2)).map Prod.snd).foldr max 0 := by
    intro x hx
    apply le_foldr_max_of_mem
    rw [List.map_map]
    exact List.mem_map.2 ⟨x, hx, rfl⟩
  have h2e : 2 * e ≤ Lc := by
    have hl := numGenerators_pos hD hX.set.str.1
    have hk : (D.generatorMonomial ⟨0, hl⟩, D.generatorLevel ⟨0, hl⟩) ∈ D.monomialLevelList := (List.mem_ofFn' _ _).2 ⟨⟨0, hl⟩, rfl⟩
    have h1 : 1 ≤ D.generatorLevel ⟨0, hl⟩ := by
      have := hD.pos ⟨0, hl⟩
      unfold MonomialData.generatorLevel; omega
    have := (h1.trans (hmax _ hk))
    rw [hLc]
    calc 2 * e ≤ 4 * e * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ this
  have hjLc : j ^ Lc ∈ J2 R := idealPow_subset_dilatationSumIdeal _ _ _ _ _ _ (by
    have := Submodule.pow_mem_pow (Submodule.span R (X.baseIdeal s d R)) (Submodule.subset_span hjJ0) Lc
    exact this)
  have hclNU : ∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal X.ξ R, f ∈ nonunitsIn X.ξ := fun f hf => hf.2 hRξ
  have hN'sub : J2 R ⊆ (Submodule.span R' (insert (j ^ Lc) (nonunitsIn X.ξ)) : Set X.L.FormField) := by
    have hZ : ∀ T ⊆ (Submodule.span R' (insert (j ^ Lc) (nonunitsIn X.ξ)) : Set X.L.FormField),
        span R T ⊆ (Submodule.span R' (insert (j ^ Lc) (nonunitsIn X.ξ)) : Set X.L.FormField) :=
      fun T hT => (span_subset_span_of_le hRR' T).trans (Submodule.span_le.2 hT)
    apply dilatationSumIdeal_subset_of_generators_subset _ _ e Lc R _ hZ
    · intro h hh
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hh
      apply hZ
      rintro f ⟨a, ha, b, hb, rfl⟩
      have hacl := (hH X.A X.L X.𝔰 X.G X.Y X.ξ X.φ hX.set x.1 (hnu x hx).2).2.2.2.2 (hnu x hx).1 R hRY ha
      exact Submodule.subset_span (Or.inr (mul_mem_nonunits hlocξ (hclNU a hacl) (hRξ (mem_of_mem_span_pow_of_subset hJ0R _ hb))))
    · apply hZ
      rintro f ⟨a, ha, b, hb, rfl⟩
      rw [mul_comm]
      exact Submodule.subset_span (Or.inr (mul_mem_nonunits hlocξ (hclNU b hb) (hRξ (mem_of_mem_span_pow_of_subset hJ0R _ ha))))
    · intro f hf
      have h1 := mem_span_pow_of_le hRR' _ Lc hf
      rw [hj, Submodule.span_pow, Set.singleton_pow] at h1
      exact Submodule.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) h1
  have hJ2 : ∀ y ∈ J2 R, y / j ^ Lc ∈ R' := by
    obtain ⟨a, z, hz, ez⟩ := Submodule.mem_span_insert.1 (hN'sub hj2J)
    have hzN : z ∈ nonunitsIn X.ξ := by
      rw [← span_nonunitsIn hlocξ]; exact span_subset_span_of_le hle _ hz
    have : j ^ Lc ∈ Submodule.span R' {j2} := hj2 ▸ Submodule.subset_span hjLc
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 this
    change (r : X.L.FormField) * j2 = j ^ Lc at hr
    change j2 = (a : X.L.FormField) * j ^ Lc + z at ez
    have hjLcU : IsUnitIn X.ξ (j ^ Lc) := ⟨pow_mem ju.1 _, pow_ne_zero _ ju.2.1, by rw [← inv_pow]; exact pow_mem ju.2.2 _⟩
    have hra : IsUnitIn R' ((r : X.L.FormField) * a) := by
      rcases hloc _ (sub_mem (one_mem _) (mul_mem r.2 a.2)) with hu | hu
      · exfalso
        have ez' : z = j2 - (a : X.L.FormField) * j ^ Lc := by rw [ez]; ring
        have e4 : (1 - (r : X.L.FormField) * a) * j ^ Lc = r * z := by rw [ez', mul_sub, hr]; ring
        have h5 : IsUnitIn X.ξ ((1 - (r : X.L.FormField) * a) * j ^ Lc) := IsUnitIn.mul (IsUnitIn.mono hle hu) hjLcU
        rw [e4] at h5
        exact (mul_mem_nonunits hlocξ hzN (hle r.2)).2 (by rw [mul_comm]; exact h5)
      · simpa using hu
    have hru : IsUnitIn R' (r : X.L.FormField) := IsUnitIn.of_mul_left hra r.2 a.2
    intro y hy
    have : y ∈ Submodule.span R' {j2} := hj2 ▸ Submodule.subset_span hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 this
    have hj2ne : j2 ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at hr; exact pow_ne_zero _ hj0 hr.symm
    have e5 : c • j2 / j ^ Lc = (c : X.L.FormField) * (r : X.L.FormField)⁻¹ := by
      change (c : X.L.FormField) * j2 / j ^ Lc = _
      rw [← hr]; field_simp
    rw [e5]; exact mul_mem c.2 hru.2.2
  let P : LocalData X := ⟨s, d, e, R, R', j⟩
  have hO'R' : P.blowupChartAlgebra ≤ R' := adjoin_le hRR' (by rintro _ ⟨f, hf, rfl⟩; exact hdivj f hf)
  have hIjR' : P.idealQuotient ⊆ R' := by
    rintro _ ⟨i, hi, rfl⟩
    have hm : j ^ (Lc - 2 * e) * i ∈ J2 R := idealPow_mul_subset_dilatationSumIdeal _ _ _ _ _ _ (Submodule.subset_span
      ⟨j ^ (Lc - 2 * e), Submodule.pow_mem_pow _ (Submodule.subset_span hjJ0) _, i, hi, rfl⟩)
    have := hJ2 _ hm
    rwa [mul_comm, mul_pow_sub_div_pow hj0 h2e] at this
  have hGens : ∀ y ∈ {y | ∃ x ∈ D.monomialLevelList, ∃ f ∈ monomialMultipleIdeal X.L X.ξ x.1 R, y = f / j ^ (4 * e * x.2)}, y ∈ R' := by
    rintro _ ⟨x, hx, f, hf, rfl⟩
    have hle4 : 4 * e * x.2 ≤ Lc := Nat.mul_le_mul_left _ (hmax x hx)
    have hm : f * j ^ (Lc - 4 * e * x.2) ∈ J2 R :=
      listIdeal_mul_idealPow_subset_dilatationSumIdeal _ _ _ _ _ _ (monomialMultipleIdeal X.L X.ξ x.1, x.2) (List.mem_map.2 ⟨x, hx, rfl⟩)
        (Submodule.subset_span ⟨f, hf, j ^ (Lc - 4 * e * x.2), Submodule.pow_mem_pow _ (Submodule.subset_span hjJ0) _, rfl⟩)
    have := hJ2 _ hm
    rwa [mul_pow_sub_div_pow hj0 hle4] at this
  have hB0R' : P.dilatedAlgebra D.monomialLevelList ≤ R' := adjoin_le (adjoin_le hO'R' hIjR') hGens
  have hRB0 : R ≤ P.dilatedAlgebra D.monomialLevelList := (le_adjoin _ _).trans ((le_adjoin _ _).trans (le_adjoin _ _))
  have hO'B0 : P.blowupChartAlgebra ≤ P.dilatedAlgebra D.monomialLevelList := (le_adjoin _ _).trans (le_adjoin _ _)
  have hdivO' : ∀ f ∈ X.baseIdeal s d R, f / j ∈ P.blowupChartAlgebra := fun f hf => subset_adjoin _ _ ⟨f, hf, rfl⟩
  have hJ2B0 : ∀ y ∈ J2 R, y / j ^ Lc ∈ P.dilatedAlgebra D.monomialLevelList := by
    have hZ : ∀ T ⊆ {y | y / j ^ Lc ∈ P.dilatedAlgebra D.monomialLevelList}, span R T ⊆ {y | y / j ^ Lc ∈ P.dilatedAlgebra D.monomialLevelList} :=
      fun T hT y hy => div_mem_of_mem_span_of_forall_div_mem hRB0 hT hy
    apply dilatationSumIdeal_subset_of_generators_subset _ _ e Lc R _ hZ
    · intro h hh
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hh
      apply hZ
      rintro _ ⟨a, ha, c, hc, rfl⟩
      have hle4 : 4 * e * x.2 ≤ Lc := Nat.mul_le_mul_left _ (hmax x hx)
      have e6 : a * c / j ^ Lc = a / j ^ (4 * e * x.2) * (c / j ^ (Lc - 4 * e * x.2)) := by
        rw [div_mul_div_comm, ← pow_add, Nat.add_sub_cancel' hle4]
      show a * c / j ^ Lc ∈ P.dilatedAlgebra D.monomialLevelList
      rw [e6]
      exact mul_mem (subset_adjoin _ _ ⟨x, hx, a, ha, rfl⟩) (hO'B0 (div_pow_mem_of_mem_span_pow (le_adjoin _ _) hdivO' _ hc))
    · apply hZ
      rintro _ ⟨c, hc, i, hi, rfl⟩
      have e7 : c * i / j ^ Lc = c / j ^ (Lc - 2 * e) * (i / j ^ (2 * e)) := by
        rw [div_mul_div_comm, ← pow_add, Nat.sub_add_cancel h2e]
      show c * i / j ^ Lc ∈ P.dilatedAlgebra D.monomialLevelList
      rw [e7]
      exact mul_mem (hO'B0 (div_pow_mem_of_mem_span_pow (le_adjoin _ _) hdivO' _ hc)) ((le_adjoin _ _) (subset_adjoin _ _ ⟨i, hi, rfl⟩))
    · intro c hc
      exact hO'B0 (div_pow_mem_of_mem_span_pow (le_adjoin _ _) hdivO' _ hc)
  have hJB0 : ∀ y ∈ X.dilatationIdeal D.monomialLevelList s d e R, y / j ^ (Lc + 1) ∈ P.dilatedAlgebra D.monomialLevelList := by
    intro y hy
    refine div_mem_of_mem_span_of_forall_div_mem hRB0 ?_ hy
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have e8 : a * b / j ^ (Lc + 1) = a / j * (b / j ^ Lc) := by rw [div_mul_div_comm, pow_succ']
    rw [e8]; exact mul_mem (hO'B0 (hdivO' a ha)) (hJ2B0 b hb)
  have hjJ : j ^ (Lc + 1) ∈ X.dilatationIdeal D.monomialLevelList s d e R := Submodule.subset_span ⟨j, hjJ0, j ^ Lc, hjLc, by rw [pow_succ']⟩
  have hR'n : IsNormal R' := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.isNormal_of_mem_spec (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.isNormal_normalization hB' _) hR'sp
  have hBn : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (P.dilatedAlgebra D.monomialLevelList) ≤ R' := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.normalization_le hB' hB0R' hR'n
  have hR''sp := centerOn_mem_spec hloc hBn
  have hR''loc := isLocalSubalgebra_centerOn hloc hBn
  have hR''dom := dominates_centerOn hloc hBn
  have hR''n : IsNormal (centerOn R' (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (P.dilatedAlgebra D.monomialLevelList))) :=
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.isNormal_of_mem_spec (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.isNormal_normalization hB' _) hR''sp
  have hB0R'' : P.dilatedAlgebra D.monomialLevelList ≤ centerOn R' (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (P.dilatedAlgebra D.monomialLevelList)) :=
    (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.le_normalization _).trans (le_centerOn _ _)
  have hdomR : Dominates (centerOn R' (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (P.dilatedAlgebra D.monomialLevelList))) R :=
    ⟨hRB0.trans hB0R'', fun x hx => ⟨hRB0.trans hB0R'' hx.1, fun hu => (hdom.2 hx).2 (IsUnitIn.mono hR''dom.1 hu)⟩⟩
  have hprinc'' : span (centerOn R' (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (P.dilatedAlgebra D.monomialLevelList))) (X.dilatationIdeal D.monomialLevelList s d e R) =
      span (centerOn R' (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (P.dilatedAlgebra D.monomialLevelList))) {j ^ (Lc + 1)} := by
    unfold span
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      intro f hf
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      refine ⟨⟨_, hB0R'' (hJB0 f hf)⟩, ?_⟩
      change f / j ^ (Lc + 1) * j ^ (Lc + 1) = f
      field_simp
    · rw [Submodule.span_le, Set.singleton_subset_iff]; exact Submodule.subset_span hjJ
  obtain ⟨R₃, hR₃, hd₃⟩ := (hN X.L).up hY hJ.idl hRY hR''loc hR''n hdomR ⟨_, hprinc''⟩
  have hnbl := ((hN X.L).var hY hJ.idl).1
  have e9 : R₃ = R' := (hV X.L.toDiscreteSubfieldOver).dom_eq hnbl hR₃ hR'mem hloc (dominates_trans hR''dom hd₃) (dominates_refl R')
  have e10 : centerOn R' (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization (P.dilatedAlgebra D.monomialLevelList)) = R' := le_antisymm (centerOn_le hBn) (e9 ▸ hd₃.1)
  exact ⟨R, j, ⟨hRY, hle, hdom, hjJ0, ju, e10 ▸ hR''sp⟩⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation

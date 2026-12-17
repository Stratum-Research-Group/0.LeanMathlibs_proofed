import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.GoodIdealReduction
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.UniformizerPowers

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem isGoodIdeal_dilatationIdeal [Desingularization.PerfectBaseField kk] (hO : IsGoodIdealClosedUnderOps g) (hC : ClosureIsGoodIdeal g) (hH : MonomialIdealsCoherentStable g) (hR : PreimageIntegralClosureGood g) (hAu : StableBoundaryPowMulIntegralClosure kk) {X : DilatationContext g} {D : MonomialData X.L}
    (hD : D.IsAdmissible X.ξ) (hX : X.Hypotheses D.monomialList) (s d e : ℕ) : IsGoodIdeal X.A X.L X.Y (X.dilatationIdeal D.monomialLevelList s d e) := by
  have hJ0 : IsGoodIdeal X.A X.L X.Y (X.baseIdeal s d) :=
    hR X.A X.L X.𝔰 X.G X.Y X.ξ X.φ X.K' X.ρ X.F' X.c' _ hX.set hX.res hX.resV (hAu ⟨X.K', X.A.j, X.F', X.c', hX.pp⟩ X.a s d hX.st)
  have hIc := hC X.A X.L X.𝔰 X.G X.Y X.ξ X.φ hX.set
  have hhs : ∀ h ∈ D.monomialLevelList.map (fun x => (monomialMultipleIdeal X.L X.ξ x.1, x.2)), IsGoodIdeal X.A X.L X.Y h.1 := by
    intro h hh
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hh
    obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    obtain ⟨a1, a2, a3, -, -⟩ := hH X.A X.L X.𝔰 X.G X.Y X.ξ X.φ hX.set (D.generatorMonomial k) (hD.mono _ (hD.mem k))
    exact ⟨a1, a2, a3⟩
  exact goodIdeal_dilatationIdeal_of_goodIdeal hO hX.set.ok hX.set.mod hX.set.op hJ0 hIc e _ hhs

theorem dilatedAlgebra_eq_adjoin_div_pow {X : DilatationContext g} {D : MonomialData X.L} (hD : D.IsAdmissible X.ξ) (hv : IsInClosedFiber X.L X.ξ) {P : LocalData X} (hjJ0 : P.j ∈ P.baseIdealAt) (hj0 : P.j ≠ 0) :
    ∃ N : ℕ, P.j ^ N ∈ X.dilatationIdeal D.monomialLevelList P.s P.d P.e P.R ∧
      P.dilatedAlgebra D.monomialLevelList = Algebra.adjoin X.L.valuation.integer ((P.R : Set X.L.FormField) ∪ (fun f => f / P.j ^ N) '' X.dilatationIdeal D.monomialLevelList P.s P.d P.e P.R) := by
  obtain ⟨s, d, e, R, R', j⟩ := P
  change j ∈ X.baseIdeal s d R at hjJ0
  change j ≠ 0 at hj0
  let P : LocalData X := ⟨s, d, e, R, R', j⟩
  set Lc := 4 * e * ((D.monomialLevelList.map fun x => (monomialMultipleIdeal X.L X.ξ x.1, x.2)).map Prod.snd).foldr max 0 with hLc
  set J2 := dilatationSumIdeal (X.baseIdeal s d) (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal X.ξ) e Lc (D.monomialLevelList.map fun x => (monomialMultipleIdeal X.L X.ξ x.1, x.2)) with hJ2def
  have hmax : ∀ x ∈ D.monomialLevelList, x.2 ≤ ((D.monomialLevelList.map fun x => (monomialMultipleIdeal X.L X.ξ x.1, x.2)).map Prod.snd).foldr max 0 := by
    intro x hx
    apply le_foldr_max_of_mem
    rw [List.map_map]
    exact List.mem_map.2 ⟨x, hx, rfl⟩
  have h2e : 2 * e ≤ Lc := by
    have hl := numGenerators_pos hD hv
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
  refine ⟨Lc + 1, hjJ, ?_⟩
  set Z := Algebra.adjoin X.L.valuation.integer ((R : Set X.L.FormField) ∪ (fun f => f / j ^ (Lc + 1)) '' X.dilatationIdeal D.monomialLevelList s d e R) with hZdef
  have hRZ : R ≤ Z := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hJ2Z : ∀ y ∈ J2 R, y / j ^ Lc ∈ Z := by
    intro y hy
    have hm : j * y ∈ X.dilatationIdeal D.monomialLevelList s d e R := Submodule.subset_span ⟨j, hjJ0, y, hy, rfl⟩
    have e1 : y / j ^ Lc = j * y / j ^ (Lc + 1) := by rw [pow_succ', mul_div_mul_left _ _ hj0]
    rw [e1]
    exact Algebra.subset_adjoin (Or.inr ⟨_, hm, rfl⟩)
  show P.dilatedAlgebra D.monomialLevelList = Z
  apply le_antisymm
  · refine adjoin_le (adjoin_le (adjoin_le hRZ ?_) ?_) ?_
    · rintro _ ⟨f, hf, rfl⟩
      have hm : f * j ^ Lc ∈ X.dilatationIdeal D.monomialLevelList s d e R := Submodule.subset_span ⟨f, hf, j ^ Lc, hjLc, rfl⟩
      have e1 : f / j = f * j ^ Lc / j ^ (Lc + 1) := by rw [pow_succ', mul_div_mul_right _ _ (pow_ne_zero _ hj0)]
      show f / j ∈ Z
      rw [e1]
      exact Algebra.subset_adjoin (Or.inr ⟨_, hm, rfl⟩)
    · rintro _ ⟨i, hi, rfl⟩
      have hm : j ^ (Lc - 2 * e) * i ∈ J2 R := idealPow_mul_subset_dilatationSumIdeal _ _ _ _ _ _ (Submodule.subset_span
        ⟨j ^ (Lc - 2 * e), Submodule.pow_mem_pow _ (Submodule.subset_span hjJ0) _, i, hi, rfl⟩)
      have := hJ2Z _ hm
      rwa [mul_comm, mul_pow_sub_div_pow hj0 h2e] at this
    · rintro _ ⟨x, hx, f, hf, rfl⟩
      have hle4 : 4 * e * x.2 ≤ Lc := Nat.mul_le_mul_left _ (hmax x hx)
      have hm : f * j ^ (Lc - 4 * e * x.2) ∈ J2 R :=
        listIdeal_mul_idealPow_subset_dilatationSumIdeal _ _ _ _ _ _ (monomialMultipleIdeal X.L X.ξ x.1, x.2) (List.mem_map.2 ⟨x, hx, rfl⟩)
          (Submodule.subset_span ⟨f, hf, j ^ (Lc - 4 * e * x.2), Submodule.pow_mem_pow _ (Submodule.subset_span hjJ0) _, rfl⟩)
      have := hJ2Z _ hm
      rwa [mul_pow_sub_div_pow hj0 hle4] at this
  · refine Algebra.adjoin_le ?_
    rintro y (hy | ⟨f, hf, rfl⟩)
    · exact hRB0 hy
    · exact hJB0 f hf

theorem blowupPoint_mem_normalizedBlowup {X : DilatationContext g} {D : MonomialData X.L} (hD : D.IsAdmissible X.ξ) (hv : IsInClosedFiber X.L X.ξ) {P : LocalData X} (hP : P.IsAdapted D.monomialLevelList) :
    P.R' ∈ normalizedBlowup X.Y (X.dilatationIdeal D.monomialLevelList P.s P.d P.e) := by
  obtain ⟨N, hN, hEq⟩ := dilatedAlgebra_eq_adjoin_div_pow hD hv hP.jmem hP.ju.2.1
  exact ⟨P.R, hP.memY, P.j ^ N, hN, pow_ne_zero _ hP.ju.2.1, _, rfl, hEq ▸ hP.sp, hP.dom⟩

end Desingularization.SemistableReduction.LevelIdeals.Dilatation

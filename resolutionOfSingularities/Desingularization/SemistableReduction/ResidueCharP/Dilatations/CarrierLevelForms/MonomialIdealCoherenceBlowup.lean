import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.MonomialMultipleIdeal
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.MonomialMultipleIdeal

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

section
variable {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : FunctionFieldForm g A.K}

theorem span_monomialMultipleIdeal_subset {ξ R : Subalgebra L.valuation.integer L.FormField} {x : L.FormField} : span R (monomialMultipleIdeal L ξ x R) ⊆ monomialMultipleIdeal L ξ x R := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem w hw => exact hw
  | zero => exact ⟨R.zero_mem, fun ν _ _ => Submodule.zero_mem _⟩
  | add a b _ _ ha hb =>
    exact ⟨R.add_mem ha.1 hb.1, fun ν hν hRν => Submodule.add_mem _ (ha.2 ν hν hRν) (hb.2 ν hν hRν)⟩
  | smul c w _ hw =>
    refine ⟨R.mul_mem c.2 hw.1, fun ν hν hRν => ?_⟩
    exact Submodule.smul_mem (Submodule.span ν {x}) (⟨c, hRν c.2⟩ : ν) (hw.2 ν hν hRν)

theorem isPoint_of_isVerticalHeightOneLocalization {𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField} {G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField} {ξ : Subalgebra L.valuation.integer L.FormField} {φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField}
    (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hV : VerticalSetting A L 𝔰 G Y ξ φ) {ν : Subalgebra L.valuation.integer L.FormField} (h : IsVerticalHeightOneLocalization L ξ ν) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint ν := by
  obtain ⟨A1, hA1, hξA1, -⟩ := hV.op.2 ξ hV.memY
  exact ⟨A1, hA1, hB.trans hξA1 (mem_spec_of_isVerticalHeightOneLocalization hB h)⟩

private theorem exists_pow_mul_inv_mem_of_isRankOneValuation (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) {ξ : Subalgebra L.valuation.integer L.FormField} (hR : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsRankOneValuation ξ) {y f : L.FormField} (hy : y ∈ nonunitsIn ξ) (hy0 : y ≠ 0) (hf : f ≠ 0) :
    ∃ n : ℕ, y ^ n * f⁻¹ ∈ ξ := by
  have hle : ξ ≤ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away ξ y := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hval : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsValuationSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away ξ y) := fun x => (hR.1 x).imp (fun h => hle h) (fun h => hle h)
  rcases hR.2.2 _ hval hle with h | h
  · exfalso
    have hyi : y⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away ξ y := Algebra.subset_adjoin (Or.inr rfl)
    rw [h] at hyi
    exact hy.2 ⟨hy.1, hy0, hyi⟩
  · have hfi : f⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.away ξ y := by rw [h]; trivial
    exact (hB.mem_away hy.1 hy0).1 hfi

theorem le_of_isLocalizationOf_of_isUnitIn {baseAlg R ν : Subalgebra L.valuation.integer L.FormField} (hR : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalizationOf baseAlg R) (hAν : baseAlg ≤ ν)
    (h : ∀ s ∈ baseAlg, IsUnitIn R s → IsUnitIn ν s) : R ≤ ν := by
  intro w hw
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hR.2 w hw
  rw [div_eq_mul_inv]
  exact ν.mul_mem (hAν ha) (h b hb hbU).2.2
end

theorem monomialMultipleIdealCoherent (g : RankOneBase kk) : MonomialMultipleIdealCoherent g := by
  classical
  intro A L 𝔰 G Y ξ φ hV x hx baseAlg hA0 hA0Y
  have hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation := specLocalization_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver)
  have hKr : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.KrullDomainProperty L.valuation := krullDomainProperty_of_isDiscreteBase (isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver)
  have hN := finite_setOf_isVerticalHeightOneLocalization hB hKr hV
  have hx0 : x ≠ 0 := hx.2.1
  let I : Ideal baseAlg :=
    { carrier := {a | ∀ ν, IsVerticalHeightOneLocalization L ξ ν → baseAlg ≤ ν → (a : L.FormField) ∈ span ν {x}}
      add_mem' := fun {a b} ha hb ν hν hAν => Submodule.add_mem _ (ha ν hν hAν) (hb ν hν hAν)
      zero_mem' := fun ν _ _ => Submodule.zero_mem _
      smul_mem' := fun c a ha ν hν hAν => Submodule.smul_mem (Submodule.span ν {x}) (⟨c, hAν c.2⟩ : ν) (ha ν hν hAν) }
  have : IsNoetherianRing baseAlg := (isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver).isNoetherianRing_of_fg_or_isPoint baseAlg (Or.inl hA0.1)
  obtain ⟨T0, hT0⟩ := (IsNoetherian.noetherian I : I.FG)
  obtain ⟨n, hn⟩ := (hx.2.2 (Submodule.subset_span (Set.mem_singleton _) : L.uniformizerForm ∈ span ξ {L.uniformizerForm})).2
  obtain ⟨bπ, hbπ⟩ := Submodule.mem_span_singleton.1 hn
  have hpow : ∀ ν, IsVerticalHeightOneLocalization L ξ ν → L.uniformizerForm ^ n ∈ span ν {x} := fun ν hν =>
    Submodule.mem_span_singleton.2 ⟨⟨bπ, hν.1 bπ.2⟩, by rw [← hbπ]; rfl⟩
  let T : Set L.FormField := (fun a : baseAlg => (a : L.FormField)) '' (T0 : Set baseAlg) ∪ {L.uniformizerForm ^ n}
  have hTA : T ⊆ baseAlg := by
    rintro _ (⟨a, -, rfl⟩ | h)
    · exact a.2
    · rw [Set.mem_singleton_iff.1 h]; exact baseAlg.pow_mem (MonomialIdealExponents.uniformizerForm_mem baseAlg) n
  have hIT : ∀ y ∈ I, (y : L.FormField) ∈ span baseAlg T := by
    intro y hy
    rw [← hT0] at hy
    induction hy using Submodule.span_induction with
    | mem w hw => exact Submodule.subset_span (Or.inl ⟨w, hw, rfl⟩)
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul c w _ hw => exact Submodule.smul_mem _ c hw
  have hTmemSpanVertical : ∀ t ∈ T, ∀ ν, IsVerticalHeightOneLocalization L ξ ν → baseAlg ≤ ν → t ∈ span ν {x} := by
    rintro _ (⟨a, ha, rfl⟩ | h) ν hν hAν
    · have : a ∈ I := by rw [← hT0]; exact Ideal.subset_span ha
      exact this ν hν hAν
    · rw [Set.mem_singleton_iff.1 h]; exact hpow ν hν
  refine ⟨T, (T0.finite_toSet.image _).union (Set.finite_singleton _), hTA,
    ⟨L.uniformizerForm ^ n, Or.inr rfl, pow_ne_zero _ VerticalResolutionHypotheses.uniformizerForm_ne_zero⟩, fun R hR => ?_⟩
  have hRl := hB.spec_iff.1 hR
  have hAR : baseAlg ≤ R := hRl.2.1
  apply Set.Subset.antisymm
  · intro f hf
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hRl.2.2 _ hf.1
    obtain ⟨Bad, hBad⟩ : ∃ Bad : Finset (Subalgebra L.valuation.integer L.FormField), Bad = hN.toFinset.filter (fun ν => baseAlg ≤ ν ∧ ¬ R ≤ ν) := ⟨_, rfl⟩
    have hmB : ∀ ν, ν ∈ Bad ↔ IsVerticalHeightOneLocalization L ξ ν ∧ baseAlg ≤ ν ∧ ¬ R ≤ ν := fun ν => by
      rw [hBad, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    have hbad : ∀ ν ∈ Bad, ∃ s, s ∈ baseAlg ∧ IsUnitIn R s ∧ s ∈ span ν {x} := by
      intro ν hνm
      obtain ⟨hν, hAν, hRν⟩ := (hmB ν).1 hνm
      have : ∃ s ∈ baseAlg, IsUnitIn R s ∧ ¬ IsUnitIn ν s := by
        by_contra hc
        push_neg at hc
        exact hRν (le_of_isLocalizationOf_of_isUnitIn hRl.2 hAν hc)
      obtain ⟨s0, hs0, hs0R, hs0ν⟩ := this
      obtain ⟨k, hk⟩ := exists_pow_mul_inv_mem_of_isRankOneValuation hB (isRankOneValuation_of_isDiscreteValuationRing hB (hB.pt (isPoint_of_isVerticalHeightOneLocalization hB hV hν)).2.2.1 hν.2.2.2) ⟨hAν hs0, hs0ν⟩ hs0R.2.1 hx0
      refine ⟨s0 ^ k, baseAlg.pow_mem hs0 k, ⟨R.pow_mem hs0R.1 k, pow_ne_zero _ hs0R.2.1, by rw [← inv_pow]; exact R.pow_mem hs0R.2.2 k⟩, ?_⟩
      refine Submodule.mem_span_singleton.2 ⟨⟨_, hk⟩, ?_⟩
      show s0 ^ k * x⁻¹ * x = s0 ^ k
      rw [mul_assoc, inv_mul_cancel₀ hx0, mul_one]
    choose! sf hsf using hbad
    have hsA : (∏ ν ∈ Bad, sf ν) ∈ baseAlg := Subalgebra.prod_mem _ fun ν hν => (hsf ν hν).1
    have hsU : IsUnitIn R (∏ ν ∈ Bad, sf ν) :=
      Finset.prod_induction _ (fun y => IsUnitIn R y) (fun a b ha hb => VerticalResolutionHypotheses.valuationRing_isUnitIn_mul ha hb) (VerticalResolutionHypotheses.isUnitIn_one R) fun ν hν => (hsf ν hν).2.1
    have hb0 : b ≠ 0 := hbU.2.1
    have hsa : ∀ ν, IsVerticalHeightOneLocalization L ξ ν → baseAlg ≤ ν → (∏ ν ∈ Bad, sf ν) * a ∈ span ν {x} := by
      intro ν hν hAν
      by_cases hRν : R ≤ ν
      · have hf' := hf.2 ν hν hRν
        have e1 : (∏ ν ∈ Bad, sf ν) * a = ((∏ ν ∈ Bad, sf ν) * b) * (a / b) := by field_simp
        rw [e1]
        exact Submodule.smul_mem (Submodule.span ν {x}) (⟨_, hAν (baseAlg.mul_mem hsA hb)⟩ : ν) hf'
      · have hνB : ν ∈ Bad := (hmB ν).2 ⟨hν, hAν, hRν⟩
        rw [← Finset.mul_prod_erase Bad sf hνB, mul_assoc, mul_comm]
        have hrest : (∏ ν' ∈ Bad.erase ν, sf ν') * a ∈ ν :=
          ν.mul_mem (Subalgebra.prod_mem _ fun ν' hν' => hAν (hsf ν' (Finset.mem_of_mem_erase hν')).1) (hAν ha)
        exact Submodule.smul_mem (Submodule.span ν {x}) (⟨_, hrest⟩ : ν) (hsf ν hνB).2.2
    have hmemI : (⟨(∏ ν ∈ Bad, sf ν) * a, baseAlg.mul_mem hsA ha⟩ : baseAlg) ∈ I := hsa
    refine (hB.span_loc hRl.2).2 ⟨(∏ ν ∈ Bad, sf ν) * b, baseAlg.mul_mem hsA hb, VerticalResolutionHypotheses.valuationRing_isUnitIn_mul hsU hbU, ?_⟩
    have e2 : (∏ ν ∈ Bad, sf ν) * b * (a / b) = (∏ ν ∈ Bad, sf ν) * a := by field_simp
    rw [e2]; exact hIT _ hmemI
  · intro f hf
    apply span_monomialMultipleIdeal_subset
    have hTh : T ⊆ monomialMultipleIdeal L ξ x R := fun t ht => ⟨hAR (hTA ht), fun ν hν hRν => hTmemSpanVertical t ht ν hν (hAR.trans hRν)⟩
    exact Submodule.span_mono hTh hf

end Desingularization.SemistableReduction.LevelIdeals.MonomialMultipleIdeal

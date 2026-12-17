import Foliation.Curves.GlobalStep.ComparisonConsequences
import Foliation.Curves.GlobalStep.TauIdealsAndJoin
import Foliation.Curves.GlobalStep.UnconditionalStatements
import Foliation.Curves.GlobalStep.PreGoodOpenSets
import Foliation.Curves.GlobalStep.NormalisedBlowupPreGood
import Foliation.Curves.GlobalStep.InvertibleIdealsInvariant

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

def LocalEquationQuotientValuationBounds : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K) (X W : Model k K)
    (β : IdealSheaf k K), HasCoherentNonGoodLocus D X → IsFrame D X W β →
    ∀ G : GluingSecondBlowupData D X W β, ∀ R ∈ G.secondBlowupGlued, ∀ R₀ ∈ G.pairData.structureSpace₀, Dominates R R₀ →
    ∀ g₀ : K, IsDeltaLocalEquation D X G.pairData.normalizedBlowup₀ G.divisorData.tauMult R₀ g₀ → ∀ e₃ : K, e₃ ≠ 0 → pullback G.centreBlowup G.secondBlowupCentre R = spanIn R {e₃} →
      (IsPrimeDivisorPoint (normalizedBlowup W G.secondModelIdeal) R → R ∉ preimageNonGoodLocus D X (normalizedBlowup W G.secondModelIdeal) →
        ∀ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (R : Set K) → ν (g₀ ^ (G.secondMult / G.divisorData.tauMult) / e₃) = 0) ∧
      (IsPrimeDivisorPoint (normalizedBlowup W G.secondModelIdeal) R → R ∈ preimageNonGoodLocus D X (normalizedBlowup W G.secondModelIdeal) →
        ∀ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (R : Set K) →
        ∀ OX ∈ X, ValuationDominates ν (OX : Set K) → ∀ l : K, IsLocalGeneratorAt k D OX l →
          ∀ f : K, f ≠ 0 → G.secondMult • ν f + ν (g₀ ^ (G.secondMult / G.divisorData.tauMult) / e₃) ≤ G.secondMult • ν (l * D f)) ∧
      (∀ μ : AddValuation K (WithTop ℤ), IsDivisorial k μ → ValuationDominates μ (R : Set K) →
        R ∈ preimageNonGoodLocus D X (normalizedBlowup W G.secondModelIdeal) → ∀ OX ∈ X, ValuationDominates μ (OX : Set K) → ∀ l : K, IsLocalGeneratorAt k D OX l →
          OrderOfDerivationLE μ (fun a => l * D a) G.secondMult (μ (g₀ ^ (G.secondMult / G.divisorData.tauMult) / e₃)))

section
section Geo
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem le_centre_of_le_of_dominates {V : Model k K} (hV : IsNormalVariety V) {R₁ E E₁ : Subalgebra k K} (hR₁ : R₁ ∈ V) (hE₁ : E₁ ∈ V)
    (hE : IsLocalSubalgebra E) (hR₁E : R₁ ≤ E) (hEE₁ : Dominates E E₁) : R₁ ≤ E₁ := by
  obtain ⟨R2, ⟨hR2, hER2⟩, -⟩ := (ChartProperties.subalgebraSpectrumProperties k).centre hE hR₁E
  obtain ⟨hR2V, hR₁R2⟩ := ((ChartProperties.normalVarietyProperties k).gen hV hR₁).1 hR2
  have : E₁ = R2 := (ChartProperties.normalVarietyProperties k).dom_eq hV hE₁ hR2V hE hEE₁ hER2
  rw [this]; exact hR₁R2

theorem pull_eq_spanIn_pull_of_le {V : Model k K} (hV : IsNormalVariety V) {J : IdealSheaf k K} (hJ : IsCoherentIdeal V J) {R E : Subalgebra k K}
    (hR : IsLocalSubalgebra R) (hE : IsLocalSubalgebra E) (hRV : ∃ R₁ ∈ V, Dominates R R₁) (hEV : ∃ E₁ ∈ V, Dominates E E₁)
    (hRE : R ≤ E) : pullback V J E = spanIn E (pullback V J R) := by
  obtain ⟨R₁, hR₁, hRR₁⟩ := hRV
  obtain ⟨E₁, hE₁, hEE₁⟩ := hEV
  have h1 : R₁ ≤ E₁ := le_centre_of_le_of_dominates hV hR₁ hE₁ hE (le_trans hRR₁.1 hRE) hEE₁
  rw [(ChartProperties.idealSheafAxioms k).pull_at hV hE₁ hE hEE₁, (ChartProperties.idealSheafAxioms k).pull_at hV hR₁ hR hRR₁,
    (ChartProperties.idealSheafAxioms k).gen hV hJ hR₁ hE₁ h1, spanIn_over_larger_of_spanIn hEE₁.1, spanIn_over_larger_of_spanIn hRE]

theorem normalisedVal_eq_of_spanIn_singleton_eq {E : Subalgebra k K} {ν : AddValuation K (WithTop ℤ)} (hν : IsNormalizedValuationOf ν (E : Set K))
    {x y : K} (h : spanIn E {x} = spanIn E {y}) : ν x = ν y := by
  have hx : x ∈ spanIn E {y} := by rw [← h]; exact Submodule.subset_span rfl
  have hy : y ∈ spanIn E {x} := by rw [h]; exact Submodule.subset_span rfl
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hx
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hy
  have ha0 : 0 ≤ ν (a : K) := (mem_iff_val_nonneg hν _).1 a.2
  have hb0 : 0 ≤ ν (b : K) := (mem_iff_val_nonneg hν _).1 b.2
  rw [Subalgebra.smul_def, smul_eq_mul] at ha hb
  apply le_antisymm
  · rw [← hb, AddValuation.map_mul]; exact le_add_of_nonneg_left hb0
  · rw [← ha, AddValuation.map_mul]; exact le_add_of_nonneg_left ha0

theorem normalisedVal_eq_zero_of_isUnitIn {E R₀ : Subalgebra k K} {ν : AddValuation K (WithTop ℤ)} (hν : IsNormalizedValuationOf ν (E : Set K))
    (hRE : R₀ ≤ E) {u : K} (hu : IsUnitIn R₀ u) : ν u = 0 := by
  obtain ⟨h1, h0, h2⟩ := hu
  have a := (mem_iff_val_nonneg hν _).1 (hRE h1)
  have b := (mem_iff_val_nonneg hν _).1 (hRE h2)
  rw [AddValuation.map_inv] at b
  obtain ⟨n, hn⟩ := exists_int_val_eq_of_ne_zero ν h0
  rw [hn] at a b ⊢
  have : (0 : ℤ) ≤ n := by exact_mod_cast a
  have : (0 : ℤ) ≤ -n := by
    have e : -((n : ℤ) : WithTop ℤ) = ((-n : ℤ) : WithTop ℤ) := rfl
    rw [e] at b; exact_mod_cast b
  congr 1; omega

end Geo
end

open GlobalStep

theorem secondBlowupPreGoodDeltaSubEta_of_localEquationQuotientValuationBounds (hLoc : LocalEquationQuotientValuationBounds.{u}) : SecondBlowupPreGoodDeltaSubEta.{u} := by
  intro k K _ _ _ _ D X W β hX hF G
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  classical
  have hW''m : IsPrincipalizingBlowupModel D X (normalizedBlowup W G.secondModelIdeal) := isPrincipalizingBlowupModel_nbl_of_isFrameSupportedIdeal hX hF G.secondBlowupOpenInModel.1
  have hXv : IsNormalVariety X := hX.1
  have hW''v : IsNormalVariety (normalizedBlowup W G.secondModelIdeal) := isVariety_of_isPrincipalizingBlowupModel hXv hW''m
  have hopen : IsOpenSubspace G.secondBlowupGlued (normalizedBlowup W G.secondModelIdeal) := G.secondBlowupOpenInModel.2.1
  have hSeq : G.secondBlowupGlued = normalizedBlowup G.centreBlowup G.secondBlowupCentre := GluingDivisorData.sig0_eq_nbl_secondBlowupCentre hX hF G.divisorData bracketPushforwardIntegralClosureBound G.secondMult
  have hm : 0 < G.divisorData.tauMult := G.divisorData.isTauAndBIdeals.1
  have hm' : 0 < G.secondMult := G.isSecondBlowupMultiple.1
  have hW₀m : IsPrincipalizingBlowupModel D X G.pairData.normalizedBlowup₀ := isPrincipalizingBlowupModel_nbl_of_isFrameSupportedIdeal hX hF G.pairData.isFrameSupportedIdeal_isStructure₀.1
  have hW₀v : IsNormalVariety G.pairData.normalizedBlowup₀ := isVariety_of_isPrincipalizingBlowupModel hXv hW₀m
  have hV₀W₀ : G.pairData.structureSpace₀ ⊆ G.pairData.normalizedBlowup₀ := G.pairData.isFrameSupportedIdeal_isStructure₀.2.2.1.1.1
  have hSne : ∀ R ∈ G.secondBlowupGlued, G.divisorData.blowupData.pairData.chiOrPsiLeOnePart.Nonempty := fun R hR => by
    obtain ⟨R₀, hR₀, -⟩ := GluingDivisorData.sig0_over_V₀' G.divisorData G.secondMult R hR; exact ⟨R₀, hR₀⟩
  have hloc : ∀ R ∈ G.secondBlowupGlued, IsLocalSubalgebra R := fun R hR => FrameOfVariety.isLocalSubalgebra_of_mem_isVariety hW''v (hopen.1 hR)

  let Dat : Subalgebra k K → K → Prop := fun R x => ∃ R₀ ∈ G.pairData.structureSpace₀, Dominates R R₀ ∧ ∃ g₀ : K,
    IsDeltaLocalEquation D X G.pairData.normalizedBlowup₀ G.divisorData.tauMult R₀ g₀ ∧ ∃ e₃ : K, e₃ ≠ 0 ∧ pullback G.centreBlowup G.secondBlowupCentre R = spanIn R {e₃} ∧
      x = g₀ ^ (G.secondMult / G.divisorData.tauMult) / e₃
  have hDat : ∀ R ∈ G.secondBlowupGlued, ∃ x, Dat R x := by
    intro R hR
    obtain ⟨R₀, hR₀, hd⟩ := GluingDivisorData.sig0_over_V₀' G.divisorData G.secondMult R hR
    have hR₀V : R₀ ∈ G.pairData.structureSpace₀ := GluingDivisorData.v₀'_subset_structureSpace₀ G.pairData hR₀
    obtain ⟨g₀, hg₀⟩ := G.divisorData.isTauAndBIdeals.2.2.1 R₀ hR₀V
    have hR' : R ∈ normalizedBlowup G.centreBlowup G.secondBlowupCentre := hSeq ▸ hR
    obtain ⟨-, -, -, j, -, hj0, hpj⟩ := GluingDivisorData.pull_eq_span_of_mem_nbl (GluingDivisorData.isVariety_Sig' hX hF G.divisorData (hSne R hR)) hR'
    exact ⟨_, R₀, hR₀V, hd, g₀, hg₀, j, hj0, hpj, rfl⟩
  let t : Subalgebra k K → K := fun R => Classical.epsilon (Dat R)
  have ht : ∀ R ∈ G.secondBlowupGlued, Dat R (t R) := fun R hR => Classical.epsilon_spec (hDat R hR)

  have hval : ∀ R ∈ G.secondBlowupGlued, ∀ E ∈ G.secondBlowupGlued, R ≤ E → ∀ ν : AddValuation K (WithTop ℤ),
      IsNormalizedValuationOf ν (E : Set K) → ∀ x y, Dat R x → Dat E y → ν x = ν y := by
    intro R hR E hE hRE ν hν x y hx hy
    obtain ⟨R₀, hR₀, hRR₀, g₀, hg₀, e₃, he₃, hpe, rfl⟩ := hx
    obtain ⟨E₀, hE₀, hEE₀, g₀', hg₀', e₃', he₃', hpe', rfl⟩ := hy
    have hEl := hloc E hE

    have hS' := GluingDivisorData.isVariety_Sig' hX hF G.divisorData (hSne R hR)
    have hc3 := GluingDivisorData.isCoherentIdeal_secondBlowupCentre hX hF G.divisorData bracketPushforwardIntegralClosureBound G.secondMult
    have hRS : ∃ R₁ ∈ G.centreBlowup, Dominates R R₁ := by
      have hR' : R ∈ normalizedBlowup G.centreBlowup G.secondBlowupCentre := hSeq ▸ hR
      obtain ⟨R₁, hR₁, hd, -⟩ := GluingDivisorData.pull_eq_span_of_mem_nbl hS' hR'; exact ⟨R₁, hR₁, hd⟩
    have hES : ∃ E₁ ∈ G.centreBlowup, Dominates E E₁ := by
      have hE' : E ∈ normalizedBlowup G.centreBlowup G.secondBlowupCentre := hSeq ▸ hE
      obtain ⟨E₁, hE₁, hd, -⟩ := GluingDivisorData.pull_eq_span_of_mem_nbl hS' hE'; exact ⟨E₁, hE₁, hd⟩
    have hpg := pull_eq_spanIn_pull_of_le hS' hc3 (hloc R hR) hEl hRS hES hRE
    have hpe2 : pullback G.divisorData.centreBlowup (G.divisorData.secondBlowupCentre G.secondMult) R = spanIn R {e₃} := hpe
    have hpe2' : pullback G.divisorData.centreBlowup (G.divisorData.secondBlowupCentre G.secondMult) E = spanIn E {e₃'} := hpe'
    rw [hpe2, hpe2', spanIn_over_larger_of_spanIn hRE] at hpg
    have ve3 : ν e₃ = ν e₃' := (normalisedVal_eq_of_spanIn_singleton_eq hν hpg).symm

    have hR₀E₀ : R₀ ≤ E₀ := le_centre_of_le_of_dominates hW₀v (hV₀W₀ hR₀) (hV₀W₀ hE₀) hEl (le_trans hRR₀.1 hRE) hEE₀
    have hg₀E : IsDeltaLocalEquation D X G.pairData.normalizedBlowup₀ G.divisorData.tauMult E₀ g₀ :=
      ⟨hg₀.1, fun E' hE' hE₀E' => hg₀.2 E' hE' (le_trans hR₀E₀ hE₀E')⟩
    have hU := localEquationsDifferByUnit k K D X G.pairData.normalizedBlowup₀ hX hW₀m E₀ (hV₀W₀ hE₀) G.divisorData.tauMult G.divisorData.tauMult g₀ g₀' hm hm hg₀E hg₀'
    have hu := normalisedVal_eq_zero_of_isUnitIn hν hEE₀.1 hU
    have hg0 : g₀' ≠ 0 := hg₀'.1
    obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero ν hg₀.1
    obtain ⟨b, hb⟩ := exists_int_val_eq_of_ne_zero ν hg0
    have hab : a = b := by
      rw [div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_inv, AddValuation.map_pow,
        ha, hb, nsmul_intCast_eq_mul, nsmul_intCast_eq_mul] at hu
      have e : (((G.divisorData.tauMult : ℤ) * a : ℤ) : WithTop ℤ) + -(((G.divisorData.tauMult : ℤ) * b : ℤ) : WithTop ℤ) =
          (((G.divisorData.tauMult : ℤ) * a + -((G.divisorData.tauMult : ℤ) * b) : ℤ) : WithTop ℤ) := rfl
      rw [e] at hu
      have h2 : (G.divisorData.tauMult : ℤ) * a + -((G.divisorData.tauMult : ℤ) * b) = 0 := by exact_mod_cast hu
      have hm'' : (0 : ℤ) < G.divisorData.tauMult := by exact_mod_cast hm
      have : (G.divisorData.tauMult : ℤ) * (a - b) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · omega
      · omega
    rw [div_eq_mul_inv, div_eq_mul_inv, AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow,
      AddValuation.map_pow, AddValuation.map_inv, AddValuation.map_inv, ha, hb, hab, ve3]
  have htne : ∀ R ∈ G.secondBlowupGlued, t R ≠ 0 := by
    intro R hR
    obtain ⟨R₀, -, -, g₀, hg₀, e₃, he₃, -, hx⟩ := ht R hR
    rw [hx]; exact div_ne_zero (pow_ne_zero _ hg₀.1) he₃
  let cE : Subalgebra k K → ℤ := fun E =>
    if h : ∃ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K) then
      WithTop.untopD 0 ((Classical.choose h) (t E)) else 0
  have hcE : ∀ E ∈ G.secondBlowupGlued, ∀ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K) →
      ν (t E) = (cE E : WithTop ℤ) := by
    intro E hEV ν hν
    have hex : ∃ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K) := ⟨ν, hν⟩
    simp only [cE, dif_pos hex]
    rw [isNormalizedValuationOf_unique hν (Classical.choose_spec hex)]
    obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero (Classical.choose hex) (htne E hEV)
    rw [ha, WithTop.untopD_coe]
  have hL := preGoodOfOrderBoundsOnDivisor k K D X (normalizedBlowup W G.secondModelIdeal) G.secondBlowupGlued hXv hW''m hopen G.secondMult hm' cE t ?_ ?_ ?_ ?_
  · refine ⟨hL.1, ?_, isDeltaLocalEquation_nbl_of_mem_Vle_one k K D X W β hX hF G⟩
    intro R hR e₃ he₃ hpe R₀ hR₀ hd g₀ hg₀
    have hRS : R ∈ G.secondBlowupGlued := hSeq ▸ hR
    have hx : Dat R (g₀ ^ (G.secondMult / G.divisorData.tauMult) / e₃) := ⟨R₀, hR₀, hd, g₀, hg₀, e₃, he₃, hpe, rfl⟩
    have hte := hL.2 R hRS
    refine ⟨div_ne_zero (pow_ne_zero _ hg₀.1) he₃, fun E hE hRE ν hν OX hOX hνOX => ?_⟩
    have hEV := mem_open_of_generisation hW''v hopen hRS hE.1 hRE
    have e1 := hval R hRS E hEV hRE ν hν _ _ hx (ht E hEV)
    have e2 := hval R hRS E hEV hRE ν hν _ _ (ht R hRS) (ht E hEV)
    rw [e1, ← e2]; exact hte.2 E hE hRE ν hν OX hOX hνOX
  ·
    intro E hE hEV hEZ
    by_cases hex : ∃ ν : AddValuation K (WithTop ℤ), IsNormalizedValuationOf ν (E : Set K)
    · obtain ⟨ν, hν⟩ := hex
      obtain ⟨E₀, hE₀, hd, g₀, hg₀, e₃, he₃, hpe, hx⟩ := ht E hEV
      have z := (hLoc k K D X W β hX hF G E hEV E₀ hE₀ hd g₀ hg₀ e₃ he₃ hpe).1 hE hEZ ν hν
      rw [← hx, hcE E hEV ν hν] at z
      exact_mod_cast z
    · simp only [cE, dif_neg hex]
  · intro R hR
    refine ⟨htne R hR, fun E hE hRE ν hν => ?_⟩
    have hEV : E ∈ G.secondBlowupGlued := mem_open_of_generisation hW''v hopen hR hE.1 hRE
    rw [hval R hR E hEV hRE ν hν _ _ (ht R hR) (ht E hEV), hcE E hEV ν hν]
  ·
    intro E hE hEV hEZ ν hν OX hOX hνOX l hl f hf
    rw [← hcE E hEV ν hν]
    obtain ⟨E₀, hE₀, hd, g₀, hg₀, e₃, he₃, hpe, hx⟩ := ht E hEV
    have r := (hLoc k K D X W β hX hF G E hEV E₀ hE₀ hd g₀ hg₀ e₃ he₃ hpe).2.1 hE hEZ ν hν OX hOX hνOX l hl f hf
    rw [hx]; exact r
  ·
    intro μ hμ R hR hμR hRZ OX hOX hμOX l hl
    obtain ⟨R₀, hR₀, hd, g₀, hg₀, e₃, he₃, hpe, hx⟩ := ht R hR
    rw [hx]
    exact (hLoc k K D X W β hX hF G R hR R₀ hR₀ hd g₀ hg₀ e₃ he₃ hpe).2.2 μ hμ hμR hRZ OX hOX hμOX l hl

end Foliation.Curves.GlobalStep

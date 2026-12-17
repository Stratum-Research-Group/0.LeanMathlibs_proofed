import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ColonIntegralClosureIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.MonomialBoundConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CodimensionBlowupConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.UnitsWithCoeffsIn
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem monomialMemIntegralClosure (hOneMemOfCodimZeroMonomial : OneMemOfCodimZeroMonomialIdeal vk) (hLE : CubeTowers.ExistsLocalization vk) (hLF : CubeTowers.LocalizationProperties vk) (hSt : StabilityProperties vk)
    (hCh : ChainProperties vk) (hB : CommutativeAlgebra.SpecLocalizationProperties vk) (hId : CommutativeAlgebra.IdealSheafProperties vk) (hIcl : CommutativeAlgebra.IntegralClosureOfIdealProperties vk) (hNV : GlobalPrincipalization.BlowupOfVarietyIsVariety vk)
    (hVarietyIsAdmissibleBlowup : ValuationSpaceFamilies.StableBlowupConditions.VarietyIsAdmissibleBlowup vk) (hTP : CommutativeAlgebra.LogCharts.TaylorMapExistsUnique vk) (hMonomialEqUnitMulTerm : CommutativeAlgebra.LogCharts.MonomialEqUnitMulTerm vk) : MonomialMemIntegralClosure vk := by
  intro A hcod I J hI hJ w hw z hCn hgood μ hμ hdiv hTay
  obtain ⟨hzI, hwz⟩ := hCn
  obtain ⟨-, hInvN, -⟩ := hNV A.K A.j A.F A.variety I A.F.var A.F.inv hI.1.1 hI.1.2.1
  obtain ⟨affineChart, hA0c, hA0i, hzA0, hA0N⟩ := hInvN z hzI
  have hUopen : IsOpenSubspace (spec affineChart) (normalizedBlowup A.variety I) := ⟨hA0N, fun R hR => ⟨affineChart, hA0c, hR, subset_rfl⟩⟩
  have hUinv : A.F.G.IsCoveredByHomogeneousCharts (spec affineChart) := fun R hR => ⟨affineChart, hA0c, hA0i, hR, subset_rfl⟩
  obtain ⟨F', c', hX', hloc, -⟩ := hLE A I (spec affineChart) hI hUopen ⟨z, hzA0⟩ hUinv
  obtain ⟨htube, -, -, hpull, hcodF, hQI, -⟩ := hLF A I F' c' hloc
  have hzl : CommutativeAlgebra.IsLocalSubalgebra z := (hB.spec_iff.1 hzA0).1
  have hzlo : CommutativeAlgebra.IsLocalizationOf affineChart z := (hB.spec_iff.1 hzA0).2
  have hzX : z ∈ F'.X := by rw [hX']; exact hzA0
  have hπz : pullback F'.X F'.π z = A.boundaryIdeal z := (hpull z hzl ⟨z, hzX, le_rfl, subset_rfl⟩).1
  have hopen : IsOpenSubspace F'.X F'.X := by
    rw [hX']; exact ⟨subset_rfl, fun R hR => ⟨affineChart, hA0c, hR, subset_rfl⟩⟩
  have hμ0 : μ ≠ 0 := hμ.2.1
  have hμ' : μ ∈ monomials (pullback F'.X F'.π) z := by
    simp only [monomials, Set.mem_ofPred_eq, hπz]; exact hμ
  have hJst' : c'.IsStableIdeal F'.X (pullback A.variety J) := (hQI J hJ.1).2.1 hJ
  obtain ⟨S, hSfin, hSA, ⟨s0, hs0S, hs0⟩, hSgen⟩ := hJst'.1.1 affineChart hA0c (by rw [hX'])
  have hJz : pullback A.variety J z = span z S := hSgen z hzA0
  have hSJ : S ⊆ pullback A.variety J z := by rw [hJz]; exact Submodule.subset_span
  have hch : ∀ s ∈ S, ∃ a, a ∈ affineChart ∧ ∃ b, IsUnitIn z b ∧ a = b * (s / μ) := by
    intro s hs
    obtain ⟨a, ha, b, -, hbu, hab⟩ := hzlo.2 (s / μ) (hdiv s (hSJ hs))
    exact ⟨a, ha, b, hbu, by rw [hab, mul_div_cancel₀ _ hbu.2.1]⟩
  choose! aOf haOf using hch
  let T : Set A.K := aOf '' S
  have hTUnitMulDiv : ∀ t ∈ T, t ∈ affineChart ∧ ∃ s ∈ S, ∃ b, IsUnitIn z b ∧ t = b * (s / μ) := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨(haOf s hs).1, s, hs, (haOf s hs).2⟩
  let Q : IdealSheaf vk A.K := fun R => span R (S ∪ T)
  have hQidl : IsCoherentIdealSheaf F'.X Q := by
    apply hId.loc
    intro R hR
    refine ⟨affineChart, S ∪ T, hA0c, by rw [← hX']; exact hR, hSfin.union (hSfin.image _), ⟨Set.union_subset hSA fun t ht => (hTUnitMulDiv t ht).1, fun R _ => rfl⟩,
      s0, Or.inl hs0S, hs0⟩
  obtain ⟨Jst, hJsI, hJsub, hJmin⟩ := hSt.stab c' F'.var F'.inv hQidl
  have hJsInv := ((hSt.sinv c' F'.var F'.inv).1 hJsI).1
  have hJQ : ∀ R ∈ F'.X, pullback A.variety J R ⊆ Jst R := by
    intro R hR
    have hR' : R ∈ spec affineChart := by rw [← hX']; exact hR
    rw [hSgen R hR']
    exact Set.Subset.trans (show span R S ⊆ Q R from Submodule.span_mono Set.subset_union_left) (hJsub R hR).1
  have hJstab : c'.IsStableIdeal F'.X Jst :=
    ⟨⟨hJsInv.1, hJsInv.2.1, fun R hR => (hJst'.1.2.2 R hR).trans (radical_mono (hJQ R hR))⟩, hJsInv.2.2⟩
  have hInvJ : IsStable c' F'.X (pullback A.variety J) := ⟨hJst'.1.1, hJst'.1.2.1, hJst'.2⟩
  have hEqv := (hCh.isEquivariant_and_isEquivariant_blowup c' F'.var F'.inv hInvJ).1
  have hSicl := (hSt.icl_rad c' F'.var F'.inv hEqv hInvJ).1
  have hkeeps : ∀ p, IsMember c' z p → MapsCoeffsInto p.τ (span z {g | g * μ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal z (pullback A.variety J z)}) := by
    intro p hp
    have hsc := ((hCh.pi c' (hVarietyIsAdmissibleBlowup A.K A.j F') hopen F'.inv).2 z hzX p hp).2 μ hμ'
    exact mapsCoeffsInto_colonIntegralClosureIdeal hIcl z _ p.τ hsc (hSicl.2 z hzX p hp)
  have hJicl : pullback A.variety J z ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal z (pullback A.variety J z) := fun f hf =>
    (hIcl.span (R := z)).2.2.1 (Submodule.subset_span hf)
  have hJmul : ∀ f ∈ pullback A.variety J z, ∀ b ∈ z, b * f ∈ pullback A.variety J z := by
    intro f hf b hb
    rw [hJz] at hf ⊢
    exact Submodule.smul_mem _ (⟨b, hb⟩ : z) hf
  have hQsub : Q z ⊆ span z {g | g * μ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal z (pullback A.variety J z)} := by
    apply Submodule.span_mono
    rintro g (hg | hgT)
    · show g * μ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal z (pullback A.variety J z)
      rw [mul_comm]; exact hJicl (hJmul g (hSJ hg) μ hμ.1)
    · obtain ⟨-, s, hs, b, hb, rfl⟩ := hTUnitMulDiv g hgT
      show b * (s / μ) * μ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal z (pullback A.variety J z)
      rw [mul_assoc, div_mul_cancel₀ _ hμ0]
      exact hJicl (hJmul s (hSJ hs) b hb.1)
  have hmin := hJmin z hzX z {g | g * μ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal z (pullback A.variety J z)} hzl ⟨le_rfl, subset_rfl⟩ hkeeps
    hQsub
  have hdivQ : ∀ f ∈ pullback A.variety J z, f / μ ∈ Q z := by
    intro f hf
    rw [hJz] at hf
    change f ∈ Submodule.span z S at hf
    induction hf using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨-, b, hbu, hab⟩ := haOf s hs
      have hb0 : b ≠ 0 := hbu.2.1
      have haT : aOf s ∈ T := ⟨s, hs, rfl⟩
      have : s / μ = (⟨b⁻¹, hbu.2.2⟩ : z) • aOf s := by
        show s / μ = b⁻¹ * aOf s
        rw [hab, inv_mul_cancel_left₀ hb0]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr haT))
    | zero => rw [zero_div]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [add_div]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      have : a • x / μ = a • (x / μ) := by
        show (a : A.K) * x / μ = (a : A.K) * (x / μ)
        rw [mul_div_assoc]
      rw [this]; exact Submodule.smul_mem _ a hx
  have hdivJ : ∀ f ∈ pullback A.variety J z, f / μ ∈ Jst z := fun f hf => (hJsub z hzX).1 (hdivQ f hf)
  obtain ⟨cc, τ, h0, hT, hP⟩ := hTay
  let MI : IdealSheaf vk A.K := fun R => span R {g | ∃ f ∈ Jst R, ∃ d, g = coeff d (τ f)}
  have hMOf : IsLogDerivativeClosure (pullback F'.X F'.π) Jst MI z := by
    unfold IsLogDerivativeClosure HasLogTaylorExpansion
    rw [hπz]
    exact ⟨cc, τ, h0, hT, rfl⟩
  have hzpt : CommutativeAlgebra.IsPoint z := ⟨affineChart, hA0c, hzA0⟩
  obtain ⟨u, hu, hτμ⟩ := exists_eq_C_mul_of_mem_monomials hMonomialEqUnitMulTerm hTP hzpt cc τ h0 hT hμ
  have h1 : (1 : A.K) ∈ MI z := one_mem_span_coeff_of_one_mem_span_coeff_div z _ _ hμ0 τ hu hτμ hdivJ hP
  have hwt : w ∈ F'.tube F'.X := by
    rw [htube]; exact ⟨hw.1, hw.2.1, z, hzX, hwz⟩
  have hgood' : HasLogCoordinates (pullback F'.X F'.π) z := by
    unfold HasLogCoordinates; rw [hπz]; exact hgood
  have h1J := hOneMemOfCodimZeroMonomial A.K A.j F' F'.X F'.X c' (hVarietyIsAdmissibleBlowup A.K A.j F') hopen F'.inv w hwt z hzX hwz hgood'
    (hcodF 0 hcod w hwt) Jst MI hJstab hMOf h1
  have h1I := hmin h1J
  rw [span_colonIntegralClosureIdeal_eq hIcl] at h1I
  simpa using h1I

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies

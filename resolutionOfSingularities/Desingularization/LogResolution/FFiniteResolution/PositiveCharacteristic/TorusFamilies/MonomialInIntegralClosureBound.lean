import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.IntegralClosureColon
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.MonomialIntegralClosure
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CodimensionUnderBlowup
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.UnitsWithCoeffsIn
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem monomialMemIntegralClosure (hUnitMemOfCodimZero : UnitMemOfCodimZero k) (hLE : BallAppending.ExistsLocalization k) (hLF : BallAppending.LocalizationProperties k) (hSt : StabilityProperties k)
    (hCh : ChainProperties k) (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hId : BirationalSubalgebras.IdealSheafProperties k) (hIcl : BirationalSubalgebras.IntegralClosureProperties k) (hNV : GlobalPresentations.NormalizedBlowupIsVariety k)
    (hSpaceIsNormalizedBlowup : CubeVariables.ResolutionPredicates.SpaceIsNormalizedBlowup k) (hTP : BirationalSubalgebras.LogCharts.TaylorMapExistsUniqueAtPoint k) (hMonomialDivisorEqUnitMulMonomial : BirationalSubalgebras.LogCharts.MonomialDivisorEqUnitMulMonomial k) : MonomialMemIntegralClosure k := by
  intro A hcod I J hI hJ w hw z hCn hgood μ hμ hdiv hTay
  obtain ⟨hzI, hwz⟩ := hCn
  obtain ⟨-, hInvN, -⟩ := hNV A.K A.j A.F A.space I A.F.var A.F.inv hI.1.1 hI.1.2.1
  obtain ⟨affineChart, hA0c, hA0i, hzA0, hA0N⟩ := hInvN z hzI
  have hUopen : IsOpenIn (spec affineChart) (normalizedBlowup A.space I) := ⟨hA0N, fun R hR => ⟨affineChart, hA0c, hR, subset_rfl⟩⟩
  have hUinv : A.F.G.IsCoveredByGradedCharts (spec affineChart) := fun R hR => ⟨affineChart, hA0c, hA0i, hR, subset_rfl⟩
  obtain ⟨F', c', hX', hloc, -⟩ := hLE A I (spec affineChart) hI hUopen ⟨z, hzA0⟩ hUinv
  obtain ⟨htube, -, -, hpull, hcodF, hQI, -⟩ := hLF A I F' c' hloc
  have hzl : BirationalSubalgebras.IsLocalSubalgebra z := (hB.spec_iff.1 hzA0).1
  have hzlo : BirationalSubalgebras.IsLocalizationOf affineChart z := (hB.spec_iff.1 hzA0).2
  have hzX : z ∈ F'.X := by rw [hX']; exact hzA0
  have hπz : pullback F'.X F'.π z = A.boundaryIdeal z := (hpull z hzl ⟨z, hzX, le_rfl, subset_rfl⟩).1
  have hopen : IsOpenIn F'.X F'.X := by
    rw [hX']; exact ⟨subset_rfl, fun R hR => ⟨affineChart, hA0c, hR, subset_rfl⟩⟩
  have hμ0 : μ ≠ 0 := hμ.2.1
  have hμ' : μ ∈ monomials (pullback F'.X F'.π) z := by
    simp only [monomials, Set.mem_ofPred_eq, hπz]; exact hμ
  have hJst' : c'.IsStableIdeal F'.X (pullback A.space J) := (hQI J hJ.1).2.1 hJ
  obtain ⟨S, -, hSA, ⟨s0, hs0S, hs0⟩, hSgen⟩ := hJst'.1.1 affineChart hA0c (by rw [hX'])
  have hJz : pullback A.space J z = spanIn z S := hSgen z hzA0
  have hSJ : S ⊆ pullback A.space J z := by rw [hJz]; exact Submodule.subset_span
  let T : Set A.K := {t | t ∈ affineChart ∧ ∃ s ∈ S, ∃ b, IsUnitIn z b ∧ t = b * (s / μ)}
  let Q : IdealSheaf k A.K := fun R => spanIn R (S ∪ T)
  have hQidl : IsCoherentIdeal F'.X Q := by
    apply hId.loc
    intro R hR
    refine ⟨affineChart, S ∪ T, hA0c, by rw [← hX']; exact hR, ⟨Set.union_subset hSA fun t ht => ht.1, fun R _ => rfl⟩,
      s0, Or.inl hs0S, hs0⟩
  obtain ⟨Jst, hJsI, hJsub, hJmin⟩ := hSt.stab c' F'.var F'.inv hQidl
  have hJsInv := ((hSt.sinv c' F'.var F'.inv).1 hJsI).1
  have hJQ : ∀ R ∈ F'.X, pullback A.space J R ⊆ Jst R := by
    intro R hR
    have hR' : R ∈ spec affineChart := by rw [← hX']; exact hR
    rw [hSgen R hR']
    exact Set.Subset.trans (show spanIn R S ⊆ Q R from Submodule.span_mono Set.subset_union_left) (hJsub R hR).1
  have hJstab : c'.IsStableIdeal F'.X Jst :=
    ⟨⟨hJsInv.1, hJsInv.2.1, fun R hR => (hJst'.1.2.2 R hR).trans (radicalIn_mono (hJQ R hR))⟩, hJsInv.2.2⟩
  have hInvJ : IsStable c' F'.X (pullback A.space J) := ⟨hJst'.1.1, hJst'.1.2.1, hJst'.2⟩
  have hEqv := (hCh.isEquivariant_and_blowup_of_isStable c' F'.var F'.inv hInvJ).1
  have hSicl := (hSt.icl_rad c' F'.var F'.inv hEqv hInvJ).1
  have hkeeps : ∀ p, IsMember c' z p → Preserves p.τ (spanIn z {g | g * μ ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z (pullback A.space J z)}) := by
    intro p hp
    have hsc := ((hCh.pi c' (hSpaceIsNormalizedBlowup A.K A.j F') hopen F'.inv).2 z hzX p hp).2 μ hμ'
    exact preserves_spanIn_colon_integralClosureIdeal hIcl z _ p.τ hsc (hSicl.2 z hzX p hp)
  have hJicl : pullback A.space J z ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z (pullback A.space J z) := fun f hf =>
    (hIcl.span (R := z)).2.2.1 (Submodule.subset_span hf)
  have hJmul : ∀ f ∈ pullback A.space J z, ∀ b ∈ z, b * f ∈ pullback A.space J z := by
    intro f hf b hb
    rw [hJz] at hf ⊢
    exact Submodule.smul_mem _ (⟨b, hb⟩ : z) hf
  have hQsub : Q z ⊆ spanIn z {g | g * μ ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z (pullback A.space J z)} := by
    apply Submodule.span_mono
    rintro g (hg | ⟨-, s, hs, b, hb, rfl⟩)
    · show g * μ ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z (pullback A.space J z)
      rw [mul_comm]; exact hJicl (hJmul g (hSJ hg) μ hμ.1)
    · show b * (s / μ) * μ ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z (pullback A.space J z)
      rw [mul_assoc, div_mul_cancel₀ _ hμ0]
      exact hJicl (hJmul s (hSJ hs) b hb.1)
  have hmin := hJmin z hzX z {g | g * μ ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal z (pullback A.space J z)} hzl ⟨le_rfl, subset_rfl⟩ hkeeps
    hQsub
  have hdivQ : ∀ f ∈ pullback A.space J z, f / μ ∈ Q z := by
    intro f hf
    rw [hJz] at hf
    change f ∈ Submodule.span z S at hf
    induction hf using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨a, ha, b, hb, hbu, hab⟩ := hzlo.2 (s / μ) (hdiv s (hSJ hs))
      have hb0 : b ≠ 0 := hbu.2.1
      have haT : a ∈ T := ⟨ha, s, hs, b, hbu, by rw [hab, mul_div_cancel₀ _ hb0]⟩
      have : s / μ = (⟨b⁻¹, hbu.2.2⟩ : z) • a := by
        show s / μ = b⁻¹ * a
        rw [hab, div_eq_inv_mul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr haT))
    | zero => rw [zero_div]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [add_div]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      have : a • x / μ = a • (x / μ) := by
        show (a : A.K) * x / μ = (a : A.K) * (x / μ)
        rw [mul_div_assoc]
      rw [this]; exact Submodule.smul_mem _ a hx
  have hdivJ : ∀ f ∈ pullback A.space J z, f / μ ∈ Jst z := fun f hf => (hJsub z hzX).1 (hdivQ f hf)
  obtain ⟨cc, τ, h0, hT, hP⟩ := hTay
  let MI : IdealSheaf k A.K := fun R => spanIn R {g | ∃ f ∈ Jst R, ∃ d, g = coeff d (τ f)}
  have hMOf : IsTaylorCoeffIdeal (pullback F'.X F'.π) Jst MI z := by
    unfold IsTaylorCoeffIdeal HasTaylorFamily
    rw [hπz]
    exact ⟨cc, τ, h0, hT, rfl⟩
  have hzpt : BirationalSubalgebras.IsPoint z := ⟨affineChart, hA0c, hzA0⟩
  obtain ⟨u, hu, hτμ⟩ := exists_eq_C_mul_of_mem_monomials hMonomialDivisorEqUnitMulMonomial hTP hzpt cc τ h0 hT hμ
  have h1 : (1 : A.K) ∈ MI z := one_mem_spanIn_coeff_of_div z _ _ hμ0 τ hu hτμ hdivJ hP
  have hwt : w ∈ F'.tube F'.X := by
    rw [htube]; exact ⟨hw.1, hw.2.1, z, hzX, hwz⟩
  have hgood' : IsLogRegular (pullback F'.X F'.π) z := by
    unfold IsLogRegular; rw [hπz]; exact hgood
  have h1J := hUnitMemOfCodimZero A.K A.j F' F'.X F'.X c' (hSpaceIsNormalizedBlowup A.K A.j F') hopen F'.inv w hwt z hzX hwz hgood'
    (hcodF 0 hcod w hwt) Jst MI hJstab hMOf h1
  have h1I := hmin h1J
  rw [spanIn_colon_integralClosureIdeal_eq hIcl] at h1I
  simpa using h1I

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

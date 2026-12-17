import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.NormalizationSpecBounds
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K'] [Algebra k K']

theorem prod_boundaryCoord_finCast {w : SeminormPoint vk K'} (C1 : FramedSemistableRing w) {r : ℕ} (h : r = C1.r) (a : Fin r → ℤ) :
    ∏ i : Fin r, C1.x (Fin.cast h i) ^ a i = ∏ j : Fin C1.r, C1.x j ^ a (Fin.cast h.symm j) := by
  subst h
  rfl

theorem isMonomial_of_le {η' η₁' : SeminormPoint vk K'} (C : FramedSemistableRing η') (C1 : FramedSemistableRing η₁') (hzξ : C.R ≤ C1.R) (hxr : C.r = C1.r)
    (hx : ∀ i, IsUnitIn C1.R (C.x i / C1.x (Fin.cast hxr i)))
    (hs : C.s = 0) {f : K'} (hf : C.IsMonomial f) : C1.IsMonomial f := by
  obtain ⟨γ, a, b, hγ, ha⟩ := hf
  haveI : IsEmpty (Fin C.s) := by rw [hs]; infer_instance
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at ha
  refine ⟨γ, fun j => a (Fin.cast hxr.symm j), 0, hγ, ?_⟩
  simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one]
  have hγ' : algebraMap k K' γ ≠ 0 := (map_ne_zero _).2 hγ
  have hne : ∀ i, C1.x (Fin.cast hxr i) ≠ 0 := fun i => C1.x_ne _
  have e : f / (algebraMap k K' γ * ∏ j, C1.x j ^ a (Fin.cast hxr.symm j)) =
      (f / (algebraMap k K' γ * ∏ i, C.x i ^ a i)) * ∏ i, (C.x i / C1.x (Fin.cast hxr i)) ^ a i := by
    rw [← prod_boundaryCoord_finCast C1 hxr a]
    simp_rw [div_zpow]
    rw [Finset.prod_div_distrib]
    have h1 : ∏ i, C.x i ^ a i ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C.x_ne i)
    have h2 : ∏ i, C1.x (Fin.cast hxr i) ^ a i ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hne i)
    field_simp
  rw [e]
  exact ExtensionFixing.isUnitIn_mul (ExtensionFixing.isUnitIn_mono hzξ ha) (ExtensionFixing.isUnitIn_prod _ _ fun i _ => ExtensionFixing.isUnitIn_zpow (hx i) _)

theorem exists_isMonomial_isUnitIn_div {η' η₁' : SeminormPoint vk K'} (C : FramedSemistableRing η') (C1 : FramedSemistableRing η₁') (hxr : C.r = C1.r)
    (hx : ∀ i, IsUnitIn C1.R (C.x i / C1.x (Fin.cast hxr i)))
    (hs1 : C1.s = 0) {f : K'} (hf : C1.IsMonomial f) :
    ∃ m, C.IsMonomial m ∧ IsUnitIn C1.R (f / m) := by
  obtain ⟨γ, a, b', hγ, ha⟩ := hf
  haveI : IsEmpty (Fin C1.s) := by rw [hs1]; infer_instance
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at ha
  have hγ' : algebraMap k K' γ ≠ 0 := (map_ne_zero _).2 hγ
  set b : Fin C.r → ℤ := fun i => a (Fin.cast hxr i)
  have hmon : C.IsMonomial (algebraMap k K' γ * ∏ i, C.x i ^ b i) := by
    refine ⟨γ, b, 0, hγ, ?_⟩
    simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one]
    rw [div_self (mul_ne_zero hγ'
      (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C.x_ne i)))]
    exact ExtensionFixing.isUnitIn_one _
  refine ⟨algebraMap k K' γ * ∏ i, C.x i ^ b i, hmon, ?_⟩
  have e : f / (algebraMap k K' γ * ∏ i, C.x i ^ b i) =
      (f / (algebraMap k K' γ * ∏ j, C1.x j ^ a j)) *
        (∏ i, (C.x i / C1.x (Fin.cast hxr i)) ^ b i)⁻¹ := by
    have hb : ∏ j, C1.x j ^ a j = ∏ i : Fin C.r, C1.x (Fin.cast hxr i) ^ b i := by
      rw [prod_boundaryCoord_finCast C1 hxr b]
      simp [b]
    rw [hb]
    simp_rw [div_zpow]
    rw [Finset.prod_div_distrib]
    have h1 : ∏ i, C.x i ^ b i ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C.x_ne i)
    have h2 : ∏ i, C1.x (Fin.cast hxr i) ^ b i ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C1.x_ne _)
    field_simp
  rw [e]
  exact ExtensionFixing.isUnitIn_mul ha (ExtensionFixing.isUnitIn_inv (ExtensionFixing.isUnitIn_prod _ _ fun i _ => ExtensionFixing.isUnitIn_zpow (hx i) _))

theorem preservesCoordinates_descend (hB : SpecLocalizationProperties vk) (hR : SemistableChartLogCoordinates vk) (hKD : MapsCoeffsIntoDescends vk) {η' η₁' : SeminormPoint vk K'} (C : FramedSemistableRing η') (C1 : FramedSemistableRing η₁')
    {R' : Subalgebra vk.integer K'} {p' : K'} {τs : PowerSeriesHom vk K' Unit} (hm : IsDeformationMap τs) (hR'z : R' ≤ C.R) (hzξ : C.R ≤ C1.R)
    (hp' : p' ∈ C.R) (hp0 : p' ≠ 0) (hsat : ∀ f ∈ C1.R, ∀ n : ℕ, p' ^ n * f ∈ C.R → f ∈ C.R)
    (hcoef : ∀ f ∈ R', ∀ d, ∃ n : ℕ, p' ^ n * coeff d (τs f) ∈ C.R) (hden : C.HasMonomialDenominators R')
    (hmono : ∀ m ∈ C.R, m ∈ monomials (principalIdeal p') C.R ↔ C.IsMonomial m) (hxr : C.r = C1.r)
    (hx : ∀ i, IsUnitIn C1.R (C.x i / C1.x (Fin.cast hxr i))) (hk1 : C1.PreservesCoordinates τs)
    (hs : C.s = 0) : C.PreservesCoordinates τs := by
  have hloc : IsLocalSubalgebra C.R := (hB.pt C.pt).1
  obtain ⟨hkz, hsz⟩ := hKD τs R' C.R C1.R p' hm hloc hR'z hzξ hp' hp0 hsat hcoef
    (fun f hf => by
      obtain ⟨b, hb, hmon, hfb⟩ := hden.2 f hf
      exact ⟨b, hb, (hmono b (hR'z hb)).2 hmon, hfb⟩) hk1.1
    (fun b hb => (hR.mon C1).2.2.2.2 τs hm hk1 b (isMonomial_of_le C C1 hzξ hxr hx hs ((hmono b hb.1).1 hb)))
  haveI : IsEmpty (Fin C.s) := by rw [hs]; infer_instance
  exact ⟨hkz, fun i => hsz (C.x i) ((hmono _ (boundaryCoord_mem_ring hR C i)).2 (ExtensionFixing.isMonomial_boundaryCoord C i)),
    fun j => isEmptyElim j⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant

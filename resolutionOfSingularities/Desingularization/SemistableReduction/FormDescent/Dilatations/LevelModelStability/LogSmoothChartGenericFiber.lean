import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.GenericFiberToroidalChart
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.EtaleLiftOfIntegrallyClosedChart
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LogSmoothChartNormality
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LiftOfPolytopeMonoid
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueImage
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.UnitsAndRadicals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.AwayLocalization
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueMonoidTermAlgebra
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.StandardSemistableRings.IntegrallyClosedPolynomialRings
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogCoordinateIndependence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.GordanLemma
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LogSmoothChart
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
noncomputable section
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.DilatationCharts.EtaleLogChart Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.ScaledExponents
open Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.EtaleLogChart Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.ScaledExponents
universe u

namespace DilatationCharts.IsGoodOffSpecialFiber
open Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.HorizontalMonomials

end DilatationCharts.IsGoodOffSpecialFiber
open Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.HorizontalMonomials Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.HorizontalMonomials in
theorem logSmoothChartInGenericFiber_of_etaleOfFormallyUnramified {kk : Type u} [Field kk] (g : RankOneBase kk) (hB : ∀ L₀ : DiscreteSubfield g, SpecLocalizationProperties L₀.valuation) (hU : ∀ L₀ : DiscreteSubfield g, EtaleOfFormallyUnramifiedInjective L₀.valuation) : LogSmoothChartInGenericFiber g := by
  rintro L₀ Ks _ _ X' S ⟨A₀, ⟨r, s, m, t, e, z, hA₀, hmr, ⟨hPA, hEt⟩, hLI⟩, hS, hsub⟩ hπ
  classical
  have hb := hB L₀
  set π := uniformizerInField L₀ Ks with hπdef
  have hπ0 : π ≠ 0 := hπ.2.1
  have hπ1 : L₀.valuation L₀.subfieldUniformizer ≤ 1 := L₀.lt.le
  have hπA : π ∈ A₀ := A₀.algebraMap_mem (⟨L₀.subfieldUniformizer, hπ1⟩ : L₀.valuation.integer)
  set A' := away A₀ π with hA'
  obtain ⟨hA'c, hspec⟩ := hb.away_chart hA₀ hπA hπ0
  set P₀ := monoidTermAlgebra (vk := L₀.valuation) e (polytopeMonoid L₀ t) z (Fin.elim0 : Fin 0 → Ks) with hP₀
  have hint : ∀ (D : Subalgebra L₀.valuation.integer Ks) (c : L₀.E), L₀.valuation c ≤ 1 → algebraMap L₀.E Ks c ∈ D :=
    fun D c hc => D.algebraMap_mem (⟨c, hc⟩ : L₀.valuation.integer)
  have hterm : ∀ q : L₀.E × (Fin r → ℤ), monomialTerm e q ∈ A' := by
    intro q
    obtain ⟨n, hn⟩ := exists_pow_uniformizer_mul_mem_polytopeMonoid L₀ t q
    refine (hb.mem_away hπA hπ0).2 ⟨n, ?_⟩
    have h1 : monomialTerm e (L₀.subfieldUniformizer ^ n * q.1, q.2) ∈ A₀ := hPA (Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, hn, rfl⟩)))
    have h2 : monomialTerm e (L₀.subfieldUniformizer ^ n * q.1, q.2) = π ^ n * monomialTerm e q := by
      simp only [monomialTerm, map_mul, map_pow]; rw [mul_assoc]
    rwa [h2] at h1
  have hmono : ∀ a : Fin r → ℤ, laurentMonomial e a ∈ A' := fun a => by
    have := hterm (1, a); simpa [monomialTerm, laurentMonomial] using this
  have hconst : ∀ (D : Subalgebra L₀.valuation.integer Ks), π⁻¹ ∈ D → ∀ c : L₀.E, algebraMap L₀.E Ks c ∈ D := by
    intro D hD c
    obtain ⟨M, hM⟩ := exists_valuation_pow_uniformizer_mul_le_one L₀ c
    have h1 := hint D _ hM
    have h2 : algebraMap L₀.E Ks c = π⁻¹ ^ M * algebraMap L₀.E Ks (L₀.subfieldUniformizer ^ M * c) := by
      rw [map_mul, map_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hπ0, one_pow, one_mul]
    rw [h2]; exact D.mul_mem (D.pow_mem hD _) h1
  have hπA' : π⁻¹ ∈ A' := Algebra.subset_adjoin (Or.inr rfl)
  have heA' : ∀ i, (e i : Ks) ∈ A' := fun i => by
    have := hterm (1, Pi.single i 1); rwa [monomialTerm_single, map_one, one_mul] at this
  have hzA' : ∀ i, z i ∈ A' := fun i => le_away A₀ π (hPA (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))))
  let t' : Fin 0 → Fin 0 → g.Ebˣ := fun i => i.elim0
  set z' : Fin (r + s) → Ks := Fin.append (fun i => (e i : Ks)) z with hz'
  set P' := monoidTermAlgebra (vk := L₀.valuation) (Fin.elim0 : Fin 0 → Ksˣ) (polytopeMonoid L₀ t') z' (Fin.elim0 : Fin 0 → Ks) with hP'
  have hz'A' : ∀ i, z' i ∈ A' := fun i => by
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · rw [hz', Fin.append_left]; exact heA' a
    · rw [hz', Fin.append_right]; exact hzA' b
  have hP'A' : P' ≤ A' := monoidTermAlgebra_le _ _ _ _ _ (fun q _ => by rw [monomialTerm_fin_zero]; exact hconst A' hπA' q.1) hz'A' (fun i => i.elim0)
  have hLI' : LogMonomialsLinearIndependent (k := L₀.E) (Fin.elim0 : Fin 0 → Ksˣ) (polytopeMonoid L₀ t') z' (Fin.elim0 : Fin 0 → Ks) := logMonomialsLinearIndependent_append_units hLI
  have hz'P' : ∀ i, z' i ∈ P' := fun i => Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
  have heP' : ∀ i, (e i : Ks) ∈ P' := fun i => by have := hz'P' (Fin.castAdd s i); rwa [hz', Fin.append_left] at this
  have hzP' : ∀ i, z i ∈ P' := fun i => by have := hz'P' (Fin.natAdd r i); rwa [hz', Fin.append_right] at this
  have hcP' : ∀ c : L₀.E, algebraMap L₀.E Ks c ∈ P' := fun c => by
    have : monomialTerm (Fin.elim0 : Fin 0 → Ksˣ) (c, (0 : Fin 0 → ℤ)) ∈ P' :=
      Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, (fun s : Fin 0 => s.elim0 : (c, (0 : Fin 0 → ℤ)) ∈ polytopeMonoid L₀ t'), rfl⟩))
    rwa [monomialTerm_fin_zero] at this
  have hP'fg : P'.FG := by
    rw [Subalgebra.fg_def]
    refine ⟨{π⁻¹} ∪ Set.range z', (Set.finite_singleton _).union (Set.finite_range _), le_antisymm (Algebra.adjoin_le ?_) ?_⟩
    · rintro x (rfl | ⟨i, rfl⟩)
      · have := hcP' L₀.subfieldUniformizer⁻¹; rwa [map_inv₀] at this
      · exact hz'P' i
    · refine monoidTermAlgebra_le _ _ _ _ _ (fun q _ => ?_) (fun i => Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)) (fun i => i.elim0)
      rw [monomialTerm_fin_zero]; exact hconst _ (Algebra.subset_adjoin (Or.inl rfl)) q.1
  have hP'n : IsIntegrallyClosed P' := logSmoothChartIntegrallyClosed g L₀ Ks 0 (r + s) 0 t' _ z' (fun _ => rfl) hLI'
  set E : Ks := ∏ i, (e i : Ks) with hE
  have hE0 : E ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (e i).ne_zero
  have hEP' : E ∈ P' := Subalgebra.prod_mem _ fun i _ => heP' i
  set P₂ := away P' E with hP₂
  have heinv : ∀ (D : Subalgebra L₀.valuation.integer Ks), (∀ i, (e i : Ks) ∈ D) → E⁻¹ ∈ D → ∀ i, (e i : Ks)⁻¹ ∈ D := by
    intro D h1 h2 i
    have h3 : (e i : Ks)⁻¹ = E⁻¹ * ∏ j ∈ Finset.univ.erase i, (e j : Ks) := by
      rw [hE, ← Finset.mul_prod_erase Finset.univ (fun j => (e j : Ks)) (Finset.mem_univ i), mul_inv, mul_assoc,
        inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun j _ => (e j).ne_zero), mul_one]
    rw [h3]; exact D.mul_mem h2 (Subalgebra.prod_mem _ fun j _ => h1 j)
  have hP₀P₂ : P₀ ≤ P₂ := monoidTermAlgebra_le _ _ _ _ _
    (fun q _ => P₂.mul_mem (le_away P' E (hcP' q.1)) (laurentMonomial_mem (fun i => le_away P' E (heP' i))
      (heinv P₂ (fun i => le_away P' E (heP' i)) (Algebra.subset_adjoin (Or.inr rfl))) q.2))
    (fun i => le_away P' E (hzP' i)) (fun i => i.elim0)
  have hEinvA' : E⁻¹ ∈ A' := by
    have := hmono (fun _ => -1)
    simpa [laurentMonomial, Units.coe_prod, hE, Finset.prod_inv_distrib] using this
  have hP₂A' : P₂ ≤ A' := Algebra.adjoin_le (by rintro x (hx | rfl); exacts [hP'A' hx, hEinvA'])
  have hP₀A' : P₀ ≤ A' := hPA.trans (le_away A₀ π)
  letI p0a0 : Algebra P₀ A₀ := (Subalgebra.inclusion hPA).toRingHom.toAlgebra
  letI a0a : Algebra A₀ A' := (Subalgebra.inclusion (le_away A₀ π)).toRingHom.toAlgebra
  letI p0a : Algebra P₀ A' := (Subalgebra.inclusion hP₀A').toRingHom.toAlgebra
  letI p0p2 : Algebra P₀ P₂ := (Subalgebra.inclusion hP₀P₂).toRingHom.toAlgebra
  letI p2a : Algebra P₂ A' := (Subalgebra.inclusion hP₂A').toRingHom.toAlgebra
  letI pp2 : Algebra P' P₂ := (Subalgebra.inclusion (le_away P' E)).toRingHom.toAlgebra
  letI pa : Algebra P' A' := (Subalgebra.inclusion hP'A').toRingHom.toAlgebra
  have : Algebra.Etale P₀ A₀ := hEt
  have : Algebra.FormallyUnramified P₀ A₀ := inferInstance
  have : IsLocalization.Away (⟨π, hπA⟩ : A₀) A' := isLocalization_away hb (⟨π, hπA⟩ : A₀) hπ0
  have : Algebra.FormallyUnramified A₀ A' := Algebra.FormallyUnramified.of_isLocalization (Submonoid.powers (⟨π, hπA⟩ : A₀))
  letI : @IsScalarTower P₀ A₀ A' p0a0.toSMul a0a.toSMul p0a.toSMul :=
    @IsScalarTower.of_algebraMap_eq P₀ A₀ A' P₀.toCommSemiring A₀.toCommSemiring
      A'.toSemiring p0a0 a0a p0a (fun _ => rfl)
  have : Algebra.FormallyUnramified P₀ A' := Algebra.FormallyUnramified.comp P₀ A₀ A'
  letI : @IsScalarTower P₀ P₂ A' p0p2.toSMul p2a.toSMul p0a.toSMul :=
    @IsScalarTower.of_algebraMap_eq P₀ P₂ A' P₀.toCommSemiring P₂.toCommSemiring
      A'.toSemiring p0p2 p2a p0a (fun _ => rfl)
  have : Algebra.FormallyUnramified P₂ A' := Algebra.FormallyUnramified.of_restrictScalars P₀ P₂ A'
  have : IsLocalization.Away (⟨E, hEP'⟩ : P') P₂ := isLocalization_away hb (⟨E, hEP'⟩ : P') hE0
  have : Algebra.FormallyUnramified P' P₂ := Algebra.FormallyUnramified.of_isLocalization (Submonoid.powers (⟨E, hEP'⟩ : P'))
  letI : @IsScalarTower P' P₂ A' pp2.toSMul p2a.toSMul pa.toSMul :=
    @IsScalarTower.of_algebraMap_eq P' P₂ A' P'.toCommSemiring P₂.toCommSemiring
      A'.toSemiring pp2 p2a pa (fun _ => rfl)
  have hFU : Algebra.FormallyUnramified P' A' := Algebra.FormallyUnramified.comp P' P₂ A'
  have : Algebra.FiniteType L₀.valuation.integer P' := (Subalgebra.fg_iff_finiteType P').1 hP'fg
  have : Algebra.FiniteType L₀.valuation.integer A' := (Subalgebra.fg_iff_finiteType A').1 hA'c.1
  let R := L₀.valuation.integer
  let rp : Algebra R P' := P'.algebra
  let ra : Algebra R A' := A'.algebra
  letI : @IsScalarTower R P' A' rp.toSMul pa.toSMul ra.toSMul :=
    @IsScalarTower.of_algebraMap_eq R P' A' inferInstance P'.toCommSemiring A'.toSemiring
      rp pa ra (fun _ => rfl)
  have : Algebra.FiniteType P' A' := Algebra.FiniteType.of_restrictScalars_finiteType L₀.valuation.integer P' A'
  have hinj : Function.Injective (algebraMap P' A') := Subalgebra.inclusion_injective _
  have hEt' : Algebra.Etale P' A' := hU L₀ P' A' hinj hFU
  refine ⟨A', ⟨0, r + s, 0, t', Fin.elim0, z', hA'c, fun _ => rfl, ⟨hP'A', hEt'⟩, hLI'⟩, ?_, ?_, hπA'⟩
  · rw [hspec]; exact ⟨hS, hπ⟩
  · rw [hspec]; exact fun R hR => hsub hR.1

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

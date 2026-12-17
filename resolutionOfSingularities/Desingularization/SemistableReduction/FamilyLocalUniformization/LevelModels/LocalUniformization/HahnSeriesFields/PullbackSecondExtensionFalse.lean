import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.ProductChartRingNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EqualizerField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdjoinExtensionFlowFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters

theorem isHenselianFunctionWithResidue_comp {A B : Type u} [CommRing A] [CommRing B] {F : Type u} [NormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] (I : Ideal A) (J : Ideal B) (φ : B →+* A)
    (hJ : ∀ x ∈ J, φ x ∈ I) (g : (B →+* F) → F) (b : B) (hg : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunctionWithResidue J g b) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunctionWithResidue I (fun π => g (π.comp φ)) (φ b) := by
  have hc := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.henselianFunction_properties.2.2.2 A F I
  have hR := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.henselianFunction_properties.2.1 A F I
  refine (hc B J (fun π => π.comp φ) ((Ideal.Quotient.mk I).comp φ) ?_ ?_).2 g b (φ b) hg rfl
  · intro b' a' hab
    exact hR.2.2.1 _ _ _ (hR.1 (φ b')) (Ideal.Quotient.eq.1 hab.symm)
  · intro b' hb'
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hJ b' hb')

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

structure ContainsPushedGenerators (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) : Prop where
  r2 : ∀ r : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y r ∈ A
  nu : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y X.ν₂ / Y.u ∈ A
  c : ∀ i, Y.c i ∈ A

variable {A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω}

def chartRingHom (hA : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.ContainsPushedGenerators Y A) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂ →+* A := (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y).codRestrict A hA.r2

def scaledShiftVar (hA : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.ContainsPushedGenerators Y A) (i : Fin X.e) : A := ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y X.ν₂ / Y.u * Y.c i, mul_mem hA.nu (hA.c i)⟩

def polynomialEval (hA : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.ContainsPushedGenerators Y A) : MvPolynomial (Fin X.e) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂) →+* A := eval₂Hom (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartRingHom hA) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.scaledShiftVar hA)

def pullbackSecondExtensionFalse (hA : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.ContainsPushedGenerators Y A) (b : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₁) : (A →+* Ω) → Ω := fun χ => X.T₂ false (χ.comp (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.polynomialEval hA)) b

theorem comp_polynomialEval (hA : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.ContainsPushedGenerators Y A) (χ : A →+* Ω) :
    χ.comp (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.polynomialEval hA) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint (χ.comp (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartRingHom hA)) (fun i => χ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.scaledShiftVar hA i)) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.polynomialEval, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint]
  · intro i; simp [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.polynomialEval, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint]

theorem pullbackSecondExtensionFalse_isHenselianFunctionWithResidue [CompleteSpace Ω] [IsAlgClosed Ω] (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (hA : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.ContainsPushedGenerators Y A) (b : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₁) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunctionWithResidue (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal A) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.pullbackSecondExtensionFalse hA b) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.polynomialEval hA (MvPolynomial.C ⟨b.1, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_secondChart_ring X b.2⟩)) := by
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.isHenselianFunctionWithResidue_comp (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal A) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.extendedMaximalIdeal (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂) X.e) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.polynomialEval hA) ?_ _ _ ((X.h₂ false).hf b _ rfl)
  intro x hx
  have hle : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.extendedMaximalIdeal (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂) X.e ≤ (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal A).comap (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.polynomialEval hA) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨r, hr, rfl⟩
    show Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.polynomialEval hA (MvPolynomial.C r) ∈ Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal A
    refine Ideal.subset_span ?_
    show ‖((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.polynomialEval hA (MvPolynomial.C r) : A) : Ω)‖ < 1
    have e : ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.polynomialEval hA (MvPolynomial.C r) : A) : Ω) = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y r := by simp [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.polynomialEval, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartRingHom]
    rw [e, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom_eq_extensionEmbedding Z r]
    have hr' : ‖((r : K) : Ω)‖ < 1 := by
      have : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω ((r : K) : Ω) < 1 := hr
      rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.normValuation_apply] at this; exact_mod_cast this
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.norm_extensionEmbedding_lt_one Z (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_thirdChart_ring X r.2) hr'
  exact hle hx

theorem pullbackSecondExtensionFalse_apply_val_eq_secondExtension (hA : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.ContainsPushedGenerators Y A) (b : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₁) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.pullbackSecondExtensionFalse hA b (A.val : A →+* Ω) = X.T₂ false (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y) (fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y X.ν₂ * (Y.c i / Y.u))) b := by
  have e : (A.val : A →+* Ω).comp (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.polynomialEval hA) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y) (fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y X.ν₂ * (Y.c i / Y.u)) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.polynomialEval, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.chartRingHom, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint]
    · intro i; simp [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.polynomialEval, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.scaledShiftVar, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint]; ring
  show X.T₂ false _ b = _
  rw [e]

theorem symm_apply_embedding_eq_of_isCompatibleIsometry (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (g : Ω ≃ₐ[k] Ω) (hg : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsCompatibleIsometry Z g) (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) :
    g.symm (Y.Q f) = Y.Θp.g.symm (Y.Q f) := by
  have hQ : Y.Q f ∈ Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Y.Q.fieldRange (Fin.append a Y.c)) :=
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LawPowerSeriesCoefficients.mem_henselization_of_mem ((le_sup_left : Y.Q.fieldRange ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Y.Q.fieldRange (Fin.append a Y.c)) ⟨f, rfl⟩)
  have hy : Y.Θp.g.symm (Y.Q f) ∈ Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Y.Q.fieldRange (Fin.append a Y.c)) := by
    rw [← Y.Θp.hens_eq] at hQ
    obtain ⟨y, hy, hyQ⟩ := hQ
    rw [← hyQ, AlgEquiv.symm_apply_apply]; exact hy
  have e := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.eq_on_henselization_of_isometry g Y.Θp.g hg.1 Y.Θp.iso _ (fun f hf => hg.2.1 f hf) _ hy
  rw [AlgEquiv.apply_symm_apply] at e
  rw [AlgEquiv.symm_apply_eq, e]

theorem pullbackSecondExtensionFalse_apply_val_eq_symm (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (g : Ω ≃ₐ[k] Ω) (hg : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.IsCompatibleIsometry Z g) (hA : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.ContainsPushedGenerators Y A) (b : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₁) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.pullbackSecondExtensionFalse hA b (A.val : A →+* Ω) = g.symm (Z.Qb ⟨((b : K) : Ω), Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_adjoinParams_of_mem_thirdChart Z (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_thirdChart_ring X (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_secondChart_ring X b.2))⟩) := by
  let f' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] := ⟨((b : K) : Ω), (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (b : K).2⟩
  have hQ : Z.Qb ⟨((b : K) : Ω), Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_adjoinParams_of_mem_thirdChart Z (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_thirdChart_ring X (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_secondChart_ring X b.2))⟩ = Y.Q f' := Z.Qb_Q f' _ rfl
  have hΘ := (Y.Θp_eq (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y) (fun b' f'' hf'' => by
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom_apply]; congr 1; exact Subtype.ext hf''.symm) b f' rfl).2
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.pullbackSecondExtensionFalse_apply_val_eq_secondExtension, hQ, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility.symm_apply_embedding_eq_of_isCompatibleIsometry Z g hg f', hΘ]

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.HenselianCompatibility

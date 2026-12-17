import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.NormPreservingSpecialization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.CommonNormPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ExtendedMaximalIdeal
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianFunctions
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization

theorem isHenselianFunctionWithResidue_comp (hB : HenselianFunctionsForCompleteAlgClosed.{u}) {A B : Type u} [CommRing A] [CommRing B] {F : Type u} [NormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] (I : Ideal A) (J : Ideal B) (φ : B →+* A)
    (hJ : J ≤ I.comap φ) (g : (B →+* F) → F) (b : B) (hg : IsHenselianFunctionWithResidue J g b) :
    IsHenselianFunctionWithResidue I (fun π => g (π.comp φ)) (φ b) := by
  have hc := hB.2.2.2 A F I
  have hR := hB.2.1 A F I
  refine (hc B J (fun π => π.comp φ) ((Ideal.Quotient.mk I).comp φ) ?_ ?_).2 g b (φ b) hg rfl
  · intro b' a' hab
    exact hR.2.2.1 _ _ _ (hR.1 (φ b')) (Ideal.Quotient.eq.1 hab.symm)
  · intro b' hb'
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hJ hb')

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

noncomputable abbrev gaussExtensionField (Z : LaterGaussExtension Y) : IntermediateField k Ω := adjoinParams (adjoinParams K ![Y.u]) Z.b

noncomputable abbrev extensionValuation (Z : LaterGaussExtension Y) : Valuation (gaussExtensionField Z) ℝ≥0 := restrictValuation (normValuation Ω) (gaussExtensionField Z)

theorem le_gaussExtensionField (Z : LaterGaussExtension Y) : K ≤ gaussExtensionField Z := le_trans le_sup_left le_sup_left

theorem radiusVar_mem_gaussExtensionField (Z : LaterGaussExtension Y) : Y.u ∈ gaussExtensionField Z :=
  (le_sup_left : adjoinParams K ![Y.u] ≤ _) ((le_sup_right : _ ≤ adjoinParams K ![Y.u])
    (IntermediateField.subset_adjoin k _ ⟨0, by simp⟩))

theorem gaussVar_mem_gaussExtensionField (Z : LaterGaussExtension Y) (i : Fin Z.m) : Z.b i ∈ gaussExtensionField Z :=
  (le_sup_right : _ ≤ gaussExtensionField Z) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)

theorem variables_mem_gaussExtensionField (Z : LaterGaussExtension Y) (i : Fin (Z.m + 1)) : BallDynamics.allVars Z i ∈ gaussExtensionField Z := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [BallDynamics.allVars] using radiusVar_mem_gaussExtensionField Z
  · simpa [BallDynamics.allVars] using gaussVar_mem_gaussExtensionField Z j

theorem extensionValuation_apply (Z : LaterGaussExtension Y) (x : gaussExtensionField Z) : extensionValuation Z x = ‖(x : Ω)‖₊ := by
  simp [extensionValuation, restrictValuation, NormedField.valuation_apply]

theorem mem_extensionValuation_integer_iff (Z : LaterGaussExtension Y) (x : gaussExtensionField Z) : x ∈ (extensionValuation Z).integer ↔ ‖(x : Ω)‖ ≤ 1 := by
  rw [Valuation.mem_integer_iff, extensionValuation_apply, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]

theorem norm_le_one_of_mem_ring {L : IntermediateField k Ω} (Ch : ValuationChart (normValuation Ω) L) {x : Ω} (hx : x ∈ Ch.R) : ‖x‖ ≤ 1 := by
  obtain ⟨B, hB, hR⟩ := Ch.aff
  have h : x ∈ localizationAtCenter (normValuation Ω) B := by rw [← hR]; exact hx
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := h
  have hg1 := hB.2.1 g hg
  rw [NormedField.valuation_apply] at hg1 h1
  have hg1' : ‖g‖ ≤ 1 := by exact_mod_cast hg1
  have h1' : ‖h‖ = 1 := by rw [← coe_nnnorm, h1, NNReal.coe_one]
  rw [norm_div, h1', div_one]; exact hg1'

noncomputable def chartSubringToInteger (Z : LaterGaussExtension Y) (Ch : ValuationChart (normValuation Ω) K) : chartSubring Ch →+* (extensionValuation Z).integer :=
  ((IntermediateField.inclusion (le_gaussExtensionField Z)).toRingHom.comp (chartSubring Ch).subtype).codRestrict (extensionValuation Z).integer
    fun b => (mem_extensionValuation_integer_iff Z _).2 (norm_le_one_of_mem_ring Ch b.2)

theorem coe_chartSubringToInteger (Z : LaterGaussExtension Y) (Ch : ValuationChart (normValuation Ω) K) (b : chartSubring Ch) :
    (((chartSubringToInteger Z Ch b : (extensionValuation Z).integer) : gaussExtensionField Z) : Ω) = ((b : K) : Ω) := rfl

noncomputable def inclusionPoint (Z : LaterGaussExtension Y) : (extensionValuation Z).integer →+* Ω :=
  (algebraMap (gaussExtensionField Z) Ω).comp (extensionValuation Z).integer.subtype

theorem inclusionPoint_apply (Z : LaterGaussExtension Y) (r : (extensionValuation Z).integer) : inclusionPoint Z r = ((r : gaussExtensionField Z) : Ω) := rfl

theorem nnnorm_inclusionPoint (Z : LaterGaussExtension Y) (r : (extensionValuation Z).integer) : ‖inclusionPoint Z r‖₊ = extensionValuation Z (r : gaussExtensionField Z) := (extensionValuation_apply Z r).symm

noncomputable def divPushedVar (Z : LaterGaussExtension Y) (ν : K) (hν : ‖(ν : Ω)‖ ≤ ‖Y.u‖) : (extensionValuation Z).integer :=
  ⟨IntermediateField.inclusion (le_gaussExtensionField Z) ν / ⟨Y.u, radiusVar_mem_gaussExtensionField Z⟩, (mem_extensionValuation_integer_iff Z _).2 (by
    have hu : Y.u ≠ 0 := by
      intro h0; have := normValuation_distinguishedVar Y; rw [h0, map_zero] at this; exact (ne_of_lt Y.ru_pos) this
    show ‖(ν : Ω) / Y.u‖ ≤ 1
    rw [norm_div]; exact div_le_one_of_le₀ hν (norm_nonneg _))⟩

theorem coe_integer_eq_div_radiusVar (Z : LaterGaussExtension Y) (ν : K) (hν : ‖(ν : Ω)‖ ≤ ‖Y.u‖) :
    (((divPushedVar Z ν hν : (extensionValuation Z).integer) : gaussExtensionField Z) : Ω) = (ν : Ω) / Y.u := rfl

noncomputable def scaleVarsMap (Z : LaterGaussExtension Y) (Ch : ValuationChart (normValuation Ω) K) (e : ℕ) (w : (extensionValuation Z).integer) :
    MvPolynomial (Fin e) (chartSubring Ch) →+* MvPolynomial (Fin e) (extensionValuation Z).integer :=
  eval₂Hom (C.comp (chartSubringToInteger Z Ch)) fun i => C w * MvPolynomial.X i

theorem evalPoint_comp_scaleVarsMap (Z : LaterGaussExtension Y) (Ch : ValuationChart (normValuation Ω) K) (e : ℕ) (w : (extensionValuation Z).integer) (σ : Fin e → Ω) :
    (evalPoint (inclusionPoint Z) σ).comp (scaleVarsMap Z Ch e w) = evalPoint ((inclusionPoint Z).comp (chartSubringToInteger Z Ch)) fun i => inclusionPoint Z w * σ i := by
  ext <;> simp [evalPoint, scaleVarsMap]

theorem extendedMaximalIdeal_le_comap_scaleVarsMap (Z : LaterGaussExtension Y) (Ch : ValuationChart (normValuation Ω) K) (e : ℕ) (w : (extensionValuation Z).integer) :
    extendedMaximalIdeal (restrictValuation (normValuation Ω) K) (chartSubring Ch) e ≤ (extendedMaximalIdeal (extensionValuation Z) (extensionValuation Z).integer e).comap (scaleVarsMap Z Ch e w) := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨r, hr, rfl⟩
  refine Ideal.subset_span ⟨chartSubringToInteger Z Ch r, ?_, by simp [scaleVarsMap]⟩
  rw [extensionValuation_apply]
  have : restrictValuation (normValuation Ω) K (r : K) = ‖((r : K) : Ω)‖₊ := by simp [restrictValuation, NormedField.valuation_apply]
  rw [this] at hr
  exact hr

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HenselianFunctions

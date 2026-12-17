import Desingularization.SemistableReduction.StableCharts.NormPreservingSpecialization
import Desingularization.SemistableReduction.EquivariantFamilies.PolynomialApproximation
import Desingularization.SemistableReduction.EquivariantFamilies.MaximalIdealMvPolynomial
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions.HenselianExtensionFunction
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization

theorem isHenselianFunctionWithResidue_comp (hB : Desingularization.HenselianFunctions.HenselianFunctionClosureProperties.{u}) {A B : Type u} [CommRing A] [CommRing B] {F : Type u} [NormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] (I : Ideal A) (J : Ideal B) (φ : B →+* A)
    (hJ : J ≤ I.comap φ) (g : (B →+* F) → F) (b : B) (hg : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue J g b) :
    Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue I (fun π => g (π.comp φ)) (φ b) := by
  have hc := hB.2.2.2 A F I
  have hR := hB.2.1 A F I
  refine (hc B J (fun π => π.comp φ) ((Ideal.Quotient.mk I).comp φ) ?_ ?_).2 g b (φ b) hg rfl
  · intro b' a' hab
    exact hR.2.2.1 _ _ _ (hR.1 (φ b')) (Ideal.Quotient.eq.1 hab.symm)
  · intro b' hb'
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hJ hb')

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

noncomputable abbrev parameterGaussField (Z : LaterGaussExtension Y) : IntermediateField k Ω := adjoinTuple (adjoinTuple K ![Y.u]) Z.b

noncomputable abbrev restrictedValuation (Z : LaterGaussExtension Y) : Valuation (parameterGaussField Z) ℝ≥0 := Desingularization.restrict (normValuation Ω) (parameterGaussField Z)

theorem le_parameterGaussField (Z : LaterGaussExtension Y) : K ≤ parameterGaussField Z := le_trans le_sup_left le_sup_left

theorem parameter_mem_parameterGaussField (Z : LaterGaussExtension Y) : Y.u ∈ parameterGaussField Z :=
  (le_sup_left : adjoinTuple K ![Y.u] ≤ _) ((le_sup_right : _ ≤ adjoinTuple K ![Y.u])
    (IntermediateField.subset_adjoin k _ ⟨0, by simp⟩))

theorem gaussVariables_mem_parameterGaussField (Z : LaterGaussExtension Y) (i : Fin Z.m) : Z.b i ∈ parameterGaussField Z :=
  (le_sup_right : _ ≤ parameterGaussField Z) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)

theorem variables_mem_parameterGaussField (Z : LaterGaussExtension Y) (i : Fin (Z.m + 1)) : TowerExtensions.parameterAndGaussVariables Z i ∈ parameterGaussField Z := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [TowerExtensions.parameterAndGaussVariables] using parameter_mem_parameterGaussField Z
  · simpa [TowerExtensions.parameterAndGaussVariables] using gaussVariables_mem_parameterGaussField Z j

theorem restrictedValuation_apply (Z : LaterGaussExtension Y) (x : parameterGaussField Z) : restrictedValuation Z x = ‖(x : Ω)‖₊ := by
  simp [restrictedValuation, Desingularization.restrict, NormedField.valuation_apply]

theorem mem_restrictedValuation_integer_iff (Z : LaterGaussExtension Y) (x : parameterGaussField Z) : x ∈ (restrictedValuation Z).integer ↔ ‖(x : Ω)‖ ≤ 1 := by
  rw [Valuation.mem_integer_iff, restrictedValuation_apply, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]

theorem norm_le_one_of_mem_localRing {L : IntermediateField k Ω} (Ch : MonomialChart (normValuation Ω) L) {x : Ω} (hx : x ∈ Ch.R) : ‖x‖ ≤ 1 := by
  obtain ⟨B, hB, hR⟩ := Ch.aff
  have h : x ∈ localizationSetAtCenter (normValuation Ω) B := by rw [← hR]; exact hx
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := h
  have hg1 := hB.2.1 g hg
  rw [NormedField.valuation_apply] at hg1 h1
  have hg1' : ‖g‖ ≤ 1 := by exact_mod_cast hg1
  have h1' : ‖h‖ = 1 := by rw [← coe_nnnorm, h1, NNReal.coe_one]
  rw [norm_div, h1', div_one]; exact hg1'

noncomputable def chartSubringToInteger (Z : LaterGaussExtension Y) (Ch : MonomialChart (normValuation Ω) K) : chartSubring Ch →+* (restrictedValuation Z).integer :=
  ((IntermediateField.inclusion (le_parameterGaussField Z)).toRingHom.comp (chartSubring Ch).subtype).codRestrict (restrictedValuation Z).integer
    fun b => (mem_restrictedValuation_integer_iff Z _).2 (norm_le_one_of_mem_localRing Ch b.2)

theorem coe_chartSubringToInteger (Z : LaterGaussExtension Y) (Ch : MonomialChart (normValuation Ω) K) (b : chartSubring Ch) :
    (((chartSubringToInteger Z Ch b : (restrictedValuation Z).integer) : parameterGaussField Z) : Ω) = ((b : K) : Ω) := rfl

noncomputable def identityPoint (Z : LaterGaussExtension Y) : (restrictedValuation Z).integer →+* Ω :=
  (algebraMap (parameterGaussField Z) Ω).comp (restrictedValuation Z).integer.subtype

theorem identityPoint_apply (Z : LaterGaussExtension Y) (r : (restrictedValuation Z).integer) : identityPoint Z r = ((r : parameterGaussField Z) : Ω) := rfl

theorem nnnorm_identityPoint (Z : LaterGaussExtension Y) (r : (restrictedValuation Z).integer) : ‖identityPoint Z r‖₊ = restrictedValuation Z (r : parameterGaussField Z) := (restrictedValuation_apply Z r).symm

noncomputable def divParameterInteger (Z : LaterGaussExtension Y) (ν : K) (hν : ‖(ν : Ω)‖ ≤ ‖Y.u‖) : (restrictedValuation Z).integer :=
  ⟨IntermediateField.inclusion (le_parameterGaussField Z) ν / ⟨Y.u, parameter_mem_parameterGaussField Z⟩, (mem_restrictedValuation_integer_iff Z _).2 (by
    have hu : Y.u ≠ 0 := by
      intro h0; have := normValuation_parameter Y; rw [h0, map_zero] at this; exact (ne_of_lt Y.ru_pos) this
    show ‖(ν : Ω) / Y.u‖ ≤ 1
    rw [norm_div]; exact div_le_one_of_le₀ hν (norm_nonneg _))⟩

theorem coe_divParameterInteger (Z : LaterGaussExtension Y) (ν : K) (hν : ‖(ν : Ω)‖ ≤ ‖Y.u‖) :
    (((divParameterInteger Z ν hν : (restrictedValuation Z).integer) : parameterGaussField Z) : Ω) = (ν : Ω) / Y.u := rfl

noncomputable def scaledVariablesHom (Z : LaterGaussExtension Y) (Ch : MonomialChart (normValuation Ω) K) (e : ℕ) (w : (restrictedValuation Z).integer) :
    MvPolynomial (Fin e) (chartSubring Ch) →+* MvPolynomial (Fin e) (restrictedValuation Z).integer :=
  eval₂Hom (C.comp (chartSubringToInteger Z Ch)) fun i => C w * MvPolynomial.X i

theorem evalPoint_comp_scaledVariablesHom (Z : LaterGaussExtension Y) (Ch : MonomialChart (normValuation Ω) K) (e : ℕ) (w : (restrictedValuation Z).integer) (σ : Fin e → Ω) :
    (Desingularization.HenselianFunctions.evalPoint (identityPoint Z) σ).comp (scaledVariablesHom Z Ch e w) = Desingularization.HenselianFunctions.evalPoint ((identityPoint Z).comp (chartSubringToInteger Z Ch)) fun i => identityPoint Z w * σ i := by
  ext <;> simp [Desingularization.HenselianFunctions.evalPoint, scaledVariablesHom]

theorem maximalIdealMvPolynomial_le_comap_scaledVariablesHom (Z : LaterGaussExtension Y) (Ch : MonomialChart (normValuation Ω) K) (e : ℕ) (w : (restrictedValuation Z).integer) :
    Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (chartSubring Ch) e ≤ (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (restrictedValuation Z) (restrictedValuation Z).integer e).comap (scaledVariablesHom Z Ch e w) := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨r, hr, rfl⟩
  refine Ideal.subset_span ⟨chartSubringToInteger Z Ch r, ?_, by simp [scaledVariablesHom]⟩
  rw [restrictedValuation_apply]
  have : Desingularization.restrict (normValuation Ω) K (r : K) = ‖((r : K) : Ω)‖₊ := by simp [Desingularization.restrict, NormedField.valuation_apply]
  rw [this] at hr
  exact hr

end Desingularization.SemistableReduction.EquivariantActions.HenselianExtensionFunction

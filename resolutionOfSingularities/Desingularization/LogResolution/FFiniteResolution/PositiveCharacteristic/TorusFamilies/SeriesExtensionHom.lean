import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.BotSubalgebraHom
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ExtOfPthPowerGenerators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtension
universe u
variable {k : Type u} [Field k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ ι : Type}
  (i : K →ₐ[k] K') (v : ι → K') (ψ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K') (w : ι → MvPowerSeries σ K')

noncomputable def fieldRangeCoeffHom : i.fieldRange →+* MvPowerSeries σ K' := ψ.toRingHom.comp i.equivFieldRange.symm.toRingHom

noncomputable def polynomialEvalHom : MvPolynomial ι i.fieldRange →+* MvPowerSeries σ K' := MvPolynomial.eval₂Hom (fieldRangeCoeffHom i ψ) w

variable {i v ψ w}

theorem constantCoeff_polynomialEvalHom (hψ : ∀ f, constantCoeff (ψ f) = i f) (hw : ∀ a, constantCoeff (w a) = v a)
    (p : MvPolynomial ι i.fieldRange) : constantCoeff (polynomialEvalHom i ψ w p) = MvPolynomial.aeval v p := by
  rw [polynomialEvalHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.hom_eval₂, MvPolynomial.aeval_def]
  congr 1
  · refine RingHom.ext fun a => ?_
    simp only [fieldRangeCoeffHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hψ]
    have := i.equivFieldRange_apply_coe (i.equivFieldRange.symm a)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  · funext a; simp [hw]

theorem isUnit_polynomialEvalHom (hv : AlgebraicIndependent i.fieldRange v) (hψ : ∀ f, constantCoeff (ψ f) = i f)
    (hw : ∀ a, constantCoeff (w a) = v a) (y : nonZeroDivisors (MvPolynomial ι i.fieldRange)) :
    IsUnit (polynomialEvalHom i ψ w y) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_polynomialEvalHom hψ hw, isUnit_iff_ne_zero]
  intro h0
  have hinj := algebraicIndependent_iff_injective_aeval.1 hv
  have : (y : MvPolynomial ι i.fieldRange) = 0 := hinj (by rw [h0, map_zero])
  exact nonZeroDivisors.coe_ne_zero y this

end

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ ι : Type}
  {i : K →ₐ[k] K'} {v : ι → K'} {ψ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K'} {w : ι → MvPowerSeries σ K'}

theorem mem_adjoin_fieldRange_of_adjoin_eq_top (htop : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) (y : K') :
    y ∈ IntermediateField.adjoin i.fieldRange (Set.range v) := by
  have h : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤
      (IntermediateField.adjoin i.fieldRange (Set.range v)).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
      have hf : i f ∈ i.fieldRange := ⟨f, rfl⟩
      have := (IntermediateField.adjoin i.fieldRange (Set.range v)).algebraMap_mem (⟨i f, hf⟩ : i.fieldRange)
      exact this
    · rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
      exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
  exact h (htop ▸ IntermediateField.mem_top)

variable (hv : AlgebraicIndependent i.fieldRange v)
  (htop : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤)
  (hψ : ∀ f, constantCoeff (ψ f) = i f) (hw : ∀ a, constantCoeff (w a) = v a)

noncomputable def toRationalFunctions : K' →+* FractionRing (MvPolynomial ι i.fieldRange) where
  toFun y := hv.reprField ⟨y, mem_adjoin_fieldRange_of_adjoin_eq_top htop y⟩
  map_one' := by rw [← map_one hv.reprField]; rfl
  map_mul' x y := by rw [← map_mul]; rfl
  map_zero' := by rw [← map_zero hv.reprField]; rfl
  map_add' x y := by rw [← map_add]; rfl

noncomputable def seriesExtensionHom : K' →+* MvPowerSeries σ K' :=
  (IsLocalization.lift (M := nonZeroDivisors (MvPolynomial ι i.fieldRange))
    (S := FractionRing (MvPolynomial ι i.fieldRange)) (isUnit_polynomialEvalHom hv hψ hw)).comp (toRationalFunctions hv htop)

theorem toRationalFunctions_eq_algebraMap_of_eq_aeval (p : MvPolynomial ι i.fieldRange) (y : K') (hy : y = MvPolynomial.aeval v p) :
    toRationalFunctions hv htop y = algebraMap _ _ p := by
  have : (⟨y, mem_adjoin_fieldRange_of_adjoin_eq_top htop y⟩ : IntermediateField.adjoin i.fieldRange (Set.range v)) =
      hv.aevalEquivField (algebraMap _ _ p) :=
    Subtype.ext (by rw [AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe, hy])
  change hv.reprField _ = _
  rw [this]
  exact hv.aevalEquivField.symm_apply_apply _

theorem seriesExtensionHom_eq_polynomialEvalHom_of_eq_aeval (p : MvPolynomial ι i.fieldRange) (y : K') (hy : y = MvPolynomial.aeval v p) :
    seriesExtensionHom hv htop hψ hw y = polynomialEvalHom i ψ w p := by
  rw [seriesExtensionHom, RingHom.comp_apply, toRationalFunctions_eq_algebraMap_of_eq_aeval hv htop p y hy, IsLocalization.lift_eq]

theorem seriesExtensionHom_apply_fieldHom (f : K) : seriesExtensionHom hv htop hψ hw (i f) = ψ f := by
  rw [seriesExtensionHom_eq_polynomialEvalHom_of_eq_aeval hv htop hψ hw (MvPolynomial.C (i.equivFieldRange f)) (i f) (by simp), polynomialEvalHom,
    MvPolynomial.eval₂Hom_C, fieldRangeCoeffHom]
  simp

theorem seriesExtensionHom_apply_generator (a : ι) : seriesExtensionHom hv htop hψ hw (v a) = w a := by
  rw [seriesExtensionHom_eq_polynomialEvalHom_of_eq_aeval hv htop hψ hw (MvPolynomial.X a) (v a) (by simp), polynomialEvalHom, MvPolynomial.eval₂Hom_X']

theorem constantCoeff_seriesExtensionHom (y : K') : constantCoeff (seriesExtensionHom hv htop hψ hw y) = y := by
  have hcomp : (constantCoeff : MvPowerSeries σ K' →+* K').comp
      (IsLocalization.lift (M := nonZeroDivisors (MvPolynomial ι i.fieldRange))
        (S := FractionRing (MvPolynomial ι i.fieldRange)) (isUnit_polynomialEvalHom hv hψ hw)) =
      IsFractionRing.lift (algebraicIndependent_iff_injective_aeval.1 hv) := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial ι i.fieldRange)) (RingHom.ext fun p => ?_)
    simp only [RingHom.comp_apply, IsLocalization.lift_eq]
    rw [constantCoeff_polynomialEvalHom hψ hw, IsFractionRing.lift_algebraMap]; rfl
  have := congrArg (fun g : FractionRing (MvPolynomial ι i.fieldRange) →+* K' => g (toRationalFunctions hv htop y)) hcomp
  simp only [RingHom.comp_apply] at this
  rw [seriesExtensionHom, RingHom.comp_apply, this]
  exact hv.lift_reprField ⟨y, mem_adjoin_fieldRange_of_adjoin_eq_top htop y⟩

end

theorem exists_isConstantCoeffSection_extending {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ ι : Type} (i : K →ₐ[k] K')
    (v : ι → K') (ψ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K') (w : ι → MvPowerSeries σ K') :
    AlgebraicIndependent i.fieldRange v → IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤ →
    (∀ f, constantCoeff (ψ f) = i f) → (∀ a, constantCoeff (w a) = v a) →
    ∃ τ : PowerSeriesHom k K' σ, IsConstantCoeffSection τ ∧ (∀ f, τ (i f) = ψ f) ∧ ∀ a, τ (v a) = w a := by
  intro hv htop hψ hw
  exact ⟨{ seriesExtensionHom hv htop hψ hw with commutes' := Desingularization.LogResolution.FFiniteRings.PDegree.map_algebraMap_bot _ }, fun y => constantCoeff_seriesExtensionHom hv htop hψ hw y,
    fun f => seriesExtensionHom_apply_fieldHom hv htop hψ hw f, fun a => seriesExtensionHom_apply_generator hv htop hψ hw a⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtension

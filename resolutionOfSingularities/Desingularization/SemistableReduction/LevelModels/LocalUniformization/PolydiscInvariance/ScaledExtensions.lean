import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.MonicRootData
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ScaledBallCarried
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K'] [Algebra k K']

theorem aevalEquivField_X (L : IntermediateField k K') (v : K') (hv : AlgebraicIndependent L ![v]) :
    hv.aevalEquivField (algebraMap (MvPolynomial (Fin 1) L) _ (MvPolynomial.X 0)) =
      ⟨v, IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩⟩ := by
  ext; simp

theorem aevalEquivField_C (L : IntermediateField k K') (v : K') (hv : AlgebraicIndependent L ![v]) (a : L) :
    (hv.aevalEquivField (algebraMap (MvPolynomial (Fin 1) L) _ (MvPolynomial.C a)) : K') = a := by
  simp

theorem ringHom_ext_of_adjoin_eq_top (L : IntermediateField k K') (v : K') (hv : AlgebraicIndependent L ![v])
    (htop : IntermediateField.adjoin L (Set.range ![v]) = ⊤) {R : Type*} [CommRing R] (ρ₁ ρ₂ : K' →+* R)
    (h1 : ∀ a : L, ρ₁ a = ρ₂ a) (h2 : ρ₁ v = ρ₂ v) : ρ₁ = ρ₂ := by
  ext y
  have hy : y ∈ IntermediateField.adjoin L (Set.range ![v]) := by rw [htop]; trivial
  obtain ⟨z, hz⟩ := hv.aevalEquivField.surjective ⟨y, hy⟩
  have hy' : y = (hv.aevalEquivField z : K') := by rw [hz]
  let e : FractionRing (MvPolynomial (Fin 1) L) →+* K' :=
    (IntermediateField.adjoin L (Set.range ![v])).val.toRingHom.comp hv.aevalEquivField.toAlgHom.toRingHom
  have he1 : ∀ a : L, e (algebraMap (MvPolynomial (Fin 1) L) (FractionRing (MvPolynomial (Fin 1) L)) (MvPolynomial.C a)) = (a : K') := fun a => aevalEquivField_C L v hv a
  have he2 : e (algebraMap (MvPolynomial (Fin 1) L) (FractionRing (MvPolynomial (Fin 1) L)) (MvPolynomial.X 0)) = v := by
    show (hv.aevalEquivField (algebraMap (MvPolynomial (Fin 1) L) _ (MvPolynomial.X 0)) : K') = v
    rw [aevalEquivField_X]
  have : ρ₁.comp e = ρ₂.comp e := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin 1) L))
    apply MvPolynomial.ringHom_ext
    · intro a
      show ρ₁ (e (algebraMap (MvPolynomial (Fin 1) L) (FractionRing (MvPolynomial (Fin 1) L)) (MvPolynomial.C a))) = ρ₂ (e (algebraMap (MvPolynomial (Fin 1) L) (FractionRing (MvPolynomial (Fin 1) L)) (MvPolynomial.C a)))
      rw [he1]; exact h1 a
    · intro j
      fin_cases j
      show ρ₁ (e (algebraMap (MvPolynomial (Fin 1) L) (FractionRing (MvPolynomial (Fin 1) L)) (MvPolynomial.X 0))) = ρ₂ (e (algebraMap (MvPolynomial (Fin 1) L) (FractionRing (MvPolynomial (Fin 1) L)) (MvPolynomial.X 0)))
      rw [he2]; exact h2
  rw [hy']
  exact congrArg (fun F => F z) this

theorem exists_ringHom_extension_of_isUnit_eval (L : IntermediateField k K') (v : K') (hv : AlgebraicIndependent L ![v])
    (htop : IntermediateField.adjoin L (Set.range ![v]) = ⊤) {R : Type*} [CommRing R] (ψL : L →+* R) (w : R)
    (hu : ∀ p : MvPolynomial (Fin 1) L, p ≠ 0 → IsUnit (MvPolynomial.eval₂ ψL (fun _ => w) p)) :
    ∃ ψ : K' →+* R, (∀ a : L, ψ a = ψL a) ∧ ψ v = w := by
  classical
  set Adj := IntermediateField.adjoin L (Set.range ![v])
  let φ := MvPolynomial.eval₂Hom ψL (fun _ : Fin 1 => w)
  have hU : ∀ y : nonZeroDivisors (MvPolynomial (Fin 1) L), IsUnit (φ y) :=
    fun y => hu y (nonZeroDivisors.coe_ne_zero y)
  let lf : FractionRing (MvPolynomial (Fin 1) L) →+* R := IsLocalization.lift hU
  let toAdj : K' →+* Adj :=
    { toFun := fun y => ⟨y, by rw [htop]; trivial⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let eK : K' →+* FractionRing (MvPolynomial (Fin 1) L) := hv.aevalEquivField.symm.toRingEquiv.toRingHom.comp toAdj
  have hC : ∀ a : L, eK (a : K') = algebraMap (MvPolynomial (Fin 1) L) _ (MvPolynomial.C a) := by
    intro a
    apply hv.aevalEquivField.injective
    show hv.aevalEquivField (hv.aevalEquivField.symm (toAdj a)) = _
    rw [AlgEquiv.apply_symm_apply]
    ext; rw [aevalEquivField_C]; rfl
  have hX : eK v = algebraMap (MvPolynomial (Fin 1) L) _ (MvPolynomial.X 0) := by
    apply hv.aevalEquivField.injective
    show hv.aevalEquivField (hv.aevalEquivField.symm (toAdj v)) = _
    rw [AlgEquiv.apply_symm_apply, aevalEquivField_X]; rfl
  refine ⟨lf.comp eK, fun a => ?_, ?_⟩
  · rw [RingHom.comp_apply, hC]
    simp [lf, φ]
  · rw [RingHom.comp_apply, hX]
    simp [lf, φ]

variable {K : Type u} [Field K] [Algebra k K] {σ : Type}

theorem adjoin_fieldRange_eq_top {i : K →ₐ[k] K'} {v : K'} (H : IsPurelyTranscendentalBy i ![v]) :
    IntermediateField.adjoin i.fieldRange (Set.range ![v]) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hy : y ∈ IntermediateField.adjoin k (Set.range i ∪ Set.range ![v]) := by rw [H.2]; trivial
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range ![v]) ≤
      (IntermediateField.adjoin i.fieldRange (Set.range ![v])).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    change z ∈ IntermediateField.adjoin (↥i.fieldRange) (Set.range ![v])
    rcases hz with ⟨f, rfl⟩ | hz
    · have hm : i f ∈ i.fieldRange := AlgHom.mem_fieldRange.2 ⟨f, rfl⟩
      have h1 := IntermediateField.algebraMap_mem (IntermediateField.adjoin i.fieldRange (Set.range ![v])) ⟨i f, hm⟩
      have h2 : (algebraMap i.fieldRange K' ⟨i f, hm⟩) = i f := rfl
      rw [h2] at h1
      exact h1
    · exact IntermediateField.subset_adjoin (↥i.fieldRange) (Set.range ![v]) hz
  exact hle hy

theorem exists_isScaledExtension (q : PowerSeriesHom vk K σ) (hq : IsDeformationMap q) (i : K →ₐ[k] K') (v : K') (H : IsPurelyTranscendentalBy i ![v]) :
    ∃ ψ : PowerSeriesHom vk K' σ, IsScaledExtension i v q ψ := by
  classical
  set L := i.fieldRange
  let ψ₀ : K →+* MvPowerSeries σ K' :=
    (rescale (fun _ => v)).comp ((MvPowerSeries.map (i : K →+* K')).comp (q : K →+* MvPowerSeries σ K))
  have hψ₀ : ∀ f, ψ₀ f = rescale (fun _ => v) (MvPowerSeries.map (i : K →+* K') (q f)) := fun f => rfl
  have hcc0 : ∀ f, constantCoeff (ψ₀ f) = i f := by
    intro f
    rw [hψ₀, constantCoeff_rescale, ← coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_map,
      coeff_zero_eq_constantCoeff_apply, hq f]; rfl
  have hmem : ∀ f, i f ∈ L := fun f => AlgHom.mem_fieldRange.2 ⟨f, rfl⟩
  let toR : L →+* i.range :=
    { toFun := fun a => ⟨a.1, by rw [← AlgHom.fieldRange_toSubalgebra]; exact a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let e : L →+* K := (AlgEquiv.ofInjectiveField i).symm.toRingEquiv.toRingHom.comp toR
  let ψL : L →+* MvPowerSeries σ K' := ψ₀.comp e
  have he : ∀ f, e ⟨i f, hmem f⟩ = f := by
    intro f
    show (AlgEquiv.ofInjectiveField i).symm (toR ⟨i f, hmem f⟩) = f
    rw [AlgEquiv.symm_apply_eq]; rfl
  have hψL : ∀ f, ψL ⟨i f, hmem f⟩ = ψ₀ f := by
    intro f; show ψ₀ (e _) = ψ₀ f; rw [he]
  have hccL : ∀ a : L, constantCoeff (ψL a) = (a : K') := by
    rintro ⟨a, ha⟩
    obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 ha
    rw [hψL, hcc0]
  have hu : ∀ p : MvPolynomial (Fin 1) L, p ≠ 0 → IsUnit (MvPolynomial.eval₂ ψL (fun _ => C v) p) := by
    intro p hp
    rw [MvPowerSeries.isUnit_iff_constantCoeff, MvPolynomial.eval₂_comp_left]
    have h1 : (constantCoeff : MvPowerSeries σ K' →+* K').comp ψL = algebraMap L K' := RingHom.ext hccL
    rw [h1]
    have h2 : ((constantCoeff : MvPowerSeries σ K' →+* K') ∘ fun _ : Fin 1 => (C v : MvPowerSeries σ K')) = ![v] := by
      funext j; fin_cases j; simp
    rw [h2]
    have := (algebraicIndependent_iff_injective_aeval.1 H.1).ne hp
    rw [map_zero] at this
    exact isUnit_iff_ne_zero.2 this
  obtain ⟨ψr, hψr1, hψr2⟩ := exists_ringHom_extension_of_isUnit_eval L v H.1 (adjoin_fieldRange_eq_top H) ψL (C v) hu
  have hψri : ∀ f, ψr (i f) = ψ₀ f := fun f => by
    have := hψr1 ⟨i f, hmem f⟩
    rw [hψL] at this; exact this
  let ψ : PowerSeriesHom vk K' σ :=
    { toRingHom := ψr
      commutes' := by
        intro c
        have : algebraMap k K' c = i (algebraMap k K c) := (i.commutes c).symm
        show ψr (algebraMap k K' c) = algebraMap k (MvPowerSeries σ K') c
        rw [this, hψri, hψ₀, q.commutes, MvPowerSeries.algebraMap_apply, MvPowerSeries.map_C, rescale_C,
          MvPowerSeries.algebraMap_apply]
        simp }
  refine ⟨ψ, ?_, ?_, hψr2⟩
  · intro y
    have := ringHom_ext_of_adjoin_eq_top L v H.1 (adjoin_fieldRange_eq_top H) ((constantCoeff : MvPowerSeries σ K' →+* K').comp ψr) (RingHom.id K')
      (fun a => by rw [RingHom.comp_apply, hψr1, hccL]; rfl) (by rw [RingHom.comp_apply, hψr2, constantCoeff_C]; rfl)
    exact congrArg (fun F => F y) this
  · intro f d
    show coeff d (ψr (i f)) = _
    rw [hψri, hψ₀, coeff_rescale_const, MvPowerSeries.coeff_map]; rfl

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ScaledBallCarried

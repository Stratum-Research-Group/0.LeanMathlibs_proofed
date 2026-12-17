import Foliation.Curves.LocalToGlobal.DerivationExtensionBasics
import Foliation.CodimOne.CurvesInputs.LiftAndMonomialDerivations
import Foliation.CodimOne.CurvesInputs.TowerCoordinatesAlgebraicallyIndependent
import Foliation.Curves.Local.Derivations.DerivationsOnTranscendenceBasis
import Foliation.Algebra.DerivationAlgebraicExtension
import Foliation.CodimOne.CurvesInputs.StandardRingHypotheses
import Foliation.CodimOne.CurvesInputs.ChartConstantInValueGroup
import Foliation.CodimOne.CurvesInputs.EvaluationOnSharpRing
namespace Foliation.CodimOne.CurvesInputs end Foliation.CodimOne.CurvesInputs

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.BoundedCase CoordinateDerivation CodimOne.CurvesInputs StrictHenselianSetting DerivationExtension

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

section

variable {S : StrictHenselianSetting k Ω E}

def _root_.Foliation.CodimOne.CurvesInputs.derivationKernelField (θ : Derivation k E E) : IntermediateField k E where
  carrier := {a | θ a = 0}
  mul_mem' := by
    intro a b (ha : θ a = 0) (hb : θ b = 0)
    show θ (a * b) = 0
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  add_mem' := by
    intro a b (ha : θ a = 0) (hb : θ b = 0)
    show θ (a + b) = 0
    rw [map_add, ha, hb, add_zero]
  algebraMap_mem' := fun c => Derivation.map_algebraMap θ c
  inv_mem' := by
    intro a (ha : θ a = 0)
    show θ a⁻¹ = 0
    rw [Derivation.leibniz_inv, ha, smul_zero]

theorem _root_.Foliation.CodimOne.CurvesInputs.derivation_eq_zero_on_adjoin (θ : Derivation k E E) {s : Set E} (hs : ∀ x ∈ s, θ x = 0) :
    ∀ a ∈ IntermediateField.adjoin k s, θ a = 0 := fun a ha =>
  (IntermediateField.adjoin_le_iff.2 (fun x hx => (hs x hx : x ∈ CodimOne.CurvesInputs.derivationKernelField θ)) : IntermediateField.adjoin k s ≤ CodimOne.CurvesInputs.derivationKernelField θ) ha

theorem _root_.Foliation.CodimOne.CurvesInputs.isIntegral_of_intermediateField_le {F F' : IntermediateField k E} (h : F ≤ F') {a : E} (ha : IsIntegral F a) :
    IsIntegral F' a := by
  have := IsIntegral.map_of_comp_eq (IntermediateField.inclusion h).toRingHom (RingHom.id E) (by ext x; rfl) ha
  simpa using this

section Base
variable (hS : S.IsStandardRings)
include hS

theorem _root_.Foliation.CodimOne.CurvesInputs.residueCoordLift_mem_liftFieldAlgClosure' (p : S.CoordIndex) : S.residueCoordLift p ∈ S.liftFieldAlgClosure :=
  ⟨hS.kummerNormalization_le (CodimOne.CurvesInputs.O_le_Osharp hS (residueCoordLift_mem_O_and_inv_mem_O hS p).1),
    isAlgebraic_algebraMap (⟨S.residueCoordLift p, IntermediateField.subset_adjoin k _ ⟨p, rfl⟩⟩ : S.liftField)⟩

theorem _root_.Foliation.CodimOne.CurvesInputs.up_residueCoord_eq_residueCoordLift_of_coefficientFieldLifts (hL1 : CoefficientFieldLifts S) (p : S.CoordIndex) : S.residueEvalInv (S.residueCoord p) = S.residueCoordLift p := by
  rw [← ev_residueCoordLift_eq_residueCoord hS p]; exact CodimOne.CurvesInputs.up_ev_of_mem_liftFieldAlgClosure' hS hL1 (residueCoordLift_mem_liftFieldAlgClosure' hS p)

theorem _root_.Foliation.CodimOne.CurvesInputs.exists_isCoordDerivation (p : S.CoordIndex) : ∃ θ, S.IsCoordDerivation p θ := by
  have : CharZero k := hS.charZero
  set Ea := IntermediateField.adjoin k (Set.range S.residueCoord) with hEa
  have hEL : Ea ≤ algClosureInCompletion S.residueField := IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨p', rfl⟩; exact residueCoord_mem_Ka hS p')
  letI : Algebra Ea (algClosureInCompletion S.residueField) := algebraOfIntermediateFieldLE hEL
  let v : S.CoordIndex → algClosureInCompletion S.residueField := fun p' =>
    if p = p' then (if p.isLeft then ⟨S.residueCoord p, residueCoord_mem_Ka hS p⟩ else 1) else 0
  obtain ⟨D0, hD0⟩ := Local.Derivations.exists_derivation_adjoin_algebraicIndependent (algebraicIndependent_residueCoord_of_isStdRg hS) (algClosureInCompletion S.residueField) hEL v
  haveI : IsScalarTower k Ea (algClosureInCompletion S.residueField) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : CharZero Ea := charZero_of_injective_algebraMap (algebraMap k Ea).injective
  have hLalg := ka_le_relAlgClosure_adjoin_residueCoord_of_isStdRg hS
  haveI : Algebra.IsAlgebraic Ea (algClosureInCompletion S.residueField) := by
    constructor
    intro a
    have hint : IsIntegral Ea (a : Ω) := (mem_relAlgClosure_iff Ea a).1 (hLalg a.2)
    let f : algClosureInCompletion S.residueField →ₐ[Ea] Ω :=
      { toRingHom := (algClosureInCompletion S.residueField).val.toRingHom
        commutes' := fun _ => rfl }
    exact ((isIntegral_algHom_iff f Subtype.val_injective).1 hint).isAlgebraic
  obtain ⟨D', hD', -⟩ := Algebra.derivationExtendsUniquelyAlgebraic k Ea (algClosureInCompletion S.residueField) (algClosureInCompletion S.residueField) D0
  refine ⟨D', fun p' s hs => ?_⟩
  have hsE : s = algebraMap Ea (algClosureInCompletion S.residueField) ⟨S.residueCoord p', IntermediateField.subset_adjoin k _ ⟨p', rfl⟩⟩ :=
    Subtype.ext hs
  have := congrArg (fun D : Derivation k Ea (algClosureInCompletion S.residueField) =>
    D ⟨S.residueCoord p', IntermediateField.subset_adjoin k _ ⟨p', rfl⟩⟩) hD'
  simp only [Derivation.compAlgebraMap_apply] at this
  rw [hsE, this, hD0 p']
  simp only [v]
  split_ifs <;> rfl

theorem _root_.Foliation.CodimOne.CurvesInputs.coordDerivation_isCoordDerivation (p : S.CoordIndex) : S.IsCoordDerivation p (S.coordDerivation p) := by
  have hex := exists_isCoordDerivation hS p
  unfold coordDerivation; rw [dif_pos hex]; exact hex.choose_spec

end Base

end

end Foliation.Curves.LocalToGlobal

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.BoundedCase CoordinateDerivation CodimOne.CurvesInputs StrictHenselianSetting DerivationExtension

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

section

variable {S : StrictHenselianSetting k Ω E}

def _root_.Foliation.CodimOne.CurvesInputs.paramCoordBasis (S : StrictHenselianSetting k Ω E) : Fin S.dim ⊕ S.CoordIndex → E := Sum.elim S.regularParams S.residueCoordLift

noncomputable abbrev _root_.Foliation.CodimOne.CurvesInputs.paramCoordField (S : StrictHenselianSetting k Ω E) : IntermediateField k E := IntermediateField.adjoin k (Set.range (CodimOne.CurvesInputs.paramCoordBasis S))

section EBase
variable (hS : S.IsStandardRings) (hL1 : CoefficientFieldLifts S)
include hS hL1

noncomputable def _root_.Foliation.CodimOne.CurvesInputs.evalAlgHom : S.strictHenselization →ₐ[k] Ω where
  toFun h := S.residueEval h
  map_one' := CodimOne.CurvesInputs.ev_one hS
  map_mul' a b := hS.residueEval_mul _ a.2 _ b.2
  map_zero' := CodimOne.CurvesInputs.ev_zero hS
  map_add' a b := hS.residueEval_add _ a.2 _ b.2
  commutes' c := hS.residueEval_algebraMap c

theorem _root_.Foliation.CodimOne.CurvesInputs.residueCoordLift_algebraicIndependent : AlgebraicIndependent k S.residueCoordLift := by
  let cBo : S.CoordIndex → S.strictHenselization := fun p => ⟨S.residueCoordLift p, (residueCoordLift_mem_liftFieldAlgClosure' hS p).1⟩
  have hcomp : (evalAlgHom hS) ∘ cBo = S.residueCoord := funext fun p => (ev_residueCoordLift_eq_residueCoord hS p : S.residueEval (S.residueCoordLift p) = S.residueCoord p)
  have hcBo : AlgebraicIndependent k cBo :=
    AlgebraicIndependent.of_comp (evalAlgHom hS) (by rw [hcomp]; exact algebraicIndependent_residueCoord_of_isStdRg hS)
  exact hcBo.map' (f := S.strictHenselization.val) Subtype.val_injective

theorem _root_.Foliation.CodimOne.CurvesInputs.paramCoordBasis_algebraicIndependent : AlgebraicIndependent k (CodimOne.CurvesInputs.paramCoordBasis S) := by
  have hn : AlgebraicIndependent S.liftField S.regularParams := hL1.2.2.2.2.2.2.1
  refine (residueCoordLift_algebraicIndependent hS hL1).sumElim_of_tower (S := S.liftField) ?_ hn
  rintro _ ⟨p, rfl⟩
  exact ⟨⟨S.residueCoordLift p, IntermediateField.subset_adjoin k _ ⟨p, rfl⟩⟩, rfl⟩

theorem _root_.Foliation.CodimOne.CurvesInputs.n_mem_paramCoordField (i : Fin S.dim) : S.regularParams i ∈ CodimOne.CurvesInputs.paramCoordField S := IntermediateField.subset_adjoin k _ ⟨.inl i, rfl⟩

theorem _root_.Foliation.CodimOne.CurvesInputs.residueCoordLift_mem_paramCoordField (p : S.CoordIndex) : S.residueCoordLift p ∈ CodimOne.CurvesInputs.paramCoordField S := IntermediateField.subset_adjoin k _ ⟨.inr p, rfl⟩

theorem _root_.Foliation.CodimOne.CurvesInputs.liftField_le_paramCoordField : S.liftField ≤ CodimOne.CurvesInputs.paramCoordField S :=
  IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨p, rfl⟩; exact residueCoordLift_mem_paramCoordField hS hL1 p)

theorem _root_.Foliation.CodimOne.CurvesInputs.isAlgebraic_paramCoordField_of_isIntegral_trans {F1_rg : IntermediateField k E} {x : E} (hx : IsIntegral F1_rg x)
    (hF1 : ∀ y ∈ F1_rg, IsAlgebraic (CodimOne.CurvesInputs.paramCoordField S) y) : IsAlgebraic (CodimOne.CurvesInputs.paramCoordField S) x := by
  set AG := algebraicClosure (CodimOne.CurvesInputs.paramCoordField S) E with hAG
  have hle : F1_rg ≤ AG.restrictScalars k := fun y hy => by
    rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]; exact hF1 y hy
  have h1 : IsIntegral (AG.restrictScalars k) x := CodimOne.CurvesInputs.isIntegral_of_intermediateField_le hle hx
  let φ : (AG.restrictScalars k) →+* AG :=
    { toFun := fun y => ⟨y, y.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  have h2 : IsIntegral AG x := by
    have := IsIntegral.map_of_comp_eq φ (RingHom.id E) (by ext y; rfl) h1
    simpa using this
  exact (isIntegral_trans (R := CodimOne.CurvesInputs.paramCoordField S) x h2).isAlgebraic

theorem _root_.Foliation.CodimOne.CurvesInputs.isAlgebraic_paramCoordField_of_mem_liftFieldAlgClosure {f : E} (hf : f ∈ S.liftFieldAlgClosure) : IsAlgebraic (CodimOne.CurvesInputs.paramCoordField S) f :=
  (CodimOne.CurvesInputs.isIntegral_of_intermediateField_le (liftField_le_paramCoordField hS hL1) hf.2.isIntegral).isAlgebraic

theorem _root_.Foliation.CodimOne.CurvesInputs.isAlgebraic_paramCoordField_div {a b : E} (ha : IsAlgebraic (CodimOne.CurvesInputs.paramCoordField S) a) (hb : IsAlgebraic (CodimOne.CurvesInputs.paramCoordField S) b) :
    IsAlgebraic (CodimOne.CurvesInputs.paramCoordField S) (a / b) := by
  have ha' : a ∈ algebraicClosure (CodimOne.CurvesInputs.paramCoordField S) E := mem_algebraicClosure_iff.2 ha
  have hb' : b ∈ algebraicClosure (CodimOne.CurvesInputs.paramCoordField S) E := mem_algebraicClosure_iff.2 hb
  exact mem_algebraicClosure_iff.1 ((algebraicClosure (CodimOne.CurvesInputs.paramCoordField S) E).div_mem ha' hb')

theorem _root_.Foliation.CodimOne.CurvesInputs.isAlgebraic_paramCoordField_of_mem_Osh {h : E} (hh : h ∈ S.strictHenselization) : IsAlgebraic (CodimOne.CurvesInputs.paramCoordField S) h := by
  have hHens := hL1.2.2.2.2.2.2.2
  have hA := isAlgebraic_adjoin_of_isHenselizationAt hHens h hh
  refine isAlgebraic_paramCoordField_of_isIntegral_trans hS hL1 hA.isIntegral (fun y hy => ?_)

  set AG := algebraicClosure (CodimOne.CurvesInputs.paramCoordField S) E
  have hgen : (Algebra.adjoin k S.coefficientFieldAndParams : Set E) ⊆ (AG.restrictScalars k) := by
    intro z hz
    have : Algebra.adjoin k S.coefficientFieldAndParams ≤ (AG.restrictScalars k).toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      rintro w (hw | ⟨i, rfl⟩)
      · show w ∈ AG.restrictScalars k
        rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
        exact isAlgebraic_paramCoordField_of_mem_liftFieldAlgClosure hS hL1 hw
      · show S.regularParams i ∈ AG.restrictScalars k
        rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
        exact isAlgebraic_algebraMap (⟨S.regularParams i, n_mem_paramCoordField hS hL1 i⟩ : CodimOne.CurvesInputs.paramCoordField S)
    exact this hz
  have hle : IntermediateField.adjoin k (Algebra.adjoin k S.coefficientFieldAndParams : Set E) ≤ AG.restrictScalars k :=
    IntermediateField.adjoin_le_iff.2 hgen
  have := hle hy
  rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff] at this
  exact this

theorem _root_.Foliation.CodimOne.CurvesInputs.A_subset_Osh : (S.affineRing : Set E) ⊆ S.strictHenselization := by
  intro a ha
  have hO : a ∈ S.localRing := by
    have : a ∈ (S.localRing : Set E) := by
      rw [hS.localRing_eq]
      refine ⟨⟨a, ha⟩, 1, ?_, by simp⟩
      exact fun h1 => hS.centrePrime_isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
    exact this
  exact hS.kummerNormalization_le (CodimOne.CurvesInputs.O_le_Osharp hS hO)

theorem _root_.Foliation.CodimOne.CurvesInputs.isAlgebraic_paramCoordField (x : E) : IsAlgebraic (CodimOne.CurvesInputs.paramCoordField S) x := by
  have hK : ∀ y ∈ S.functionField, IsAlgebraic (CodimOne.CurvesInputs.paramCoordField S) y := by
    intro y hy
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hS.affineRing_fraction y hy
    exact isAlgebraic_paramCoordField_div hS hL1 (isAlgebraic_paramCoordField_of_mem_Osh hS hL1 (A_subset_Osh hS hL1 ha)) (isAlgebraic_paramCoordField_of_mem_Osh hS hL1 (A_subset_Osh hS hL1 hb))
  have : Algebra.IsAlgebraic S.functionField E := hS.isAlgebraic
  exact isAlgebraic_paramCoordField_of_isIntegral_trans hS hL1 (Algebra.IsAlgebraic.isAlgebraic (R := S.functionField) x).isIntegral hK

theorem _root_.Foliation.CodimOne.CurvesInputs.exists_derivation_paramCoordBasis_values (vals : Fin S.dim ⊕ S.CoordIndex → E) : ∃ θ : Derivation k E E, ∀ j, θ (CodimOne.CurvesInputs.paramCoordBasis S j) = vals j := by
  have : CharZero k := hS.charZero
  have hEL : CodimOne.CurvesInputs.paramCoordField S ≤ ⊤ := le_top
  letI : Algebra (CodimOne.CurvesInputs.paramCoordField S) (⊤ : IntermediateField k E) := intermediateFieldInclusionAlgebra hEL
  obtain ⟨D0, hD0⟩ := DerivationExtension.exists_derivation_adjoin_algebraicIndependent (paramCoordBasis_algebraicIndependent hS hL1) ⊤ hEL (fun j => ⟨vals j, trivial⟩)
  let D1 : Derivation k (CodimOne.CurvesInputs.paramCoordField S) E := Derivation.mk'
    { toFun := fun a => ((D0 a : (⊤ : IntermediateField k E)) : E)
      map_add' := fun a b => by rw [map_add]; rfl
      map_smul' := fun c a => by
        rw [D0.map_smul]; rfl }
    (fun a b => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [D0.leibniz]
      rfl)
  haveI : CharZero (CodimOne.CurvesInputs.paramCoordField S) := charZero_of_injective_algebraMap (algebraMap k (CodimOne.CurvesInputs.paramCoordField S)).injective
  haveI : Algebra.IsAlgebraic (CodimOne.CurvesInputs.paramCoordField S) E := ⟨isAlgebraic_paramCoordField hS hL1⟩
  obtain ⟨D', hD', -⟩ := Algebra.derivationExtendsUniquelyAlgebraic k (CodimOne.CurvesInputs.paramCoordField S) E E D1
  refine ⟨D', fun j => ?_⟩
  have := congrArg (fun D : Derivation k (CodimOne.CurvesInputs.paramCoordField S) E => D ⟨CodimOne.CurvesInputs.paramCoordBasis S j, IntermediateField.subset_adjoin k _ ⟨j, rfl⟩⟩) hD'
  simp only [Derivation.compAlgebraMap_apply] at this
  rw [show CodimOne.CurvesInputs.paramCoordBasis S j = algebraMap (CodimOne.CurvesInputs.paramCoordField S) E ⟨CodimOne.CurvesInputs.paramCoordBasis S j, IntermediateField.subset_adjoin k _ ⟨j, rfl⟩⟩ from rfl, this]
  show ((D0 _ : (⊤ : IntermediateField k E)) : E) = vals j
  rw [hD0 j]

end EBase

end

end Foliation.Curves.LocalToGlobal

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.BoundedCase CoordinateDerivation CodimOne.CurvesInputs StrictHenselianSetting DerivationExtension

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

section

variable {S : StrictHenselianSetting k Ω E}

noncomputable def _root_.Foliation.CodimOne.CurvesInputs.transportedTowerDerivation (S : StrictHenselianSetting k Ω E) (p : S.CoordIndex) (f : E) : E := S.residueEvalInv (derivationToFun (S.coordDerivation p) (S.residueEval f))

theorem _root_.Foliation.CodimOne.CurvesInputs.derivationToFun_mem_Ka {θ : Derivation k (algClosureInCompletion S.residueField) (algClosureInCompletion S.residueField)} {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : derivationToFun θ a ∈ algClosureInCompletion S.residueField := by
  rw [derivationToFun_eq_apply _ ha]; exact (θ ⟨a, ha⟩).2

section Final
variable (hS : S.IsStandardRings) (hL1 : CoefficientFieldLifts S)
include hS hL1

theorem _root_.Foliation.CodimOne.CurvesInputs.derivation_eq_zero_on_liftFieldAlgClosure_of_residueCoordLift (θ : Derivation k E E) (hθ : ∀ p, θ (S.residueCoordLift p) = 0) : ∀ f ∈ S.liftFieldAlgClosure, θ f = 0 := by
  have : CharZero k := hS.charZero
  intro f hf
  refine derivation_eq_zero_of_isAlgebraic θ (F := S.liftField) (fun c hc => ?_) hf.2
  exact derivation_eq_zero_on_adjoin θ (by rintro _ ⟨p, rfl⟩; exact hθ p) c hc

theorem _root_.Foliation.CodimOne.CurvesInputs.n_eq_X_mul_omega {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (i : Fin S.dim) :
    S.regularParams i = S.liftedMonomial (M i) * S.scaledParam M i := by
  unfold scaledParam; field_simp [CodimOne.CurvesInputs.X_ne_zero_of_mem_divisibleValueGroup hS hL1 (hM i)]

theorem _root_.Foliation.CodimOne.CurvesInputs.derivation_eq_zero_of_residueCoordLift_omega {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (θ : Derivation k E E)
    (h1 : ∀ p, θ (S.residueCoordLift p) = 0) (h2 : ∀ i, θ (S.scaledParam M i) = 0) : θ = 0 := by
  have : CharZero k := hS.charZero
  have hF := derivation_eq_zero_on_liftFieldAlgClosure_of_residueCoordLift hS hL1 θ h1
  have hn : ∀ i, θ (S.regularParams i) = 0 := fun i => by
    rw [n_eq_X_mul_omega hS hL1 hM i, Derivation.leibniz, h2 i, hF _ (X_mem_liftFieldAlgClosure_and_ev_X hS hL1 (hM i)).1, smul_zero, smul_zero, add_zero]
  have hG : ∀ c ∈ CodimOne.CurvesInputs.paramCoordField S, θ c = 0 := by
    refine derivation_eq_zero_on_adjoin θ ?_
    rintro _ ⟨j, rfl⟩
    rcases j with i | p
    · exact hn i
    · exact h1 p
  ext x
  rw [Derivation.zero_apply]
  exact derivation_eq_zero_of_isAlgebraic θ hG (isAlgebraic_paramCoordField hS hL1 x)

theorem _root_.Foliation.CodimOne.CurvesInputs.exists_partialDeriv_omega {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (i : Fin S.dim) :
    ∃ θ : Derivation k E E, S.ActsViaResidueEval θ 0 ∧ ∀ j, θ (S.scaledParam M j) = if i = j then 1 else 0 := by
  obtain ⟨θ, hθ⟩ := exists_derivation_paramCoordBasis_values hS hL1 (Sum.elim (fun j => if i = j then S.liftedMonomial (M j) else 0) (fun _ => 0))
  have h1 : ∀ p, θ (S.residueCoordLift p) = 0 := fun p => hθ (.inr p)
  have hF := derivation_eq_zero_on_liftFieldAlgClosure_of_residueCoordLift hS hL1 θ h1
  refine ⟨θ, fun f hf => ?_, fun j => ?_⟩
  · rw [hF f hf, CodimOne.CurvesInputs.ev_zero hS, CodimOne.CurvesInputs.derivationToFun_zero_derivation]; exact ⟨CodimOne.CurvesInputs.zero_mem_liftFieldAlgClosure', rfl⟩
  · have hXne := CodimOne.CurvesInputs.X_ne_zero_of_mem_divisibleValueGroup hS hL1 (hM j)
    have hX0 : θ (S.liftedMonomial (M j)) = 0 := hF _ (X_mem_liftFieldAlgClosure_and_ev_X hS hL1 (hM j)).1
    have hnj : θ (S.regularParams j) = if i = j then S.liftedMonomial (M j) else 0 := hθ (.inl j)
    have hXi : θ (S.liftedMonomial (M j))⁻¹ = 0 := by rw [Derivation.leibniz_inv, hX0, smul_zero]
    unfold scaledParam
    rw [div_eq_mul_inv, Derivation.leibniz, hXi, hnj, smul_zero, zero_add, smul_eq_mul]
    split_ifs
    · exact inv_mul_cancel₀ hXne
    · rw [mul_zero]

theorem _root_.Foliation.CodimOne.CurvesInputs.transportedTowerDerivation_add (p : S.CoordIndex) {f g : E} (hf : f ∈ S.liftFieldAlgClosure) (hg : g ∈ S.liftFieldAlgClosure) : CodimOne.CurvesInputs.transportedTowerDerivation S p (f + g) = CodimOne.CurvesInputs.transportedTowerDerivation S p f + CodimOne.CurvesInputs.transportedTowerDerivation S p g := by
  unfold CodimOne.CurvesInputs.transportedTowerDerivation
  have hfK := CodimOne.CurvesInputs.ev_mem_Ka_of_mem_liftFieldAlgClosure hS hL1 hf
  have hgK := CodimOne.CurvesInputs.ev_mem_Ka_of_mem_liftFieldAlgClosure hS hL1 hg
  rw [hS.residueEval_add _ hf.1 _ hg.1, derivationToFun_add_of_mem _ hfK hgK, up_add_of_mem_Ka' hS hL1 (CodimOne.CurvesInputs.derivationToFun_mem_Ka hfK) (CodimOne.CurvesInputs.derivationToFun_mem_Ka hgK)]

theorem _root_.Foliation.CodimOne.CurvesInputs.transportedTowerDerivation_mul (p : S.CoordIndex) {f g : E} (hf : f ∈ S.liftFieldAlgClosure) (hg : g ∈ S.liftFieldAlgClosure) :
    CodimOne.CurvesInputs.transportedTowerDerivation S p (f * g) = f * CodimOne.CurvesInputs.transportedTowerDerivation S p g + g * CodimOne.CurvesInputs.transportedTowerDerivation S p f := by
  unfold CodimOne.CurvesInputs.transportedTowerDerivation
  have hfK := CodimOne.CurvesInputs.ev_mem_Ka_of_mem_liftFieldAlgClosure hS hL1 hf
  have hgK := CodimOne.CurvesInputs.ev_mem_Ka_of_mem_liftFieldAlgClosure hS hL1 hg
  rw [hS.residueEval_mul _ hf.1 _ hg.1, derivationToFun_mul_of_mem _ hfK hgK,
    up_add_of_mem_Ka' hS hL1 ((algClosureInCompletion S.residueField).mul_mem hfK (CodimOne.CurvesInputs.derivationToFun_mem_Ka hgK)) ((algClosureInCompletion S.residueField).mul_mem hgK (CodimOne.CurvesInputs.derivationToFun_mem_Ka hfK)),
    up_mul_of_mem_Ka' hS hL1 hfK (CodimOne.CurvesInputs.derivationToFun_mem_Ka hgK), up_mul_of_mem_Ka' hS hL1 hgK (CodimOne.CurvesInputs.derivationToFun_mem_Ka hfK), CodimOne.CurvesInputs.up_ev_of_mem_liftFieldAlgClosure' hS hL1 hf, CodimOne.CurvesInputs.up_ev_of_mem_liftFieldAlgClosure' hS hL1 hg]

theorem _root_.Foliation.CodimOne.CurvesInputs.transportedTowerDerivation_zero (p : S.CoordIndex) : CodimOne.CurvesInputs.transportedTowerDerivation S p 0 = 0 := by
  unfold CodimOne.CurvesInputs.transportedTowerDerivation
  rw [CodimOne.CurvesInputs.ev_zero hS, derivationToFun_eq_apply _ (algClosureInCompletion S.residueField).zero_mem]
  have : (⟨0, (algClosureInCompletion S.residueField).zero_mem⟩ : algClosureInCompletion S.residueField) = 0 := rfl
  rw [this, map_zero, ZeroMemClass.coe_zero, CodimOne.CurvesInputs.up_zero hS hL1]

theorem _root_.Foliation.CodimOne.CurvesInputs.transportedTowerDerivation_algebraMap (p : S.CoordIndex) (c : k) : CodimOne.CurvesInputs.transportedTowerDerivation S p (algebraMap k E c) = 0 := by
  unfold CodimOne.CurvesInputs.transportedTowerDerivation
  rw [hS.residueEval_algebraMap, derivationToFun_eq_apply _ ((algClosureInCompletion S.residueField).algebraMap_mem c)]
  have : (⟨algebraMap k Ω c, (algClosureInCompletion S.residueField).algebraMap_mem c⟩ : algClosureInCompletion S.residueField) = algebraMap k (algClosureInCompletion S.residueField) c := rfl
  rw [this, Derivation.map_algebraMap, ZeroMemClass.coe_zero, CodimOne.CurvesInputs.up_zero hS hL1]

theorem _root_.Foliation.CodimOne.CurvesInputs.transportedTowerDerivation_pow (p : S.CoordIndex) {f : E} (hf : f ∈ S.liftFieldAlgClosure) (n : ℕ) :
    CodimOne.CurvesInputs.transportedTowerDerivation S p (f ^ n) = n * f ^ (n - 1) * CodimOne.CurvesInputs.transportedTowerDerivation S p f := by
  have hpow : ∀ m : ℕ, f ^ m ∈ S.liftFieldAlgClosure := by
    intro m; induction m with
    | zero => rw [pow_zero]; exact CodimOne.CurvesInputs.one_mem_liftFieldAlgClosure' hS
    | succ m ih => rw [pow_succ]; exact CodimOne.CurvesInputs.mul_mem_liftFieldAlgClosure' hS hL1 ih hf
  induction n with
  | zero =>
    rw [pow_zero, show (1 : E) = algebraMap k E 1 from (map_one _).symm, transportedTowerDerivation_algebraMap hS hL1]; simp
  | succ n ih =>
    rw [pow_succ, transportedTowerDerivation_mul hS hL1 p (hpow n) hf, ih]
    rcases n with _ | n
    · simp
    · rw [show n + 1 + 1 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega]
      push_cast; ring

theorem _root_.Foliation.CodimOne.CurvesInputs.transportedTowerDerivation_finsetSum (p : S.CoordIndex) {ι : Type*} (s : Finset ι) (g : ι → E) (hg : ∀ i ∈ s, g i ∈ S.liftFieldAlgClosure) :
    CodimOne.CurvesInputs.transportedTowerDerivation S p (∑ i ∈ s, g i) = ∑ i ∈ s, CodimOne.CurvesInputs.transportedTowerDerivation S p (g i) := by
  classical
  have hsum : ∀ t ⊆ s, (∑ i ∈ t, g i) ∈ S.liftFieldAlgClosure := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simpa using CodimOne.CurvesInputs.zero_mem_liftFieldAlgClosure' (S := S)
    | insert i t hi ih =>
      rw [Finset.sum_insert hi]
      exact CodimOne.CurvesInputs.add_mem_liftFieldAlgClosure' hS hL1 (hg i (ht (Finset.mem_insert_self _ _))) (ih fun j hj => ht (Finset.mem_insert_of_mem hj))
  induction s using Finset.induction_on with
  | empty => simpa using transportedTowerDerivation_zero hS hL1 p
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      transportedTowerDerivation_add hS hL1 p (hg i (Finset.mem_insert_self _ _)) (hsum s (Finset.subset_insert _ _)),
      ih (fun j hj => hg j (Finset.mem_insert_of_mem hj)) (fun t ht => hsum t (ht.trans (Finset.subset_insert _ _)))]

theorem _root_.Foliation.CodimOne.CurvesInputs.inv_mem_liftFieldAlgClosure' {f : E} (hf : f ∈ S.liftFieldAlgClosure) : f⁻¹ ∈ S.liftFieldAlgClosure := CodimOne.CurvesInputs.inv_mem_liftFieldAlgClosure'' hS hL1 hf

theorem _root_.Foliation.CodimOne.CurvesInputs.transportedTowerDerivation_inv (p : S.CoordIndex) {f : E} (hf : f ∈ S.liftFieldAlgClosure) : CodimOne.CurvesInputs.transportedTowerDerivation S p f⁻¹ = -(f⁻¹ ^ 2) * CodimOne.CurvesInputs.transportedTowerDerivation S p f := by
  by_cases h0 : f = 0
  · rw [h0, inv_zero, transportedTowerDerivation_zero hS hL1]; ring
  · have h1 := transportedTowerDerivation_mul hS hL1 p hf (CodimOne.CurvesInputs.inv_mem_liftFieldAlgClosure'' hS hL1 hf)
    rw [mul_inv_cancel₀ h0, show (1 : E) = algebraMap k E 1 from (map_one _).symm, transportedTowerDerivation_algebraMap hS hL1] at h1
    have hinv : f⁻¹ * f = 1 := inv_mul_cancel₀ h0
    linear_combination (-f⁻¹) * h1 - CodimOne.CurvesInputs.transportedTowerDerivation S p f⁻¹ * hinv

theorem _root_.Foliation.CodimOne.CurvesInputs.exists_towerDerivation_killing_omega {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (p : S.CoordIndex) :
    ∃ θ : Derivation k E E, S.ActsViaResidueEval θ (S.coordDerivation p) ∧ ∀ i, θ (S.scaledParam M i) = 0 := by
  have : CharZero k := hS.charZero
  obtain ⟨θ, hθ⟩ := exists_derivation_paramCoordBasis_values hS hL1
    (Sum.elim (fun i => S.scaledParam M i * S.residueEvalInv (derivationToFun (S.coordDerivation p) (S.frame.valuePow (M i))))
      (fun p' => if p = p' then (if p.isLeft then S.residueCoordLift p else 1) else 0))

  let Q : IntermediateField k E :=
    { carrier := {f | f ∈ S.liftFieldAlgClosure ∧ θ f = CodimOne.CurvesInputs.transportedTowerDerivation S p f}
      mul_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨CodimOne.CurvesInputs.mul_mem_liftFieldAlgClosure' hS hL1 ha hb, ?_⟩
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ha', hb', transportedTowerDerivation_mul hS hL1 p ha hb]
      add_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        exact ⟨CodimOne.CurvesInputs.add_mem_liftFieldAlgClosure' hS hL1 ha hb, by rw [map_add, ha', hb', transportedTowerDerivation_add hS hL1 p ha hb]⟩
      algebraMap_mem' := fun c => ⟨CodimOne.CurvesInputs.algebraMap_mem_liftFieldAlgClosure' hS hL1 c, by rw [Derivation.map_algebraMap, transportedTowerDerivation_algebraMap hS hL1]⟩
      inv_mem' := by
        rintro a ⟨ha, ha'⟩
        refine ⟨CodimOne.CurvesInputs.inv_mem_liftFieldAlgClosure'' hS hL1 ha, ?_⟩
        rw [Derivation.leibniz_inv, smul_eq_mul, ha', transportedTowerDerivation_inv hS hL1 p ha] }
  have hQ : ∀ f, f ∈ Q ↔ f ∈ S.liftFieldAlgClosure ∧ θ f = CodimOne.CurvesInputs.transportedTowerDerivation S p f := fun f => Iff.rfl
  have hIsTau := coordDerivation_isCoordDerivation hS p
  have hFTQ : S.liftField ≤ Q := by
    show IntermediateField.adjoin k (Set.range S.residueCoordLift) ≤ Q
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨p', rfl⟩
    refine (hQ _).2 ⟨residueCoordLift_mem_liftFieldAlgClosure' hS p', ?_⟩
    rw [show θ (S.residueCoordLift p') = _ from hθ (.inr p')]
    unfold CodimOne.CurvesInputs.transportedTowerDerivation
    rw [ev_residueCoordLift_eq_residueCoord hS p', derivationToFun_eq_apply _ (residueCoord_mem_Ka hS p'), hIsTau p' ⟨_, residueCoord_mem_Ka hS p'⟩ rfl]
    simp only [Sum.elim_inr]
    split_ifs with h1 h2
    · rw [up_residueCoord_eq_residueCoordLift_of_coefficientFieldLifts hS hL1]
    · have := CodimOne.CurvesInputs.up_algebraMap hS hL1 (1 : k); rw [map_one, map_one] at this; exact this.symm
    · exact (CodimOne.CurvesInputs.up_zero hS hL1).symm
  have hmain : ∀ f ∈ S.liftFieldAlgClosure, θ f = CodimOne.CurvesInputs.transportedTowerDerivation S p f := by
    intro f hf
    have : CharZero Q := charZero_of_injective_algebraMap (algebraMap k Q).injective
    have hint : IsIntegral Q f := CodimOne.CurvesInputs.isIntegral_of_intermediateField_le hFTQ hf.2.isIntegral
    set P := minpoly Q f with hP
    set q : Polynomial E := P.map (algebraMap Q E) with hq
    have hq0 : q.eval f = 0 := by rw [hq, Polynomial.eval_map_algebraMap, hP, minpoly.aeval]
    have hqd : q.derivative.eval f ≠ 0 := by
      rw [hq, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
      exact (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval Q f)
    have hcQ : ∀ i, q.coeff i ∈ Q := fun i => by rw [hq, Polynomial.coeff_map]; exact (P.coeff i).2
    have hcF : ∀ i, q.coeff i ∈ S.liftFieldAlgClosure := fun i => ((hQ _).1 (hcQ i)).1
    have hpow : ∀ m : ℕ, f ^ m ∈ S.liftFieldAlgClosure := by
      intro m; induction m with
      | zero => rw [pow_zero]; exact CodimOne.CurvesInputs.one_mem_liftFieldAlgClosure' hS
      | succ m ih => rw [pow_succ]; exact CodimOne.CurvesInputs.mul_mem_liftFieldAlgClosure' hS hL1 ih hf

    have hθq := derivation_eval_polynomial θ q f
    rw [hq0, map_zero] at hθq
    have hDq : CodimOne.CurvesInputs.transportedTowerDerivation S p (q.eval f) =
        (∑ i ∈ Finset.range (q.natDegree + 1), CodimOne.CurvesInputs.transportedTowerDerivation S p (q.coeff i) * f ^ i) + q.derivative.eval f * CodimOne.CurvesInputs.transportedTowerDerivation S p f := by
      rw [Polynomial.eval_eq_sum_range, transportedTowerDerivation_finsetSum hS hL1 p _ _ (fun i _ => CodimOne.CurvesInputs.mul_mem_liftFieldAlgClosure' hS hL1 (hcF i) (hpow i)),
        Polynomial.derivative_eval, Polynomial.sum_over_range _ (by simp), Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [transportedTowerDerivation_mul hS hL1 p (hcF i) (hpow i), transportedTowerDerivation_pow hS hL1 p hf]
      ring
    rw [hq0, transportedTowerDerivation_zero hS hL1] at hDq
    have hcoef : ∀ i, θ (q.coeff i) = CodimOne.CurvesInputs.transportedTowerDerivation S p (q.coeff i) := fun i => ((hQ _).1 (hcQ i)).2
    simp only [hcoef] at hθq
    have : q.derivative.eval f * (θ f - CodimOne.CurvesInputs.transportedTowerDerivation S p f) = 0 := by linear_combination hDq - hθq
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hqd)
  refine ⟨θ, fun f hf => ?_, fun i => ?_⟩
  · rw [hmain f hf]
    exact up_spec_of_mem_Ka hS hL1 (CodimOne.CurvesInputs.derivationToFun_mem_Ka (CodimOne.CurvesInputs.ev_mem_Ka_of_mem_liftFieldAlgClosure hS hL1 hf))
  · have hXF := (X_mem_liftFieldAlgClosure_and_ev_X hS hL1 (hM i)).1
    have hXne := CodimOne.CurvesInputs.X_ne_zero_of_mem_divisibleValueGroup hS hL1 (hM i)
    have hX : θ (S.liftedMonomial (M i)) = S.residueEvalInv (derivationToFun (S.coordDerivation p) (S.frame.valuePow (M i))) := by
      rw [hmain _ hXF]; unfold CodimOne.CurvesInputs.transportedTowerDerivation; rw [(X_mem_liftFieldAlgClosure_and_ev_X hS hL1 (hM i)).2]
    have hn : θ (S.regularParams i) = S.scaledParam M i * S.residueEvalInv (derivationToFun (S.coordDerivation p) (S.frame.valuePow (M i))) := hθ (.inl i)
    unfold scaledParam at hn ⊢
    rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, hX, hn, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
    ring

end Final

end

open CodimOne.CurvesInputs in

theorem _root_.Foliation.CodimOne.CurvesInputs.dualDerivationsExist_of_coefficientFieldLifts (S : StrictHenselianSetting k Ω E) (hS : S.IsStandardRings) (hL1 : CoefficientFieldLifts S) : DualDerivationsExist S :=
  ⟨coordDerivation_isCoordDerivation hS, fun _M hM => ⟨exists_towerDerivation_killing_omega hS hL1 hM, exists_partialDeriv_omega hS hL1 hM, derivation_eq_zero_of_residueCoordLift_omega hS hL1 hM⟩,
    up_residueCoord_eq_residueCoordLift_of_coefficientFieldLifts hS hL1⟩

end Foliation.Curves.LocalToGlobal

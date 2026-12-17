import Foliation.Curves.LocalToGlobal.DerivationExtensionBasics
import Foliation.Curves.LocalToGlobal.DerivationFormulaLifts
import Foliation.Curves.LocalToGlobal.TowerCoordinateIndependence
import Foliation.Curves.Local.Derivations.DerivationsOnTranscendenceBasis
import Foliation.Algebra.DerivationAlgebraicExtension

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.BoundedCase CoordinateDerivation ChartDerivationExponent StrictHenselianSetting DerivationFormula DerivationExtension

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

section

variable {S : StrictHenselianSetting k Ω E}

def derivationKernelField (θ : Derivation k E E) : IntermediateField k E where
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

theorem DerivationBasis.derivation_eq_zero_on_adjoin (θ : Derivation k E E) {s : Set E} (hs : ∀ x ∈ s, θ x = 0) :
    ∀ a ∈ IntermediateField.adjoin k s, θ a = 0 := fun a ha =>
  (IntermediateField.adjoin_le_iff.2 (fun x hx => (hs x hx : x ∈ derivationKernelField θ)) : IntermediateField.adjoin k s ≤ derivationKernelField θ) ha

theorem DerivationBasis.isIntegral_of_le_intermediateField {F F' : IntermediateField k E} (h : F ≤ F') {a : E} (ha : IsIntegral F a) :
    IsIntegral F' a := by
  have := IsIntegral.map_of_comp_eq (IntermediateField.inclusion h).toRingHom (RingHom.id E) (by ext x; rfl) ha
  simpa using this

section Base
variable (hS : S.IsStandard)
include hS

theorem DerivationBasis.residueCoordLift_mem_liftFieldAlgClosure (p : S.CoordIndex) : S.residueCoordLift p ∈ S.liftFieldAlgClosure :=
  ⟨hS.kummerNormalization_le (localRing_le_kummerNormalization hS (residueCoordLift_mem_localRing_and_inv_mem hS p).1),
    isAlgebraic_algebraMap (⟨S.residueCoordLift p, IntermediateField.subset_adjoin k _ ⟨p, rfl⟩⟩ : S.liftField)⟩

theorem DerivationBasis.up_residueCoord_eq_residueCoordLift (hL1 : CoefficientFieldLifts S) (p : S.CoordIndex) : S.residueEvalInv (S.residueCoord p) = S.residueCoordLift p := by
  rw [← residueEval_residueCoordLift hS p]; exact DerivationFormula.up_ev hS hL1 (residueCoordLift_mem_liftFieldAlgClosure hS p)

theorem DerivationBasis.exists_isCoordDerivation (p : S.CoordIndex) : ∃ θ, S.IsCoordDerivation p θ := by
  have : CharZero k := hS.charZero
  set Ea := IntermediateField.adjoin k (Set.range S.residueCoord) with hEa
  have hEL : Ea ≤ algClosureInCompletion S.residueField := IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨p', rfl⟩; exact residueCoord_mem_Ka hS p')
  letI : Algebra Ea (algClosureInCompletion S.residueField) := algebraOfIntermediateFieldLE hEL
  let v : S.CoordIndex → algClosureInCompletion S.residueField := fun p' =>
    if p = p' then (if p.isLeft then ⟨S.residueCoord p, residueCoord_mem_Ka hS p⟩ else 1) else 0
  obtain ⟨D0, hD0⟩ := Local.Derivations.exists_derivation_adjoin_algebraicIndependent (algebraicIndependent_residueCoord hS) (algClosureInCompletion S.residueField) hEL v
  haveI : IsScalarTower k Ea (algClosureInCompletion S.residueField) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : CharZero Ea := charZero_of_injective_algebraMap (algebraMap k Ea).injective
  have hLalg := Ka_le_relAlgClosure_residueCoord hS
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

theorem DerivationBasis.coordDerivation_isCoordDerivation (p : S.CoordIndex) : S.IsCoordDerivation p (S.coordDerivation p) := by
  have hex := exists_isCoordDerivation hS p
  unfold coordDerivation; rw [dif_pos hex]; exact hex.choose_spec

end Base

end

end Foliation.Curves.LocalToGlobal

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.BoundedCase CoordinateDerivation ChartDerivationExponent StrictHenselianSetting DerivationFormula DerivationExtension

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

section

variable {S : StrictHenselianSetting k Ω E}

def paramCoordBasis (S : StrictHenselianSetting k Ω E) : Fin S.dim ⊕ S.CoordIndex → E := Sum.elim S.regularParams S.residueCoordLift

noncomputable abbrev paramCoordField (S : StrictHenselianSetting k Ω E) : IntermediateField k E := IntermediateField.adjoin k (Set.range (paramCoordBasis S))

section EBase
variable (hS : S.IsStandard) (hL1 : CoefficientFieldLifts S)
include hS hL1

noncomputable def DerivationBasis.evAlgHom : S.strictHenselization →ₐ[k] Ω where
  toFun h := S.residueEval h
  map_one' := residueEval_one hS
  map_mul' a b := hS.residueEval_mul _ a.2 _ b.2
  map_zero' := residueEval_zero hS
  map_add' a b := hS.residueEval_add _ a.2 _ b.2
  commutes' c := hS.residueEval_algebraMap c

theorem DerivationBasis.algebraicIndependent_residueCoordLift : AlgebraicIndependent k S.residueCoordLift := by
  let cBo : S.CoordIndex → S.strictHenselization := fun p => ⟨S.residueCoordLift p, (residueCoordLift_mem_liftFieldAlgClosure hS p).1⟩
  have hcomp : (evAlgHom hS) ∘ cBo = S.residueCoord := funext fun p => (residueEval_residueCoordLift hS p : S.residueEval (S.residueCoordLift p) = S.residueCoord p)
  have hcBo : AlgebraicIndependent k cBo :=
    AlgebraicIndependent.of_comp (evAlgHom hS) (by rw [hcomp]; exact algebraicIndependent_residueCoord hS)
  exact hcBo.map' (f := S.strictHenselization.val) Subtype.val_injective

theorem DerivationBasis.algebraicIndependent_transcendenceBasis : AlgebraicIndependent k (paramCoordBasis S) := by
  have hn : AlgebraicIndependent S.liftField S.regularParams := hL1.2.2.2.2.2.2.1
  refine (algebraicIndependent_residueCoordLift hS hL1).sumElim_of_tower (S := S.liftField) ?_ hn
  rintro _ ⟨p, rfl⟩
  exact ⟨⟨S.residueCoordLift p, IntermediateField.subset_adjoin k _ ⟨p, rfl⟩⟩, rfl⟩

theorem DerivationBasis.n_mem_paramCoordField (i : Fin S.dim) : S.regularParams i ∈ paramCoordField S := IntermediateField.subset_adjoin k _ ⟨.inl i, rfl⟩

theorem DerivationBasis.residueCoordLift_mem_paramCoordField (p : S.CoordIndex) : S.residueCoordLift p ∈ paramCoordField S := IntermediateField.subset_adjoin k _ ⟨.inr p, rfl⟩

theorem DerivationBasis.liftField_le_paramCoordField : S.liftField ≤ paramCoordField S :=
  IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨p, rfl⟩; exact residueCoordLift_mem_paramCoordField hS hL1 p)

theorem DerivationBasis.isAlgebraic_paramCoordField_of_isIntegral {F1 : IntermediateField k E} {x : E} (hx : IsIntegral F1 x)
    (hF1 : ∀ y ∈ F1, IsAlgebraic (paramCoordField S) y) : IsAlgebraic (paramCoordField S) x := by
  set AG := algebraicClosure (paramCoordField S) E with hAG
  have hle : F1 ≤ AG.restrictScalars k := fun y hy => by
    rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]; exact hF1 y hy
  have h1 : IsIntegral (AG.restrictScalars k) x := isIntegral_of_le_intermediateField hle hx
  let φ : (AG.restrictScalars k) →+* AG :=
    { toFun := fun y => ⟨y, y.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  have h2 : IsIntegral AG x := by
    have := IsIntegral.map_of_comp_eq φ (RingHom.id E) (by ext y; rfl) h1
    simpa using this
  exact (isIntegral_trans (R := paramCoordField S) x h2).isAlgebraic

theorem DerivationBasis.isAlgebraic_paramCoordField_of_mem_liftFieldAlgClosure {f : E} (hf : f ∈ S.liftFieldAlgClosure) : IsAlgebraic (paramCoordField S) f :=
  (isIntegral_of_le_intermediateField (liftField_le_paramCoordField hS hL1) hf.2.isIntegral).isAlgebraic

theorem DerivationBasis.isAlgebraic_paramCoordField_div {a b : E} (ha : IsAlgebraic (paramCoordField S) a) (hb : IsAlgebraic (paramCoordField S) b) :
    IsAlgebraic (paramCoordField S) (a / b) := by
  have ha' : a ∈ algebraicClosure (paramCoordField S) E := mem_algebraicClosure_iff.2 ha
  have hb' : b ∈ algebraicClosure (paramCoordField S) E := mem_algebraicClosure_iff.2 hb
  exact mem_algebraicClosure_iff.1 ((algebraicClosure (paramCoordField S) E).div_mem ha' hb')

theorem DerivationBasis.isAlgebraic_paramCoordField_of_mem_Osh {h : E} (hh : h ∈ S.strictHenselization) : IsAlgebraic (paramCoordField S) h := by
  have hHens := hL1.2.2.2.2.2.2.2
  have hA := isAlgebraic_adjoin_of_isHenselizationAt hHens h hh
  refine isAlgebraic_paramCoordField_of_isIntegral hS hL1 hA.isIntegral (fun y hy => ?_)

  set AG := algebraicClosure (paramCoordField S) E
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
        exact isAlgebraic_algebraMap (⟨S.regularParams i, n_mem_paramCoordField hS hL1 i⟩ : paramCoordField S)
    exact this hz
  have hle : IntermediateField.adjoin k (Algebra.adjoin k S.coefficientFieldAndParams : Set E) ≤ AG.restrictScalars k :=
    IntermediateField.adjoin_le_iff.2 hgen
  have := hle hy
  rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff] at this
  exact this

theorem DerivationBasis.A_subset_Osh : (S.affineRing : Set E) ⊆ S.strictHenselization := by
  intro a ha
  have hO : a ∈ S.localRing := by
    have : a ∈ (S.localRing : Set E) := by
      rw [hS.localRing_eq]
      refine ⟨⟨a, ha⟩, 1, ?_, by simp⟩
      exact fun h1 => hS.centrePrime_isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
    exact this
  exact hS.kummerNormalization_le (localRing_le_kummerNormalization hS hO)

theorem DerivationBasis.isAlgebraic_paramCoordField (x : E) : IsAlgebraic (paramCoordField S) x := by
  have hK : ∀ y ∈ S.functionField, IsAlgebraic (paramCoordField S) y := by
    intro y hy
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hS.affineRing_fraction y hy
    exact isAlgebraic_paramCoordField_div hS hL1 (isAlgebraic_paramCoordField_of_mem_Osh hS hL1 (A_subset_Osh hS hL1 ha)) (isAlgebraic_paramCoordField_of_mem_Osh hS hL1 (A_subset_Osh hS hL1 hb))
  have : Algebra.IsAlgebraic S.functionField E := hS.isAlgebraic
  exact isAlgebraic_paramCoordField_of_isIntegral hS hL1 (Algebra.IsAlgebraic.isAlgebraic (R := S.functionField) x).isIntegral hK

theorem DerivationBasis.exists_derivation_transcendenceBasis_eq (vals : Fin S.dim ⊕ S.CoordIndex → E) : ∃ θ : Derivation k E E, ∀ j, θ (paramCoordBasis S j) = vals j := by
  have : CharZero k := hS.charZero
  have hEL : paramCoordField S ≤ ⊤ := le_top
  letI : Algebra (paramCoordField S) (⊤ : IntermediateField k E) := intermediateFieldInclusionAlgebra hEL
  obtain ⟨D0, hD0⟩ := DerivationExtension.exists_derivation_adjoin_algebraicIndependent (algebraicIndependent_transcendenceBasis hS hL1) ⊤ hEL (fun j => ⟨vals j, trivial⟩)
  let D1 : Derivation k (paramCoordField S) E := Derivation.mk'
    { toFun := fun a => ((D0 a : (⊤ : IntermediateField k E)) : E)
      map_add' := fun a b => by rw [map_add]; rfl
      map_smul' := fun c a => by
        rw [D0.map_smul]; rfl }
    (fun a b => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [D0.leibniz]
      rfl)
  haveI : CharZero (paramCoordField S) := charZero_of_injective_algebraMap (algebraMap k (paramCoordField S)).injective
  haveI : Algebra.IsAlgebraic (paramCoordField S) E := ⟨isAlgebraic_paramCoordField hS hL1⟩
  obtain ⟨D', hD', -⟩ := Algebra.derivationExtendsUniquelyAlgebraic k (paramCoordField S) E E D1
  refine ⟨D', fun j => ?_⟩
  have := congrArg (fun D : Derivation k (paramCoordField S) E => D ⟨paramCoordBasis S j, IntermediateField.subset_adjoin k _ ⟨j, rfl⟩⟩) hD'
  simp only [Derivation.compAlgebraMap_apply] at this
  rw [show paramCoordBasis S j = algebraMap (paramCoordField S) E ⟨paramCoordBasis S j, IntermediateField.subset_adjoin k _ ⟨j, rfl⟩⟩ from rfl, this]
  show ((D0 _ : (⊤ : IntermediateField k E)) : E) = vals j
  rw [hD0 j]

end EBase

end

end Foliation.Curves.LocalToGlobal

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.BoundedCase CoordinateDerivation ChartDerivationExponent StrictHenselianSetting DerivationFormula DerivationExtension

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

section

variable {S : StrictHenselianSetting k Ω E}

noncomputable def transportedTowerDerivation (S : StrictHenselianSetting k Ω E) (p : S.CoordIndex) (f : E) : E := S.residueEvalInv (derivationToFun (S.coordDerivation p) (S.residueEval f))

theorem DerivationBasis.derivationToFun_mem_Ka {θ : Derivation k (algClosureInCompletion S.residueField) (algClosureInCompletion S.residueField)} {a : Ω} (ha : a ∈ algClosureInCompletion S.residueField) : derivationToFun θ a ∈ algClosureInCompletion S.residueField := by
  rw [derivationToFun_eq_apply _ ha]; exact (θ ⟨a, ha⟩).2

section Final
variable (hS : S.IsStandard) (hL1 : CoefficientFieldLifts S)
include hS hL1

theorem DerivationBasis.derivation_eq_zero_on_liftFieldAlgClosure (θ : Derivation k E E) (hθ : ∀ p, θ (S.residueCoordLift p) = 0) : ∀ f ∈ S.liftFieldAlgClosure, θ f = 0 := by
  have : CharZero k := hS.charZero
  intro f hf
  refine derivation_eq_zero_of_isAlgebraic θ (F := S.liftField) (fun c hc => ?_) hf.2
  exact derivation_eq_zero_on_adjoin θ (by rintro _ ⟨p, rfl⟩; exact hθ p) c hc

theorem DerivationBasis.n_eq_X_mul_omega {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (i : Fin S.dim) :
    S.regularParams i = S.liftedMonomial (M i) * S.scaledParam M i := by
  unfold scaledParam; field_simp [DerivationFormula.X_ne_zero hS hL1 (hM i)]

theorem DerivationBasis.derivation_eq_zero_of_residueCoordLift_omega {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (θ : Derivation k E E)
    (h1 : ∀ p, θ (S.residueCoordLift p) = 0) (h2 : ∀ i, θ (S.scaledParam M i) = 0) : θ = 0 := by
  have : CharZero k := hS.charZero
  have hF := derivation_eq_zero_on_liftFieldAlgClosure hS hL1 θ h1
  have hn : ∀ i, θ (S.regularParams i) = 0 := fun i => by
    rw [n_eq_X_mul_omega hS hL1 hM i, Derivation.leibniz, h2 i, hF _ (liftedMonomial_spec hS hL1 (hM i)).1, smul_zero, smul_zero, add_zero]
  have hG : ∀ c ∈ paramCoordField S, θ c = 0 := by
    refine derivation_eq_zero_on_adjoin θ ?_
    rintro _ ⟨j, rfl⟩
    rcases j with i | p
    · exact hn i
    · exact h1 p
  ext x
  rw [Derivation.zero_apply]
  exact derivation_eq_zero_of_isAlgebraic θ hG (isAlgebraic_paramCoordField hS hL1 x)

theorem DerivationBasis.exists_derivation_dual_omega {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (i : Fin S.dim) :
    ∃ θ : Derivation k E E, S.ActsViaResidueEval θ 0 ∧ ∀ j, θ (S.scaledParam M j) = if i = j then 1 else 0 := by
  obtain ⟨θ, hθ⟩ := exists_derivation_transcendenceBasis_eq hS hL1 (Sum.elim (fun j => if i = j then S.liftedMonomial (M j) else 0) (fun _ => 0))
  have h1 : ∀ p, θ (S.residueCoordLift p) = 0 := fun p => hθ (.inr p)
  have hF := derivation_eq_zero_on_liftFieldAlgClosure hS hL1 θ h1
  refine ⟨θ, fun f hf => ?_, fun j => ?_⟩
  · rw [hF f hf, residueEval_zero hS, ChartDerivationExponent.derivationToFun_zero_derivation]; exact ⟨zero_mem_coefficientField, rfl⟩
  · have hXne := DerivationFormula.X_ne_zero hS hL1 (hM j)
    have hX0 : θ (S.liftedMonomial (M j)) = 0 := hF _ (liftedMonomial_spec hS hL1 (hM j)).1
    have hnj : θ (S.regularParams j) = if i = j then S.liftedMonomial (M j) else 0 := hθ (.inl j)
    have hXi : θ (S.liftedMonomial (M j))⁻¹ = 0 := by rw [Derivation.leibniz_inv, hX0, smul_zero]
    unfold scaledParam
    rw [div_eq_mul_inv, Derivation.leibniz, hXi, hnj, smul_zero, zero_add, smul_eq_mul]
    split_ifs
    · exact inv_mul_cancel₀ hXne
    · rw [mul_zero]

theorem DerivationBasis.transportedTowerDerivation_add (p : S.CoordIndex) {f g : E} (hf : f ∈ S.liftFieldAlgClosure) (hg : g ∈ S.liftFieldAlgClosure) : transportedTowerDerivation S p (f + g) = transportedTowerDerivation S p f + transportedTowerDerivation S p g := by
  unfold transportedTowerDerivation
  have hfK := DerivationFormula.ev_mem_Ka_of_mem_liftFieldAlgClosure hS hL1 hf
  have hgK := DerivationFormula.ev_mem_Ka_of_mem_liftFieldAlgClosure hS hL1 hg
  rw [hS.residueEval_add _ hf.1 _ hg.1, derivationToFun_add_of_mem _ hfK hgK, DerivationFormula.up_add hS hL1 (DerivationBasis.derivationToFun_mem_Ka hfK) (DerivationBasis.derivationToFun_mem_Ka hgK)]

theorem DerivationBasis.transportedTowerDerivation_mul (p : S.CoordIndex) {f g : E} (hf : f ∈ S.liftFieldAlgClosure) (hg : g ∈ S.liftFieldAlgClosure) :
    transportedTowerDerivation S p (f * g) = f * transportedTowerDerivation S p g + g * transportedTowerDerivation S p f := by
  unfold transportedTowerDerivation
  have hfK := DerivationFormula.ev_mem_Ka_of_mem_liftFieldAlgClosure hS hL1 hf
  have hgK := DerivationFormula.ev_mem_Ka_of_mem_liftFieldAlgClosure hS hL1 hg
  rw [hS.residueEval_mul _ hf.1 _ hg.1, derivationToFun_mul_of_mem _ hfK hgK,
    DerivationFormula.up_add hS hL1 ((algClosureInCompletion S.residueField).mul_mem hfK (DerivationBasis.derivationToFun_mem_Ka hgK)) ((algClosureInCompletion S.residueField).mul_mem hgK (DerivationBasis.derivationToFun_mem_Ka hfK)),
    DerivationFormula.up_mul hS hL1 hfK (DerivationBasis.derivationToFun_mem_Ka hgK), DerivationFormula.up_mul hS hL1 hgK (DerivationBasis.derivationToFun_mem_Ka hfK), DerivationFormula.up_ev hS hL1 hf, DerivationFormula.up_ev hS hL1 hg]

theorem DerivationBasis.transportedTowerDerivation_zero (p : S.CoordIndex) : transportedTowerDerivation S p 0 = 0 := by
  unfold transportedTowerDerivation
  rw [residueEval_zero hS, derivationToFun_eq_apply _ (algClosureInCompletion S.residueField).zero_mem]
  have : (⟨0, (algClosureInCompletion S.residueField).zero_mem⟩ : algClosureInCompletion S.residueField) = 0 := rfl
  rw [this, map_zero, ZeroMemClass.coe_zero, DerivationFormula.up_zero hS hL1]

theorem DerivationBasis.transportedTowerDerivation_algebraMap (p : S.CoordIndex) (c : k) : transportedTowerDerivation S p (algebraMap k E c) = 0 := by
  unfold transportedTowerDerivation
  rw [hS.residueEval_algebraMap, derivationToFun_eq_apply _ ((algClosureInCompletion S.residueField).algebraMap_mem c)]
  have : (⟨algebraMap k Ω c, (algClosureInCompletion S.residueField).algebraMap_mem c⟩ : algClosureInCompletion S.residueField) = algebraMap k (algClosureInCompletion S.residueField) c := rfl
  rw [this, Derivation.map_algebraMap, ZeroMemClass.coe_zero, DerivationFormula.up_zero hS hL1]

theorem DerivationBasis.transportedTowerDerivation_pow (p : S.CoordIndex) {f : E} (hf : f ∈ S.liftFieldAlgClosure) (n : ℕ) :
    transportedTowerDerivation S p (f ^ n) = n * f ^ (n - 1) * transportedTowerDerivation S p f := by
  have hpow : ∀ m : ℕ, f ^ m ∈ S.liftFieldAlgClosure := by
    intro m; induction m with
    | zero => rw [pow_zero]; exact one_mem_coefficientField hS
    | succ m ih => rw [pow_succ]; exact DerivationFormula.mul_mem_liftFieldAlgClosure hS hL1 ih hf
  induction n with
  | zero =>
    rw [pow_zero, show (1 : E) = algebraMap k E 1 from (map_one _).symm, transportedTowerDerivation_algebraMap hS hL1]; simp
  | succ n ih =>
    rw [pow_succ, transportedTowerDerivation_mul hS hL1 p (hpow n) hf, ih]
    rcases n with _ | n
    · simp
    · rw [show n + 1 + 1 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega]
      push_cast; ring

theorem DerivationBasis.transportedTowerDerivation_sum (p : S.CoordIndex) {ι : Type*} (s : Finset ι) (g : ι → E) (hg : ∀ i ∈ s, g i ∈ S.liftFieldAlgClosure) :
    transportedTowerDerivation S p (∑ i ∈ s, g i) = ∑ i ∈ s, transportedTowerDerivation S p (g i) := by
  classical
  have hsum : ∀ t ⊆ s, (∑ i ∈ t, g i) ∈ S.liftFieldAlgClosure := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simpa using zero_mem_coefficientField (S := S)
    | insert i t hi ih =>
      rw [Finset.sum_insert hi]
      exact DerivationFormula.add_mem_liftFieldAlgClosure hS hL1 (hg i (ht (Finset.mem_insert_self _ _))) (ih fun j hj => ht (Finset.mem_insert_of_mem hj))
  induction s using Finset.induction_on with
  | empty => simpa using transportedTowerDerivation_zero hS hL1 p
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      transportedTowerDerivation_add hS hL1 p (hg i (Finset.mem_insert_self _ _)) (hsum s (Finset.subset_insert _ _)),
      ih (fun j hj => hg j (Finset.mem_insert_of_mem hj)) (fun t ht => hsum t (ht.trans (Finset.subset_insert _ _)))]

theorem DerivationBasis.inv_mem_liftFieldAlgClosure {f : E} (hf : f ∈ S.liftFieldAlgClosure) : f⁻¹ ∈ S.liftFieldAlgClosure := DerivationFormula.inv_mem_liftFieldAlgClosure hS hL1 hf

theorem DerivationBasis.transportedTowerDerivation_inv (p : S.CoordIndex) {f : E} (hf : f ∈ S.liftFieldAlgClosure) : transportedTowerDerivation S p f⁻¹ = -(f⁻¹ ^ 2) * transportedTowerDerivation S p f := by
  by_cases h0 : f = 0
  · rw [h0, inv_zero, transportedTowerDerivation_zero hS hL1]; ring
  · have h1 := transportedTowerDerivation_mul hS hL1 p hf (DerivationFormula.inv_mem_liftFieldAlgClosure hS hL1 hf)
    rw [mul_inv_cancel₀ h0, show (1 : E) = algebraMap k E 1 from (map_one _).symm, transportedTowerDerivation_algebraMap hS hL1] at h1
    have hinv : f⁻¹ * f = 1 := inv_mul_cancel₀ h0
    linear_combination (-f⁻¹) * h1 - transportedTowerDerivation S p f⁻¹ * hinv

theorem DerivationBasis.exists_derivation_coordDerivation_omega {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (p : S.CoordIndex) :
    ∃ θ : Derivation k E E, S.ActsViaResidueEval θ (S.coordDerivation p) ∧ ∀ i, θ (S.scaledParam M i) = 0 := by
  have : CharZero k := hS.charZero
  obtain ⟨θ, hθ⟩ := exists_derivation_transcendenceBasis_eq hS hL1
    (Sum.elim (fun i => S.scaledParam M i * S.residueEvalInv (derivationToFun (S.coordDerivation p) (S.frame.valuePow (M i))))
      (fun p' => if p = p' then (if p.isLeft then S.residueCoordLift p else 1) else 0))

  let Q : IntermediateField k E :=
    { carrier := {f | f ∈ S.liftFieldAlgClosure ∧ θ f = transportedTowerDerivation S p f}
      mul_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨DerivationFormula.mul_mem_liftFieldAlgClosure hS hL1 ha hb, ?_⟩
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ha', hb', transportedTowerDerivation_mul hS hL1 p ha hb]
      add_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        exact ⟨DerivationFormula.add_mem_liftFieldAlgClosure hS hL1 ha hb, by rw [map_add, ha', hb', transportedTowerDerivation_add hS hL1 p ha hb]⟩
      algebraMap_mem' := fun c => ⟨DerivationFormula.algebraMap_mem_liftFieldAlgClosure hS hL1 c, by rw [Derivation.map_algebraMap, transportedTowerDerivation_algebraMap hS hL1]⟩
      inv_mem' := by
        rintro a ⟨ha, ha'⟩
        refine ⟨DerivationFormula.inv_mem_liftFieldAlgClosure hS hL1 ha, ?_⟩
        rw [Derivation.leibniz_inv, smul_eq_mul, ha', transportedTowerDerivation_inv hS hL1 p ha] }
  have hQ : ∀ f, f ∈ Q ↔ f ∈ S.liftFieldAlgClosure ∧ θ f = transportedTowerDerivation S p f := fun f => Iff.rfl
  have hIsTau := coordDerivation_isCoordDerivation hS p
  have hFTQ : S.liftField ≤ Q := by
    show IntermediateField.adjoin k (Set.range S.residueCoordLift) ≤ Q
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨p', rfl⟩
    refine (hQ _).2 ⟨residueCoordLift_mem_liftFieldAlgClosure hS p', ?_⟩
    rw [show θ (S.residueCoordLift p') = _ from hθ (.inr p')]
    unfold transportedTowerDerivation
    rw [residueEval_residueCoordLift hS p', derivationToFun_eq_apply _ (residueCoord_mem_Ka hS p'), hIsTau p' ⟨_, residueCoord_mem_Ka hS p'⟩ rfl]
    simp only [Sum.elim_inr]
    split_ifs with h1 h2
    · rw [up_residueCoord_eq_residueCoordLift hS hL1]
    · have := DerivationFormula.up_algebraMap hS hL1 (1 : k); rw [map_one, map_one] at this; exact this.symm
    · exact (DerivationFormula.up_zero hS hL1).symm
  have hmain : ∀ f ∈ S.liftFieldAlgClosure, θ f = transportedTowerDerivation S p f := by
    intro f hf
    have : CharZero Q := charZero_of_injective_algebraMap (algebraMap k Q).injective
    have hint : IsIntegral Q f := isIntegral_of_le_intermediateField hFTQ hf.2.isIntegral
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
      | zero => rw [pow_zero]; exact one_mem_coefficientField hS
      | succ m ih => rw [pow_succ]; exact DerivationFormula.mul_mem_liftFieldAlgClosure hS hL1 ih hf

    have hθq := derivation_eval_polynomial θ q f
    rw [hq0, map_zero] at hθq
    have hDq : transportedTowerDerivation S p (q.eval f) =
        (∑ i ∈ Finset.range (q.natDegree + 1), transportedTowerDerivation S p (q.coeff i) * f ^ i) + q.derivative.eval f * transportedTowerDerivation S p f := by
      rw [Polynomial.eval_eq_sum_range, transportedTowerDerivation_sum hS hL1 p _ _ (fun i _ => DerivationFormula.mul_mem_liftFieldAlgClosure hS hL1 (hcF i) (hpow i)),
        Polynomial.derivative_eval, Polynomial.sum_over_range _ (by simp), Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [transportedTowerDerivation_mul hS hL1 p (hcF i) (hpow i), transportedTowerDerivation_pow hS hL1 p hf]
      ring
    rw [hq0, transportedTowerDerivation_zero hS hL1] at hDq
    have hcoef : ∀ i, θ (q.coeff i) = transportedTowerDerivation S p (q.coeff i) := fun i => ((hQ _).1 (hcQ i)).2
    simp only [hcoef] at hθq
    have : q.derivative.eval f * (θ f - transportedTowerDerivation S p f) = 0 := by linear_combination hDq - hθq
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hqd)
  refine ⟨θ, fun f hf => ?_, fun i => ?_⟩
  · rw [hmain f hf]
    exact DerivationFormula.up_spec hS hL1 (DerivationBasis.derivationToFun_mem_Ka (DerivationFormula.ev_mem_Ka_of_mem_liftFieldAlgClosure hS hL1 hf))
  · have hXF := (liftedMonomial_spec hS hL1 (hM i)).1
    have hXne := DerivationFormula.X_ne_zero hS hL1 (hM i)
    have hX : θ (S.liftedMonomial (M i)) = S.residueEvalInv (derivationToFun (S.coordDerivation p) (S.frame.valuePow (M i))) := by
      rw [hmain _ hXF]; unfold transportedTowerDerivation; rw [(liftedMonomial_spec hS hL1 (hM i)).2]
    have hn : θ (S.regularParams i) = S.scaledParam M i * S.residueEvalInv (derivationToFun (S.coordDerivation p) (S.frame.valuePow (M i))) := hθ (.inl i)
    unfold scaledParam at hn ⊢
    rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, hX, hn, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
    ring

end Final

end

open LocalToGlobal DerivationBasis in

theorem dualDerivationsExist (S : StrictHenselianSetting k Ω E) (hS : S.IsStandard) (hL1 : CoefficientFieldLifts S) : DualDerivationsExist S :=
  ⟨DerivationBasis.coordDerivation_isCoordDerivation hS, fun _M hM => ⟨DerivationBasis.exists_derivation_coordDerivation_omega hS hL1 hM, DerivationBasis.exists_derivation_dual_omega hS hL1 hM, DerivationBasis.derivation_eq_zero_of_residueCoordLift_omega hS hL1 hM⟩,
    DerivationBasis.up_residueCoord_eq_residueCoordLift hS hL1⟩

end Foliation.Curves.LocalToGlobal

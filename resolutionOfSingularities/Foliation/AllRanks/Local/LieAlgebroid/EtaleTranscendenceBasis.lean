import Foliation.AllRanks.Local.LieAlgebroid.EtaleCoordinateSetting
import Foliation.AllRanks.Local.RuleLists.FrameDerivationStability

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open IsLocalRing Curves.Local.Derivations Curves.LocalToGlobal StrictHenselianSetting RuleLists.FrameDerivation

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

theorem isTranscendenceBasis_coordinates_and_boundary (hS : S.IsStandardRings) : IsTranscendenceBasis k (CodimOne.CurvesInputs.paramCoordBasis S) := by
  have hL1 := coefficientFieldLifts_of_toIsStandardRings hS
  refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.2
    ⟨CodimOne.CurvesInputs.paramCoordBasis_algebraicIndependent hS hL1, ⟨fun a => ?_⟩⟩
  exact (IntermediateField.isAlgebraic_adjoin_iff (F := k) (E := E) (S := E)).1
    (CodimOne.CurvesInputs.isAlgebraic_paramCoordField hS hL1 a)

theorem derivation_mem_boundaryNormalization_on_localizedPolynomials (hS : S.IsStandardRings) (θ : Derivation k E E) (hc : ∀ q, θ (S.residueCoordLift q) ∈ S.kummerNormalization)
    (hn : ∀ j, θ (S.regularParams j) ∈ S.kummerNormalization) : ∀ a ∈ CodimOne.CurvesInputs.paramPolyLocalization S, θ a ∈ S.kummerNormalization := by
  have hH : Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams) ≤ S.kummerNormalization := CodimOne.CurvesInputs.adjoin_liftField_n_le_Osharp hS
  have hFT : ∀ x ∈ S.liftField, x ∈ S.kummerNormalization := fun x hx => hH (Algebra.subset_adjoin (Or.inl hx))

  let st : IntermediateField k E :=
    { carrier := {a | a ∈ S.liftField ∧ θ a ∈ S.kummerNormalization}
      mul_mem' := by
        rintro a b ⟨ha, hda⟩ ⟨hb, hdb⟩
        refine ⟨S.liftField.mul_mem ha hb, ?_⟩
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact S.kummerNormalization.add_mem (S.kummerNormalization.mul_mem (hFT a ha) hdb) (S.kummerNormalization.mul_mem (hFT b hb) hda)
      add_mem' := by
        rintro a b ⟨ha, hda⟩ ⟨hb, hdb⟩
        exact ⟨S.liftField.add_mem ha hb, by rw [map_add]; exact S.kummerNormalization.add_mem hda hdb⟩
      algebraMap_mem' := by
        intro c
        exact ⟨S.liftField.algebraMap_mem c, by rw [Derivation.map_algebraMap]; exact S.kummerNormalization.zero_mem⟩
      inv_mem' := by
        rintro a ⟨ha, hda⟩
        refine ⟨S.liftField.inv_mem ha, ?_⟩
        rw [Derivation.leibniz_inv, smul_eq_mul]
        exact S.kummerNormalization.mul_mem (S.kummerNormalization.neg_mem (S.kummerNormalization.pow_mem (hFT _ (S.liftField.inv_mem ha)) 2)) hda }
  have hFTst : S.liftField ≤ st := by
    rw [liftField, IntermediateField.adjoin_le_iff]
    rintro _ ⟨q, rfl⟩
    exact ⟨IntermediateField.subset_adjoin k _ ⟨q, rfl⟩, hc q⟩

  have hD : ∀ a ∈ Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams), θ a ∈ S.kummerNormalization := by
    intro a ha
    refine Algebra.adjoin_induction (p := fun x _ => θ x ∈ S.kummerNormalization) ?_ ?_ ?_ ?_ ha
    · rintro x (hx | ⟨j, rfl⟩)
      · exact (hFTst hx).2
      · exact hn j
    · intro r; rw [Derivation.map_algebraMap]; exact S.kummerNormalization.zero_mem
    · intro x y _ _ hx hy; rw [map_add]; exact S.kummerNormalization.add_mem hx hy
    · intro x y hx' hy' hx hy
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact S.kummerNormalization.add_mem (S.kummerNormalization.mul_mem (hH hx') hy) (S.kummerNormalization.mul_mem (hH hy') hx)

  have hC0 := CodimOne.CurvesInputs.paramPolyLocalization_le_Osharp hS
  intro a ha
  have ha' : a ∈ Algebra.adjoin k {z | ∃ a ∈ Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams),
      ∃ b ∈ Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams), b ∉ S.residueEvalKernel ∧ z = a / b} := ha
  have hgen : ∀ {z : E}, z ∈ {z | ∃ a ∈ Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams),
      ∃ b ∈ Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams), b ∉ S.residueEvalKernel ∧ z = a / b} → z ∈ S.kummerNormalization :=
    fun hz => hC0 (Algebra.subset_adjoin hz)
  refine Algebra.adjoin_induction (p := fun x _ => θ x ∈ S.kummerNormalization) ?_ ?_ ?_ ?_ ha'
  · rintro _ ⟨x, hx, y, hy, hyP, rfl⟩
    have hy1 : (1 : E) / y ∈ S.kummerNormalization := hgen ⟨1, Subalgebra.one_mem _, y, hy, hyP, rfl⟩
    have hxy : x / y ∈ S.kummerNormalization := hgen ⟨x, hx, y, hy, hyP, rfl⟩
    by_cases hy0 : y = 0
    · rw [hy0, div_zero, map_zero]; exact S.kummerNormalization.zero_mem
    have e : θ (x / y) = θ x * (1 / y) - (x / y) * (1 / y) * θ y := by
      rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      field_simp
    rw [e]
    exact S.kummerNormalization.sub_mem (S.kummerNormalization.mul_mem (hD x hx) hy1)
      (S.kummerNormalization.mul_mem (S.kummerNormalization.mul_mem hxy hy1) (hD y hy))
  · intro r; rw [Derivation.map_algebraMap]; exact S.kummerNormalization.zero_mem
  · intro x y _ _ hx hy; rw [map_add]; exact S.kummerNormalization.add_mem hx hy
  · intro x y hx' hy' hx hy
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact S.kummerNormalization.add_mem (S.kummerNormalization.mul_mem (hC0 hx') hy) (S.kummerNormalization.mul_mem (hC0 hy') hx)

theorem derivation_mapsTo_boundaryNormalization_of_localizedPolynomials (hS : S.IsStandardRings) (θ : Derivation k E E) (hC : ∀ a ∈ CodimOne.CurvesInputs.paramPolyLocalization S, θ a ∈ S.kummerNormalization) :
    ∀ h ∈ S.kummerNormalization, θ h ∈ S.kummerNormalization := by
  letI : Algebra (CodimOne.CurvesInputs.paramPolyLocalization S) S.kummerNormalization :=
    (Subalgebra.inclusion (CodimOne.CurvesInputs.paramPolyLocalization_le_Osharp hS)).toRingHom.toAlgebra
  haveI : IsScalarTower k (CodimOne.CurvesInputs.paramPolyLocalization S) S.kummerNormalization := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.FormallyEtale (CodimOne.CurvesInputs.paramPolyLocalization S) S.kummerNormalization :=
    Curves.Local.Uniformization.formallyEtale_of_essentiallyEtale (CodimOne.CurvesInputs.Osharp_essentiallyEtale_over_paramPolyLocalization hS)
  haveI : IsScalarTower (CodimOne.CurvesInputs.paramPolyLocalization S) S.kummerNormalization E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let D0 : Derivation k (CodimOne.CurvesInputs.paramPolyLocalization S) S.kummerNormalization := Derivation.mk'
    { toFun := fun c => ⟨θ c, hC c c.2⟩
      map_add' := fun a b => Subtype.ext (by simp)
      map_smul' := fun c a => Subtype.ext (by simp) }
    (fun a b => Subtype.ext (by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      show θ ((a : E) * (b : E)) = (a : E) * θ b + (b : E) * θ a
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]))
  obtain ⟨D', hD'⟩ := Desingularization.SemistableReduction.ImmediateExtensions.DerivationBound.exists_comp_algebraMap_eq_of_formallyEtale (R := k) (S := CodimOne.CurvesInputs.paramPolyLocalization S) (T := S.kummerNormalization) (M := S.kummerNormalization) D0
  let D1 : Derivation k S.kummerNormalization E := (Algebra.linearMap S.kummerNormalization E).compDer D'
  let D2 : Derivation k S.kummerNormalization E := Derivation.mk'
    { toFun := fun h => θ h
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }
    (fun a b => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      show θ ((a : E) * (b : E)) = a • θ b + b • θ a
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      rfl)
  have hU : D1 = D2 := by
    refine Desingularization.SemistableReduction.ImmediateExtensions.DerivationBound.ext_of_formallyUnramified (R := k) (S := CodimOne.CurvesInputs.paramPolyLocalization S) (T := S.kummerNormalization) (M := E) D1 D2 fun s => ?_
    show ((D' (algebraMap _ S.kummerNormalization s) : S.kummerNormalization) : E) = θ (s : E)
    rw [hD' s]
    rfl
  intro h hh
  have := congrArg (fun D : Derivation k S.kummerNormalization E => D ⟨h, hh⟩) hU
  have e2 : θ h = ((D' ⟨h, hh⟩ : S.kummerNormalization) : E) := this.symm
  rw [e2]
  exact (D' ⟨h, hh⟩).2

end Foliation.AllRanks.Local.LieAlgebroid

import Desingularization.FunctorialResolution.JetTubes.JetSetup.GluingGenerators
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

private theorem exists_field_point {B C D : Type u} [CommRing B] [CommRing C] [CommRing D]
    [IsLocalRing D] (φ : B →+* C) (hs : Function.Surjective (PrimeSpectrum.comap φ)) (ψ : B →+* D) :
    ∃ (L : Type u) (_ : Field L) (α : C →+* L) (β : D →+* L),
      (∀ r, α (φ r) = β (ψ r)) ∧ ∀ x ∈ IsLocalRing.maximalIdeal D, β x = 0 := by
  classical
  let p : Ideal B := (IsLocalRing.maximalIdeal D).comap ψ
  have : p.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨Q, hQ⟩ := hs ⟨p, inferInstance⟩
  have hQp : p = Q.asIdeal.comap φ := by
    have := congrArg PrimeSpectrum.asIdeal hQ
    simpa using this.symm
  let a₁ : p.ResidueField →+* Q.asIdeal.ResidueField := Ideal.ResidueField.map p Q.asIdeal φ hQp
  let a₂ : p.ResidueField →+* (IsLocalRing.maximalIdeal D).ResidueField :=
    Ideal.ResidueField.map p (IsLocalRing.maximalIdeal D) ψ rfl
  let : Algebra p.ResidueField Q.asIdeal.ResidueField := a₁.toAlgebra
  let : Algebra p.ResidueField (IsLocalRing.maximalIdeal D).ResidueField := a₂.toAlgebra
  have : Nontrivial (TensorProduct p.ResidueField Q.asIdeal.ResidueField (IsLocalRing.maximalIdeal D).ResidueField) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left _ _ _ a₂.injective
  obtain ⟨M, hM⟩ := Ideal.exists_maximal
    (TensorProduct p.ResidueField Q.asIdeal.ResidueField (IsLocalRing.maximalIdeal D).ResidueField)
  have key : ∀ y : p.ResidueField,
      TensorProduct.tmul p.ResidueField (algebraMap _ Q.asIdeal.ResidueField y) (1 : (IsLocalRing.maximalIdeal D).ResidueField) =
        TensorProduct.tmul p.ResidueField (1 : Q.asIdeal.ResidueField) (algebraMap _ (IsLocalRing.maximalIdeal D).ResidueField y) := by
    intro y
    rw [Algebra.algebraMap_eq_smul_one y, Algebra.algebraMap_eq_smul_one y, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul]
  refine ⟨_, Ideal.Quotient.field M,
    (Ideal.Quotient.mk M).comp
      ((Algebra.TensorProduct.includeLeftRingHom).comp (algebraMap C Q.asIdeal.ResidueField)),
    (Ideal.Quotient.mk M).comp
      ((Algebra.TensorProduct.includeRight (R := p.ResidueField)
        (A := Q.asIdeal.ResidueField)).toRingHom.comp (algebraMap D (IsLocalRing.maximalIdeal D).ResidueField)),
    fun r => ?_, fun x hx => ?_⟩
  · have e₁ : algebraMap C Q.asIdeal.ResidueField (φ r) = a₁ (algebraMap B p.ResidueField r) :=
      (Ideal.ResidueField.map_algebraMap _ _ _ _ r).symm
    have e₂ : algebraMap D (IsLocalRing.maximalIdeal D).ResidueField (ψ r) =
        a₂ (algebraMap B p.ResidueField r) :=
      (Ideal.ResidueField.map_algebraMap _ _ _ _ r).symm
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeLeftRingHom_apply, Algebra.TensorProduct.includeRight_apply, e₁, e₂]
    exact congrArg (Ideal.Quotient.mk M) (key _)
  · have : algebraMap D (IsLocalRing.maximalIdeal D).ResidueField x = 0 :=
      Ideal.algebraMap_residueField_eq_zero.mpr hx
    simp [this]

private theorem exists_injective_local_lift {B C D : Type u} [CommRing B] [CommRing C] [CommRing D]
    [IsLocalRing D] (φ : B →+* C) (hφ : φ.Smooth)
    (hs : Function.Surjective (PrimeSpectrum.comap φ)) (ψ : B →+* D) :
    ∃ (D' : Type u) (_ : CommRing D') (_ : IsLocalRing D') (ι : D →+* D') (η : C →+* D'),
      Function.Injective ι ∧ η.comp φ = ι.comp ψ := by
  classical
  obtain ⟨L, _, α, β, hαβ, hβ⟩ := exists_field_point φ hs ψ
  let : Algebra B C := φ.toAlgebra
  let : Algebra B D := ψ.toAlgebra
  let : Algebra B L := (β.comp ψ).toAlgebra
  have : Module.Flat B C := hφ.flat
  let θ : TensorProduct B D C →ₐ[B] L :=
    Algebra.TensorProduct.lift (⟨β, fun _ => rfl⟩ : D →ₐ[B] L) (⟨α, fun r => hαβ r⟩ : C →ₐ[B] L)
      (fun _ _ => Commute.all _ _)
  let P : Ideal (TensorProduct B D C) := RingHom.ker θ
  have : P.IsPrime := RingHom.ker_isPrime θ
  have hP : ∀ x ∈ IsLocalRing.maximalIdeal D, algebraMap D (TensorProduct B D C) x ∈ P := by
    intro x hx
    show θ (algebraMap D (TensorProduct B D C) x) = 0
    rw [Algebra.TensorProduct.algebraMap_apply]
    simp only [θ, Algebra.TensorProduct.lift_tmul]
    simp [hβ x hx]
  let D' := Localization.AtPrime P
  let ι : D →+* D' := algebraMap D D'
  have : Module.Flat D D' := Module.Flat.trans D (TensorProduct B D C) D'
  have : IsLocalHom (algebraMap D D') := by
    refine ⟨fun x hx => ?_⟩
    have hx' : IsUnit (algebraMap (TensorProduct B D C) D' (algebraMap D (TensorProduct B D C) x)) := by
      rwa [← IsScalarTower.algebraMap_apply]
    rw [IsLocalization.AtPrime.isUnit_to_map_iff D' P] at hx'
    by_contra hnu
    exact hx' (hP x ((IsLocalRing.mem_maximalIdeal x).mpr hnu))
  have : Module.FaithfullyFlat D D' := Module.FaithfullyFlat.of_flat_of_isLocalHom
  refine ⟨D', inferInstance, inferInstance, ι,
    (algebraMap (TensorProduct B D C) D').comp (Algebra.TensorProduct.includeRight (R := B) (A := D)).toRingHom,
    FaithfulSMul.algebraMap_injective D D', ?_⟩
  ext r
  simp only [RingHom.comp_apply, ι]
  rw [IsScalarTower.algebraMap_apply D (TensorProduct B D C) D']
  congr 1
  change TensorProduct.tmul B (1 : D) (algebraMap B C r) = algebraMap D (TensorProduct B D C) (algebraMap B D r)
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one (A := C) r,
    Algebra.algebraMap_eq_smul_one (A := D) r, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  rfl

set_option maxHeartbeats 4000000 in
theorem charts_glue_one_side (hL : S.SmoothChartsExist) {h h' : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (hh' : S.baseEmbedding h' ≠ 0)
    (hm : h ∈ S.quotientIdealA) (hm' : h' ∈ S.quotientIdealA) (𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)) (𝔞' 𝔟' : Ideal (S.DilatationPolynomialRing h'))
    (hT : S.chartParameter h ^ S.innerBound ∈ 𝔞) (hc : ∀ φ, S.IsCoordinateCompatible h φ → S.BlowupChartCharacterizesFrameLocus h φ 𝔞 𝔟)
    (hc' : ∀ φ', S.IsCoordinateCompatible h' φ' → S.BlowupChartCharacterizesFrameLocus h' φ' 𝔞' 𝔟') {b : S.DilatationPolynomialRing h} (hb : b ∈ 𝔟)
    (R : Subalgebra k S.AmbientFunctionField) (f : S.DilatationPolynomialRing h →+* R) (hf : ∀ z, (f z : S.AmbientFunctionField) = toField hh z)
    (f' : S.DilatationPolynomialRing h' →+* R) (hf' : ∀ z, (f' z : S.AmbientFunctionField) = toField hh' z) (hinv : (S.baseEmbedding h')⁻¹ ∈ R)
    (hbu : IsUnit (f b)) (D : Type u) [CommRing D] [IsLocalRing D] (g : R →+* D)
    (h𝔞 : 𝔞 ≤ RingHom.ker (g.comp f)) : 𝔞' ≤ RingHom.ker (g.comp f') := by
  obtain ⟨φ, hφ1, hφ2, hφs, hφsurj⟩ := hL.1 h hm
  obtain ⟨φ', hφ'1, hφ'2, -, -⟩ := hL.1 h' hm'
  obtain ⟨D', _, _, ι, η, hι, hηφ⟩ := exists_injective_local_lift (B := S.DilatationPolynomialRing h)
    (C := S.ChartLocalization h) (D := D) φ hφs hφsurj (g.comp f)
  let : Algebra k D' :=
    ((η.comp (algebraMap S.ParameterRing (S.ChartLocalization h))).comp (algebraMap k S.ParameterRing)).toAlgebra
  let ξ : S.ParameterRing →ₐ[k] D' :=
    { η.comp (algebraMap S.ParameterRing (S.ChartLocalization h)) with commutes' := fun _ => rfl }
  have hηφ' : ∀ z, η (φ z) = ι (g (f z)) := fun z => RingHom.congr_fun hηφ z
  
  have hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) :=
    (IsLocalization.Away.algebraMap_isUnit _).map η
  have hlift : IsLocalization.Away.lift (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)) hu = η := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))
    refine RingHom.ext fun x => ?_
    simp only [RingHom.comp_apply]
    rw [IsLocalization.Away.lift, IsLocalization.lift_eq]
    rfl
  have ht : S.tValue ξ ^ S.innerBound = 0 := by
    have h1 : φ (S.chartParameter h) =
        algebraMap S.ParameterRing (S.ChartLocalization h) (MvPolynomial.X none) := by
      show φ (MvPolynomial.C _) = _
      rw [hφ1, coordinateMap_parameter]
    calc S.tValue ξ ^ S.innerBound
        = η (φ (S.chartParameter h ^ S.innerBound)) := by rw [map_pow, map_pow, h1]; rfl
      _ = ι (g (f (S.chartParameter h ^ S.innerBound))) := hηφ' _
      _ = 0 := by rw [show g (f _) = 0 from RingHom.mem_ker.mp (h𝔞 hT), map_zero]
  
  have key := hc φ ⟨hφ1, hφ2⟩ D' ξ hu ht
  rw [hlift, hηφ] at key
  have hF : S.InFormalFiber (S.uValues ξ) (S.baseMap ξ).toRingHom (S.tValue ξ) := by
    refine key.mpr ⟨fun x hx => ?_, Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hb) ?_⟩
    · rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp (h𝔞 hx), map_zero]
    · exact (hbu.map g).map ι
  
  let c : S.DilatationPolynomialRing h := MvPolynomial.C ((algebraMap (S.LocalizedParameterRing h)
    (S.chartDilatation h)) ((algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h))
      (MvPolynomial.rename Sum.inl h')))
  have hfu : IsUnit (f c) := by
    have hcoe : ((f c : R) : S.AmbientFunctionField) = S.baseEmbedding h' := by
      rw [hf, gluing_toFunctionField_C, polynomialEmbed_rename]
    refine IsUnit.of_mul_eq_one (⟨(S.baseEmbedding h')⁻¹, hinv⟩ : R) (Subtype.ext ?_)
    show ((f c : R) : S.AmbientFunctionField) * (S.baseEmbedding h')⁻¹ = 1
    rw [hcoe]
    exact mul_inv_cancel₀ hh'
  have hu' : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h'))) := by
    have e : φ c = algebraMap S.ParameterRing (S.ChartLocalization h)
        (S.parameterSubstitution (MvPolynomial.rename Sum.inl h')) := hφ1 _
    have : ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h')) = ι (g (f c)) := by
      calc ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h'))
          = η (algebraMap S.ParameterRing (S.ChartLocalization h)
              (S.parameterSubstitution (MvPolynomial.rename Sum.inl h'))) := rfl
        _ = η (φ c) := by rw [e]
        _ = ι (g (f c)) := hηφ' c
    rw [this]
    exact (hfu.map g).map ι
  
  have key' := hc' φ' ⟨hφ'1, hφ'2⟩ D' ξ hu' ht
  have hagree := chart_maps_agree hh hh' φ ⟨hφ1, hφ2⟩ φ' ⟨hφ'1, hφ'2⟩ R f hf f' hf' hinv (ι.comp g) η
    (by rw [hηφ]; rfl) (IsLocalization.Away.lift _ hu')
    (fun x => by rw [IsLocalization.Away.lift, IsLocalization.lift_eq]; rfl)
  rw [hagree] at key'
  intro x hx
  rw [RingHom.mem_ker]
  apply hι
  rw [map_zero]
  have := (key'.mp hF).1 hx
  rwa [RingHom.mem_ker] at this

private theorem mem_of_forall_local {R : Type u} [CommRing R] (I : Ideal R) (r : R)
    (H : ∀ (D : Type u) [CommRing D] [IsLocalRing D] (g : R →+* D), I ≤ RingHom.ker g → g r = 0) :
    r ∈ I := by
  classical
  by_contra hr
  let J : Ideal (R ⧸ I) := (Submodule.span (R ⧸ I) {Ideal.Quotient.mk I r}).annihilator
  have hJ : J ≠ ⊤ := by
    intro htop
    have h1 : (1 : R ⧸ I) ∈ J := htop ▸ Submodule.mem_top
    rw [Submodule.mem_annihilator_span_singleton, one_smul, Ideal.Quotient.eq_zero_iff_mem] at h1
    exact hr h1
  obtain ⟨𝔪, h𝔪, hJ𝔪⟩ := Ideal.exists_le_maximal J hJ
  have := h𝔪.isPrime
  have := H (Localization.AtPrime 𝔪) ((algebraMap (R ⧸ I) (Localization.AtPrime 𝔪)).comp (Ideal.Quotient.mk I))
    (fun x hx => by
      rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero])
  rw [RingHom.comp_apply, IsLocalization.map_eq_zero_iff 𝔪.primeCompl] at this
  obtain ⟨⟨s, hs⟩, hsr⟩ := this
  exact hs (hJ𝔪 ((Submodule.mem_annihilator_span_singleton _ _).mpr (by simpa [smul_eq_mul] using hsr)))

theorem charts_glue : S.CenterSpansAgree := by
  intro hL h h' hh hh' hm hm' 𝔞 𝔟 𝔞' 𝔟' hT hT' hc hc' b hb b' hb' hb0 hb0' R hR hR'
  have hsub : ∀ {A : Subalgebra k S.AmbientFunctionField}, R ∈ LogRegularModels.spec A → A ≤ R := by
    intro A hA x hx
    obtain ⟨p, -, rfl⟩ := hA
    exact Algebra.subset_adjoin (Or.inl hx)
  have hA := hsub hR
  have hA' := hsub hR'
  let f : S.DilatationPolynomialRing h →+* R :=
    (toField hh).codRestrict R (fun z => hA (toField_mem_localizedChart hh b z))
  let f' : S.DilatationPolynomialRing h' →+* R :=
    (toField hh').codRestrict R (fun z => hA' (toField_mem_localizedChart hh' b' z))
  have hinv : (S.baseEmbedding h)⁻¹ ∈ R :=
    hA (Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr rfl))))
  have hinv' : (S.baseEmbedding h')⁻¹ ∈ R :=
    hA' (Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr rfl))))
  have hbu : IsUnit (f b) :=
    IsUnit.of_mul_eq_one (⟨(toField hh b)⁻¹, hA (Algebra.subset_adjoin (Or.inr rfl))⟩ : R)
      (Subtype.ext (show toField hh b * (toField hh b)⁻¹ = 1 from mul_inv_cancel₀ hb0))
  have hbu' : IsUnit (f' b') :=
    IsUnit.of_mul_eq_one (⟨(toField hh' b')⁻¹, hA' (Algebra.subset_adjoin (Or.inr rfl))⟩ : R)
      (Subtype.ext (show toField hh' b' * (toField hh' b')⁻¹ = 1 from mul_inv_cancel₀ hb0'))
  
  have toSpan : ∀ {hx : MvPolynomial (Fin S.L) k} (hhx : S.baseEmbedding hx ≠ 0)
      (F : S.DilatationPolynomialRing hx →+* R) (hF : ∀ z, (F z : S.AmbientFunctionField) = toField hhx z)
      (𝔠 : Ideal (S.DilatationPolynomialRing hx)) (y : R), y ∈ Ideal.map F 𝔠 →
      (y : S.AmbientFunctionField) ∈ Submodule.span R (toField hhx '' 𝔠) := by
    intro hx hhx F hF 𝔠 y hy
    induction hy using Submodule.span_induction with
    | mem x hx' =>
      obtain ⟨a, ha, rfl⟩ := hx'
      exact Submodule.subset_span ⟨a, ha, (hF a).symm⟩
    | zero => simp
    | add x y _ _ hx hy => simpa using add_mem hx hy
    | smul r x _ hx => simpa [Algebra.smul_def] using Submodule.smul_mem _ r hx
  unfold LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have hmem : f x ∈ Ideal.map f' 𝔞' := mem_of_forall_local _ _ (fun D _ _ g hg =>
      RingHom.mem_ker.mp (charts_glue_one_side hL hh' hh hm' hm 𝔞' 𝔟' 𝔞 𝔟 hT' hc' hc hb' R f'
        (fun _ => rfl) f (fun _ => rfl) hinv hbu' D g (fun a ha => hg (Ideal.mem_map_of_mem f' ha)) hx))
    exact toSpan hh' f' (fun _ => rfl) 𝔞' _ hmem
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have hmem : f' x ∈ Ideal.map f 𝔞 := mem_of_forall_local _ _ (fun D _ _ g hg =>
      RingHom.mem_ker.mp (charts_glue_one_side hL hh hh' hm hm' 𝔞 𝔟 𝔞' 𝔟' hT hc hc' hb R f
        (fun _ => rfl) f' (fun _ => rfl) hinv' hbu D g (fun a ha => hg (Ideal.mem_map_of_mem f ha)) hx))
    exact toSpan hh f (fun _ => rfl) 𝔞 _ hmem

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes

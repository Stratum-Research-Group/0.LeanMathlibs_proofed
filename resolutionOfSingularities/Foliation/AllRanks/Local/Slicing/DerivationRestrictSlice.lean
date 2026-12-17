import Foliation.AllRanks.Local.Slicing.SliceFoliationRankParts
import Foliation.AllRanks.Local.Slicing.SliceFlatDerivations
import Foliation.AllRanks.Local.Slicing.SliceFoliationInvolutive
import Foliation.AllRanks.Local.Slicing.SliceGrading
import Foliation.AllRanks.Local.Slicing.SliceRegularity
import Foliation.CodimOne.PowerSeries.TranscendenceBasisDualDerivations
import Foliation.CodimOne.PowerSeries.FracDerivationLogFrame
import Foliation.Algebra.DerivationAlgebraicExtension

universe u

namespace Foliation.AllRanks.Local.Slicing

section

open IsLocalRing Statement.RationalCharts Slicing

section Gen

variable {k L : Type u} [Field k] [CharZero k] [Field L] [Algebra k L]

theorem exists_derivation_extend_of_subalgebra_algebraic (A : Subalgebra k L) (K0 : IntermediateField k L) [Algebra.IsAlgebraic K0 L]
    (hK : ∀ x ∈ K0, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) (D : Derivation k A A) :
    ∃ D' : Derivation k L L, ∀ a : A, D' (a : L) = (D a : L) := by
  classical
  have hinj : Function.Injective (A.val) := Subtype.val_injective
  let φ : FractionRing A →ₐ[k] L := IsFractionRing.liftAlgHom (K := FractionRing A) hinj
  have hφ : ∀ a : A, φ (algebraMap A (FractionRing A) a) = (a : L) := fun a =>
    IsFractionRing.liftAlgHom_apply hinj _ |>.trans (IsLocalization.lift_eq _ a)
  let F : IntermediateField k L := φ.fieldRange
  let e : FractionRing A ≃ₐ[k] F := AlgEquiv.ofInjectiveField φ
  have he : ∀ y, ((e y : F) : L) = φ y := fun y => rfl
  have hle : ∀ x ∈ K0, x ∈ F := by
    intro x hx
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hK x hx
    refine ⟨algebraMap A (FractionRing A) ⟨a, ha⟩ / algebraMap A (FractionRing A) ⟨b, hb⟩, ?_⟩
    show φ (_ / _) = _
    rw [map_div₀, hφ, hφ]
  have halg : Algebra.IsAlgebraic F L := by
    refine ⟨fun x => ?_⟩
    obtain ⟨p, hp0, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K0) x
    have hle' : K0 ≤ F := fun c hc => hle c hc
    let ι : K0 →+* F := (IntermediateField.inclusion hle').toRingHom
    refine ⟨p.map ι, (Polynomial.map_ne_zero_iff ι.injective).mpr hp0, ?_⟩
    have hc : (algebraMap F L).comp ι = algebraMap K0 L := by ext; rfl
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc]
    rw [Polynomial.aeval_def] at hpx
    exact hpx
  let d : Derivation k F L := CodimOne.PowerSeries.transportDerivation F e (CodimOne.PowerSeries.fractionRingDerivation D)
  obtain ⟨D', hD'⟩ := CodimOne.PowerSeries.exists_derivation_extend_of_isAlgebraic F d
  refine ⟨D', fun a => ?_⟩
  have h1 := hD' (e (algebraMap A (FractionRing A) a))
  have h2 : algebraMap F L (e (algebraMap A (FractionRing A) a)) = (a : L) := by
    show ((e _ : F) : L) = _
    rw [he, hφ]
  rw [h2] at h1
  rw [h1]
  show ((e (CodimOne.PowerSeries.fractionRingDerivation D (e.symm (e (algebraMap A (FractionRing A) a)))) : F) : L) = _
  rw [AlgEquiv.symm_apply_apply, CodimOne.PowerSeries.fractionRingDerivation_algebraMap, he, hφ]

end Gen

section Slice

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} (P : SliceChoices D) {EH : Type u} [Field EH] [Algebra k EH] (jH : P.chart.R →ₐ[k] EH)
variable {n ρ : ℕ}

theorem sliceMapExtendByZero_mem_sliceScaledNormalization_of_mem_scaledBoundaryNormalization (hP : P.IsAdmissible n ρ) {t : E} (ht : t ∈ scaledBoundaryNormalization P.chart P.boundaryScale) : P.sliceMapExtendByZero jH t ∈ P.sliceScaledNormalization jH := by
  have h2 : t ∈ P.chart.R := scaledBoundaryNormalization_le_R P hP ht
  rw [sliceMapExtendByZero_apply_of_mem_R P jH h2]
  exact (mem_sliceScaledNormalization_iff P jH).2 ⟨⟨t, h2⟩, ht, rfl⟩

theorem sliceMapExtendByZero_apply_eq_of_sliceMap_eq (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) {θ : Derivation k E E} (hθ : θ ∈ P.sliceTangentDerivations)
    {a b : P.chart.R} (ha : (a : E) ∈ scaledBoundaryNormalization P.chart P.boundaryScale) (hb : (b : E) ∈ scaledBoundaryNormalization P.chart P.boundaryScale) (hab : jH a = jH b) :
    P.sliceMapExtendByZero jH (θ a) = P.sliceMapExtendByZero jH (θ b) := by
  have hsub : ((a : E) - b) ∈ scaledBoundaryNormalization P.chart P.boundaryScale := sub_mem ha hb
  have h0 : P.sliceMapExtendByZero jH ((a : E) - b) = 0 := by
    rw [sliceMapExtendByZero_sub P jH a.2 b.2, sliceMapExtendByZero_coe, sliceMapExtendByZero_coe, hab, sub_self]
  obtain ⟨w, hw, hwe⟩ := exists_eq_ut_mul_of_sliceMapExtendByZero_eq_zero P jH hP hj hsub h0
  have hθa : θ a ∈ P.chart.R := scaledBoundaryNormalization_le_R P hP (hθ.1.2.1 _ ha)
  have hθb : θ b ∈ P.chart.R := scaledBoundaryNormalization_le_R P hP (hθ.1.2.1 _ hb)
  have hθw : θ w ∈ P.chart.R := scaledBoundaryNormalization_le_R P hP (hθ.1.2.1 _ hw)
  have e : θ a - θ b = P.sliceElement * θ w := by
    rw [← map_sub, hwe, Derivation.leibniz, hθ.2, smul_zero, add_zero, smul_eq_mul]
  rw [← sub_eq_zero, ← sliceMapExtendByZero_sub P jH hθa hθb, e, sliceMapExtendByZero_mul P jH (ut_mem_R P hP) hθw, sliceMapExtendByZero_ut_eq_zero P jH hj hP, zero_mul]

theorem sliceMapExtendByZero_smul {x : E} (hx : x ∈ P.chart.R) (c : k) : P.sliceMapExtendByZero jH (c • x) = c • P.sliceMapExtendByZero jH x := by
  rw [sliceMapExtendByZero_apply_of_mem_R P jH (Subalgebra.smul_mem _ hx c), sliceMapExtendByZero_apply_of_mem_R P jH hx, ← map_smul]; rfl

noncomputable def sliceRestrictDerivationFun (hP : P.IsAdmissible n ρ) {θ : Derivation k E E} (hθ : θ ∈ P.foliationLogDerivations) (w : P.sliceScaledNormalization jH) : P.sliceScaledNormalization jH :=
  ⟨P.sliceMapExtendByZero jH (θ ((Classical.choose ((mem_sliceScaledNormalization_iff P jH).1 w.2) : P.chart.R) : E)),
    sliceMapExtendByZero_mem_sliceScaledNormalization_of_mem_scaledBoundaryNormalization P jH hP (hθ.2.1 _ (Classical.choose_spec ((mem_sliceScaledNormalization_iff P jH).1 w.2)).1)⟩

theorem sliceRestrictDerivationFun_spec (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) {θ : Derivation k E E} (hθ : θ ∈ P.sliceTangentDerivations)
    (w : P.sliceScaledNormalization jH) (o : P.chart.R) (ho : (o : E) ∈ scaledBoundaryNormalization P.chart P.boundaryScale) (hw : jH o = (w : EH)) :
    (sliceRestrictDerivationFun P jH hP hθ.1 w : EH) = P.sliceMapExtendByZero jH (θ o) := by
  have hs := Classical.choose_spec ((mem_sliceScaledNormalization_iff P jH).1 w.2)
  show P.sliceMapExtendByZero jH (θ _) = _
  exact sliceMapExtendByZero_apply_eq_of_sliceMap_eq P jH hP hj hθ hs.1 ho (hs.2.trans hw.symm)

noncomputable def sliceRestrictDerivation (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) {θ : Derivation k E E} (hθ : θ ∈ P.sliceTangentDerivations) :
    Derivation k (P.sliceScaledNormalization jH) (P.sliceScaledNormalization jH) :=
  Derivation.mk'
    { toFun := sliceRestrictDerivationFun P jH hP hθ.1
      map_add' := fun w₁ w₂ => by
        obtain ⟨o₁, ho₁, h₁⟩ := (mem_sliceScaledNormalization_iff P jH).1 w₁.2
        obtain ⟨o₂, ho₂, h₂⟩ := (mem_sliceScaledNormalization_iff P jH).1 w₂.2
        have hR₁ := scaledBoundaryNormalization_le_R P hP (hθ.1.2.1 _ ho₁)
        have hR₂ := scaledBoundaryNormalization_le_R P hP (hθ.1.2.1 _ ho₂)
        apply Subtype.ext
        rw [Subalgebra.coe_add, sliceRestrictDerivationFun_spec P jH hP hj hθ w₁ o₁ ho₁ h₁, sliceRestrictDerivationFun_spec P jH hP hj hθ w₂ o₂ ho₂ h₂,
          sliceRestrictDerivationFun_spec P jH hP hj hθ (w₁ + w₂) (o₁ + o₂) (by simpa using add_mem ho₁ ho₂)
            (by rw [map_add, h₁, h₂, Subalgebra.coe_add]),
          ← sliceMapExtendByZero_add P jH hR₁ hR₂]
        congr 1
        simp
      map_smul' := fun c w => by
        obtain ⟨o, ho, h⟩ := (mem_sliceScaledNormalization_iff P jH).1 w.2
        have hR := scaledBoundaryNormalization_le_R P hP (hθ.1.2.1 _ ho)
        apply Subtype.ext
        rw [RingHom.id_apply, Subalgebra.coe_smul, sliceRestrictDerivationFun_spec P jH hP hj hθ w o ho h,
          sliceRestrictDerivationFun_spec P jH hP hj hθ (c • w) (c • o) (by simpa using Subalgebra.smul_mem _ ho c)
            (by rw [map_smul, h, Subalgebra.coe_smul])]
        have e1 : θ ((c • o : P.chart.R) : E) = c • θ o := by
          rw [Subalgebra.coe_smul, Derivation.map_smul]
        rw [e1, sliceMapExtendByZero_smul P jH hR c] }
    (fun w₁ w₂ => by
      obtain ⟨o₁, ho₁, h₁⟩ := (mem_sliceScaledNormalization_iff P jH).1 w₁.2
      obtain ⟨o₂, ho₂, h₂⟩ := (mem_sliceScaledNormalization_iff P jH).1 w₂.2
      have hR₁ := scaledBoundaryNormalization_le_R P hP (hθ.1.2.1 _ ho₁)
      have hR₂ := scaledBoundaryNormalization_le_R P hP (hθ.1.2.1 _ ho₂)
      apply Subtype.ext
      simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, Subalgebra.coe_add, Subalgebra.coe_mul]
      rw [sliceRestrictDerivationFun_spec P jH hP hj hθ w₁ o₁ ho₁ h₁, sliceRestrictDerivationFun_spec P jH hP hj hθ w₂ o₂ ho₂ h₂,
        sliceRestrictDerivationFun_spec P jH hP hj hθ (w₁ * w₂) (o₁ * o₂) (by simpa using mul_mem ho₁ ho₂)
          (by rw [map_mul, h₁, h₂, Subalgebra.coe_mul])]
      have e1 : θ ((o₁ * o₂ : P.chart.R) : E) = (o₁ : E) * θ o₂ + (o₂ : E) * θ o₁ := by
        rw [Subalgebra.coe_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      rw [e1, sliceMapExtendByZero_add P jH (P.chart.R.mul_mem o₁.2 hR₂) (P.chart.R.mul_mem o₂.2 hR₁), sliceMapExtendByZero_mul P jH o₁.2 hR₂,
        sliceMapExtendByZero_mul P jH o₂.2 hR₁, sliceMapExtendByZero_coe, sliceMapExtendByZero_coe, h₁, h₂])

theorem sliceRestrictDerivation_spec (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) {θ : Derivation k E E} (hθ : θ ∈ P.sliceTangentDerivations)
    (w : P.sliceScaledNormalization jH) (o : P.chart.R) (ho : (o : E) ∈ scaledBoundaryNormalization P.chart P.boundaryScale) (hw : jH o = (w : EH)) :
    (sliceRestrictDerivation P jH hP hj hθ w : EH) = P.sliceMapExtendByZero jH (θ o) :=
  sliceRestrictDerivationFun_spec P jH hP hj hθ w o ho hw

theorem derivation_ext_of_eqOn_sliceScaledNormalization (hj : P.IsSliceMap jH) {D₁ D₂ : Derivation k EH EH} (h : ∀ w ∈ P.sliceScaledNormalization jH, D₁ w = D₂ w) :
    D₁ = D₂ := by
  let Dd := D₁ - D₂
  have h0 : ∀ w ∈ (P.sliceBaseRing jH : Set EH), Dd w = 0 := fun w hw => by
    show D₁ w - D₂ w = 0
    rw [h w (mem_sliceScaledNormalization_and_sliceField_of_mem_sliceBaseRing P jH hw).1, sub_self]
  have hK : ∀ z ∈ P.sliceField jH, Dd z = 0 :=
    Algebra.derivation_eq_zero_of_mem_adjoin (F := k) Dd (fun c => Dd.map_algebraMap c) (P.sliceBaseRing jH : Set EH) h0
  haveI : CharZero (P.sliceField jH) := charZero_of_injective_algebraMap (algebraMap k (P.sliceField jH)).injective
  have hall : ∀ a, Dd a = 0 := fun a =>
    Algebra.derivation_eq_zero_of_isAlgebraic (E := P.sliceField jH) Dd (fun c => hK c c.2) (hj.2.2.isAlgebraic a)
  refine Derivation.ext fun a => ?_
  have := hall a
  rwa [Derivation.sub_apply, sub_eq_zero] at this

theorem exists_derivation_extend_sliceRestrictDerivation (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) {θ : Derivation k E E} (hθ : θ ∈ P.sliceTangentDerivations) :
    ∃ δ : Derivation k EH EH, ∀ w : P.sliceScaledNormalization jH, δ (w : EH) = (sliceRestrictDerivation P jH hP hj hθ w : EH) := by
  haveI : Algebra.IsAlgebraic (P.sliceField jH) EH := hj.2.2
  refine exists_derivation_extend_of_subalgebra_algebraic (P.sliceScaledNormalization jH) (P.sliceField jH) (fun x hx => ?_) _
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := mem_fractions_sliceBaseRing_of_mem_sliceField P jH hx
  exact ⟨a, (mem_sliceScaledNormalization_and_sliceField_of_mem_sliceBaseRing P jH ha).1, b, (mem_sliceScaledNormalization_and_sliceField_of_mem_sliceBaseRing P jH hb).1, hb0, rfl⟩

theorem restrictsToSlice_of_extend_sliceRestrictDerivation (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) {θ : Derivation k E E} (hθ : θ ∈ P.sliceTangentDerivations)
    {δ : Derivation k EH EH} (hδ : ∀ w : P.sliceScaledNormalization jH, δ (w : EH) = (sliceRestrictDerivation P jH hP hj hθ w : EH)) : P.RestrictsToSlice jH θ δ := by
  intro z hz hzR _
  have hw : P.sliceMapExtendByZero jH z ∈ P.sliceScaledNormalization jH := sliceMapExtendByZero_mem_sliceScaledNormalization_of_mem_scaledBoundaryNormalization P jH hP hz
  have e := hδ ⟨P.sliceMapExtendByZero jH z, hw⟩
  simp only at e
  rw [e, sliceRestrictDerivation_spec P jH hP hj hθ _ ⟨z, hzR⟩ hz (by rw [← sliceMapExtendByZero_apply_of_mem_R P jH hzR])]

theorem exists_restrictsToSlice_of_mem_sliceTangentDerivations (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) {θ : Derivation k E E} (hθ : θ ∈ P.sliceTangentDerivations) :
    ∃ δ : Derivation k EH EH, P.RestrictsToSlice jH θ δ := by
  obtain ⟨δ, hδ⟩ := exists_derivation_extend_sliceRestrictDerivation P jH hP hj hθ
  exact ⟨δ, restrictsToSlice_of_extend_sliceRestrictDerivation P jH hP hj hθ hδ⟩

theorem restrictsToSlice_unique (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) {θ : Derivation k E E} (hθ : θ ∈ P.sliceTangentDerivations)
    {δ₁ δ₂ : Derivation k EH EH} (h₁ : P.RestrictsToSlice jH θ δ₁) (h₂ : P.RestrictsToSlice jH θ δ₂) : δ₁ = δ₂ := by
  apply derivation_ext_of_eqOn_sliceScaledNormalization P jH hj
  intro w hw
  obtain ⟨o, ho, rfl⟩ := (mem_sliceScaledNormalization_iff P jH).1 hw
  have hR := scaledBoundaryNormalization_le_R P hP (hθ.1.2.1 _ ho)
  rw [← sliceMapExtendByZero_coe, h₁ _ ho o.2 hR, h₂ _ ho o.2 hR]

noncomputable def derivationRestrictIntermediateField (K : IntermediateField k EH) (δ' : Derivation k EH EH) (h : ∀ f ∈ K, δ' f ∈ K) :
    Derivation k K K :=
  Derivation.mk'
    { toFun := fun f => ⟨δ' f, h f f.2⟩
      map_add' := fun f g => Subtype.ext (by simp)
      map_smul' := fun c f => Subtype.ext (by simp) }
    (fun f g => Subtype.ext (by simp [Derivation.leibniz]))

theorem derivationRestrictIntermediateField_apply (K : IntermediateField k EH) (δ' : Derivation k EH EH) (h : ∀ f ∈ K, δ' f ∈ K) (f : K) :
    ((derivationRestrictIntermediateField K δ' h f : K) : EH) = δ' f := rfl

theorem restrictsToSlice_mem_extendedFoliation_of_isHomogeneousDerivationForSecondGrading (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) {θ : Derivation k E E} (hθ : θ ∈ P.sliceTangentDerivations)
    {c : Fin P.chart.r ⊕ Fin D.numBoundary → ℤ} (hc : P.IsHomogeneousDerivationForSecondGrading c θ) {δ : Derivation k EH EH} (hδ : P.RestrictsToSlice jH θ δ) :
    δ ∈ extendedFoliation (P.sliceField jH) (P.sliceFoliation jH) := by
  set Z := laurentMonomial (P.sliceScaledBoundary jH) c with hZ
  have hZ0 : Z ≠ 0 := laurentMonomial_zb_ne_zero P jH hP hj c
  have hKK : ∀ f ∈ P.sliceField jH, (Z⁻¹ • δ) f ∈ P.sliceField jH := fun f hf => by
    rw [Derivation.smul_apply, smul_eq_mul]; exact laurentMonomial_inv_mul_restrictsToSlice_mem_sliceField P jH hP hj θ hθ c hc δ hδ f hf
  let D' := derivationRestrictIntermediateField (P.sliceField jH) (Z⁻¹ • δ) hKK
  have hD' : D' ∈ P.sliceFoliation jH := Submodule.subset_span ⟨θ, hθ, c, hc, δ, hδ, fun f => by
    rw [derivationRestrictIntermediateField_apply, Derivation.smul_apply, smul_eq_mul]⟩
  have hgen : Z⁻¹ • δ ∈ extendedFoliation (P.sliceField jH) (P.sliceFoliation jH) := Submodule.subset_span ⟨D', hD', fun a => by rw [derivationRestrictIntermediateField_apply]⟩
  have e : δ = Z • (Z⁻¹ • δ) := by rw [smul_smul, mul_inv_cancel₀ hZ0, one_smul]
  rw [e]; exact Submodule.smul_mem _ _ hgen

theorem restrictsToSlice_mem_extendedFoliation (hP : P.IsAdmissible n ρ) (hj : P.IsSliceMap jH) {θ : Derivation k E E} (hθ : θ ∈ P.sliceTangentDerivations)
    {δ : Derivation k EH EH} (hδ : P.RestrictsToSlice jH θ δ) : δ ∈ extendedFoliation (P.sliceField jH) (P.sliceFoliation jH) := by
  classical
  obtain ⟨s, θc, hθc, hsum⟩ := exists_homogeneous_decomposition_sliceTangentDerivations P hP θ hθ
  have hex : ∀ c ∈ s, ∃ δc : Derivation k EH EH, P.RestrictsToSlice jH (θc c) δc := fun c hc =>
    exists_restrictsToSlice_of_mem_sliceTangentDerivations P jH hP hj (hθc c hc).1
  choose! δc hδc using hex
  have e : δ = ∑ c ∈ s, δc c := by
    apply derivation_ext_of_eqOn_sliceScaledNormalization P jH hj
    intro w hw
    obtain ⟨o, ho, rfl⟩ := (mem_sliceScaledNormalization_iff P jH).1 hw
    have hR := scaledBoundaryNormalization_le_R P hP (hθ.1.2.1 _ ho)
    have hRc : ∀ c ∈ s, θc c o ∈ P.chart.R := fun c hc => scaledBoundaryNormalization_le_R P hP ((hθc c hc).1.1.2.1 _ ho)
    rw [← sliceMapExtendByZero_coe, hδ _ ho o.2 hR, derivation_finset_sum_apply]
    have e2 : θ o = ∑ c ∈ s, θc c o := by rw [hsum, derivation_finset_sum_apply]
    rw [e2, sliceMapExtendByZero_sum P jH s _ hRc]
    exact Finset.sum_congr rfl fun c hc => ((hδc c hc) _ ho o.2 (hRc c hc)).symm
  rw [e]
  exact Submodule.sum_mem _ fun c hc => restrictsToSlice_mem_extendedFoliation_of_isHomogeneousDerivationForSecondGrading P jH hP hj (hθc c hc).1 (hθc c hc).2 (hδc c hc)

end Slice

end

open Slicing in

theorem sliceRestrictionMapsToSliceDerivations {k Ω : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    LogDerivationsRestrictToSlice k Ω := by
  intro n ρ E _ _ D P hP _ EH _ _ jH hj
  have hzmem : ∀ b, P.sliceScaledBoundary jH b ∈ P.sliceScaledNormalization jH := fun b => sliceMapExtendByZero_mem_sliceScaledNormalization_of_mem_scaledBoundaryNormalization P jH hP (zs_mem_scaledBoundaryNormalization P hP b)
  refine ⟨fun b => ⟨P.sliceScaledBoundary jH b, hzmem b⟩, fun b => rfl, fun θ hθ => ?_⟩
  obtain ⟨δ, hδ⟩ := exists_derivation_extend_sliceRestrictDerivation P jH hP hj hθ
  refine ⟨sliceRestrictDerivation P jH hP hj hθ, Submodule.mem_inf.mpr ⟨?_, ?_⟩, ?_⟩
  · intro b
    obtain ⟨w, hw, hwe⟩ := hθ.1.2.2 b
    have hwR := scaledBoundaryNormalization_le_R P hP hw
    have hzR := zs_mem_R P hP b
    rw [Ideal.mem_span_singleton']
    refine ⟨⟨P.sliceMapExtendByZero jH w, sliceMapExtendByZero_mem_sliceScaledNormalization_of_mem_scaledBoundaryNormalization P jH hP hw⟩, Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul, sliceRestrictDerivation_spec P jH hP hj hθ _ ⟨scaledBoundary P.chart P.boundaryScale b, hzR⟩ (zs_mem_scaledBoundaryNormalization P hP b)
      (by show _ = P.sliceMapExtendByZero jH _; rw [sliceMapExtendByZero_apply_of_mem_R P jH hzR])]
    show P.sliceMapExtendByZero jH w * P.sliceMapExtendByZero jH (scaledBoundary P.chart P.boundaryScale b) = P.sliceMapExtendByZero jH (θ (scaledBoundary P.chart P.boundaryScale b))
    rw [hwe, sliceMapExtendByZero_mul P jH hzR hwR, mul_comm]
  · exact ⟨δ, restrictsToSlice_mem_extendedFoliation P jH hP hj hθ (restrictsToSlice_of_extend_sliceRestrictDerivation P jH hP hj hθ hδ), fun s => hδ s⟩
  · intro z hz h
    exact sliceRestrictDerivation_spec P jH hP hj hθ _ ⟨z, h⟩ hz rfl

end Foliation.AllRanks.Local.Slicing

import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.NormalizedPatches
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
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

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.Functorial.StableCharts Desingularization.FunctorialResolution.JetTubes.CoefficientExtension

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

namespace PatchAtlas

variable {D : S.PatchAtlas}

private theorem algebraMap_mem_coordinateRing_of_mem {R : Subalgebra k S.AmbientFunctionField}
    {z : S.AmbientFunctionField} (hz : z ∈ R) :
    algebraMap S.AmbientFunctionField S.GroupFunctionField z ∈
      coordinateRing S.jetData.rank (S.L + S.jetData.rank) R :=
  Algebra.subset_adjoin (Or.inl (Or.inl ⟨z, hz, rfl⟩))

private theorem coordinateRing_mono_of_le {R R' : Subalgebra k S.AmbientFunctionField} (h : R ≤ R') :
    coordinateRing S.jetData.rank (S.L + S.jetData.rank) R ≤
      coordinateRing S.jetData.rank (S.L + S.jetData.rank) R' :=
  Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.union_subset_union_left _ (Set.image_mono h)))

private theorem polynomial_mem_baseAlgebra (f : MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) :
    algebraMap (MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) S.AmbientFunctionField f ∈
      S.baseAlgebra := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact Subalgebra.algebraMap_mem _ c
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p w hp =>
    rw [map_mul]
    refine mul_mem hp ?_
    unfold JetSetup.baseAlgebra
    exact Algebra.subset_adjoin (Or.inl ⟨w, rfl⟩)

private theorem coaction_mem_of_mem_baseAlgebra (hρ : IsRepresentation S.ρ)
    (hA0 : S.CoactionPreservesBaseAlgebra hρ) (hD : D.IsAdmissible) (hF : D.AllPatchesStandardOrTrivial)
    (a : Fin D.numPatches) {f : S.AmbientFunctionField} (hf : f ∈ S.baseAlgebra) :
    S.coaction hρ f ∈ coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) :=
  coordinateRing_mono_of_le (patch_le_normalizedPatch a) (hA0 D hD hF a f hf)

private theorem exists_isUnit_of_map_eq_top {R Λ : Type u} [CommRing R] [CommRing Λ] [IsLocalRing Λ]
    (f : R →+* Λ) {I : Ideal R} (h : I.map f = ⊤) : ∃ x ∈ I, IsUnit (f x) := by
  by_contra hne
  push Not at hne
  have hle : I.map f ≤ IsLocalRing.maximalIdeal Λ :=
    Ideal.map_le_iff_le_comap.mpr fun x hx => (IsLocalRing.mem_maximalIdeal _).mpr (hne x hx)
  exact (IsLocalRing.maximalIdeal.isMaximal Λ).ne_top (top_le_iff.mp (h ▸ hle))

private theorem representationEval_map_algHom {n r : ℕ}
    (σ : Matrix (Fin n) (Fin n) (MvPolynomial (GeneralLinearVariables r) k))
    {Λ₁ Λ₂ : Type u} [CommRing Λ₁] [Algebra k Λ₁] [CommRing Λ₂] [Algebra k Λ₂] (f : Λ₁ →ₐ[k] Λ₂)
    (g : GL (Fin r) Λ₁) (w w' : Λ₁ˣ) :
    (representationEval σ g w w').map f =
      representationEval σ (Matrix.GeneralLinearGroup.map (f : Λ₁ →+* Λ₂) g)
        (Units.map (f : Λ₁ →* Λ₂) w) (Units.map (f : Λ₁ →* Λ₂) w') := by
  unfold representationEval
  rw [Matrix.map_map]
  congr 1
  funext p
  rw [Function.comp_apply, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  refine congrArg (fun F => MvPolynomial.aeval F p) ?_
  funext i
  rcases i with ij | ij | i
  · simp [Matrix.GeneralLinearGroup.map_apply]
  · simp only [Sum.elim_inr, Sum.elim_inl]
    rw [← map_inv, Matrix.GeneralLinearGroup.map_apply]
    rfl
  · simp only [Sum.elim_inr]
    split_ifs <;> simp [Units.coe_map, Units.coe_map_inv]

theorem exists_coaction_patchGenerator_ne_zero_of_parameter_eq_zero (hρ : IsRepresentation S.ρ) (h62 : S.SmoothChartsExist) (h63a : S.FormalFiberInvariance) (hL : S.LocalPointsLift) (hA0 : S.CoactionPreservesBaseAlgebra hρ)
    (hD : D.IsAdmissible) (hF : D.AllPatchesStandardOrTrivial) (hC : D.CoversByNormalizedPatches) (a : Fin D.numPatches)
    {κ : Type u} [Field κ] [Algebra k κ] (ψ : coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) →ₐ[k] κ)
    (hT : WeightComponents.coordinatePoint (regularFunctions_polynomial_le_normalizedPatch a) ψ (Sum.inr (Sum.inl ())) = 0) :
    ∃ a', ψ ⟨_, coaction_patchGenerator_mem hρ hA0 hD hF a a'⟩ ≠ 0 := by
  classical
  obtain ⟨hE1, hE2, -⟩ := S.consts
  have hM : S.M ≠ 0 := by omega
  have hN : S.innerBound ≠ 0 := by omega
  have ht0 : S.tCoordinate ≠ 0 := JetSetup.parameter_ne_zero S
  set P := WeightComponents.coordinatePoint (regularFunctions_polynomial_le_normalizedPatch a) ψ with hP
  set g := WeightComponents.groupPoint (regularFunctions_polynomial_le_normalizedPatch a) ψ with hg
  set w₁ := WeightComponents.firstUnitPoint (regularFunctions_polynomial_le_normalizedPatch a) ψ with hw₁
  set w₂ := WeightComponents.secondUnitPoint (regularFunctions_polynomial_le_normalizedPatch a) ψ with hw₂
  set Qf : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank → κ :=
    Sum.elim ((representationEval S.ρ g w₁ w₂).mulVec (P ∘ Sum.inl))
      (Sum.elim (fun _ => 0) (Matrix.vecMul (P ∘ Sum.inr ∘ Sum.inr)
        (↑g⁻¹ : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) κ))) with hQf
  have hpol : ∀ f : MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k,
      ψ ⟨S.coaction hρ (algebraMap _ S.AmbientFunctionField f),
        coaction_mem_of_mem_baseAlgebra hρ hA0 hD hF a (polynomial_mem_baseAlgebra f)⟩ =
      MvPolynomial.aeval Qf f := by
    intro f
    rw [point_coaction_eq_aeval a ψ hρ f]
    refine congrArg (fun F => MvPolynomial.aeval F f) ?_
    funext w
    rcases w with l | ⟨⟩ | j
    · simp [JetSetup.actOnPoint, hQf, ← hP, ← hg, ← hw₁, ← hw₂, hT, zero_pow hM]
    · simp [JetSetup.actOnPoint, hQf, ← hP, hT]
    · simp [JetSetup.actOnPoint, hQf, ← hP, ← hg, ← hw₁, ← hw₂, hT, zero_pow hM]
  have hct : ψ ⟨S.coaction hρ S.tCoordinate, coaction_mem_of_mem_baseAlgebra hρ hA0 hD hF a
      (polynomial_mem_baseAlgebra (MvPolynomial.X (Sum.inr (Sum.inl ()))))⟩ = 0 :=
    (hpol (MvPolynomial.X (Sum.inr (Sum.inl ())))).trans (by simp [hQf])
  have hmt := polynomial_mem_normalizedPatch (D := D) a (MvPolynomial.X (Sum.inr (Sum.inl ())))
  have hpt : ψ ⟨_, hmt⟩ = 0 := by
    rw [point_polynomial a ψ, MvPolynomial.aeval_X]
    exact hT
  rcases hF a with htriv | ⟨h, hh, φ, 𝔞, 𝔟, b, hb, n, jj, nf, hstd⟩
  · exfalso
    obtain ⟨h1, -⟩ := htriv
    have hinv : (S.tCoordinate)⁻¹ ∈ D.blowupChart a :=
      patch_le_normalizedPatch a (h1 ▸ inv_patchDenominator_mem_patch a)
    have key := congrArg ψ (show (⟨_, hmt⟩ : coordinateRing S.jetData.rank (S.L + S.jetData.rank)
        (D.blowupChart a)) * ⟨_, algebraMap_mem_coordinateRing_of_mem hinv⟩ = 1 from
      Subtype.ext (by
        rw [Subalgebra.coe_mul, Subalgebra.coe_one, ← map_mul]
        exact (congrArg _ (mul_inv_cancel₀ ht0)).trans (map_one _)))
    rw [map_mul, map_one, hpt, zero_mul] at key
    exact zero_ne_one key
  obtain ⟨hA, -, -, hchar, hb𝔟, -, hfd, -, hpr, hbc, -, -, -⟩ := hstd
  have hle : localizedChart hh b ≤ D.blowupChart a := hpr ▸ patch_le_normalizedPatch a
  let θ : localizedChart hh b →ₐ[k] κ := ψ.comp (AlgHom.codRestrict
    ((IsScalarTower.toAlgHom k S.AmbientFunctionField S.GroupFunctionField).comp
      (localizedChart hh b).val) _
    (fun z => algebraMap_mem_coordinateRing_of_mem (hle z.2)))
  have hθ : ∀ z : localizedChart hh b, θ z = ψ ⟨algebraMap _ _ (z : S.AmbientFunctionField),
      algebraMap_mem_coordinateRing_of_mem (hle z.2)⟩ := fun z => rfl
  have hθc : ∀ w, θ ⟨S.ambientCoordinate w, ChartPoints.coord_mem_standardPatchRing hh b w⟩ = P w :=
    fun w => point_coordinate a ψ w
      (algebraMap_mem_coordinateRing_of_mem (hle (ChartPoints.coord_mem_standardPatchRing hh b w)))
  have hθt : θ ⟨S.tCoordinate, ChartPoints.coord_mem_standardPatchRing hh b (Sum.inr (Sum.inl ()))⟩ = 0 :=
    (hθc _).trans hT
  have h𝔞 : ∀ z ∈ 𝔞, θ (ChartPoints.patchRestriction hh b z) = 0 := by
    intro z hz
    have hw : toField hh z / S.tCoordinate ^ S.innerBound ∈ D.blowupChart a := by
      rw [hbc]
      exact NormalizedBlowupChartDescription.div_mem_normalizedBlowupChart _ _
        (Set.mem_insert_of_mem _ ⟨z, hz, rfl⟩)
    have hsplit : (⟨algebraMap _ _ (ChartPoints.patchRestriction hh b z : S.AmbientFunctionField),
        algebraMap_mem_coordinateRing_of_mem (hle (ChartPoints.patchRestriction hh b z).2)⟩ :
          coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a)) =
        ⟨_, hmt⟩ ^ S.innerBound * ⟨_, algebraMap_mem_coordinateRing_of_mem hw⟩ := by
      have hv : algebraMap S.AmbientFunctionField S.GroupFunctionField
          (ChartPoints.patchRestriction hh b z : S.AmbientFunctionField) =
          algebraMap S.AmbientFunctionField S.GroupFunctionField S.tCoordinate ^ S.innerBound *
            algebraMap S.AmbientFunctionField S.GroupFunctionField (toField hh z / S.tCoordinate ^ S.innerBound) := by
        rw [ChartPoints.patchRestriction_val, ← map_pow, ← map_mul, mul_comm,
          div_mul_cancel₀ _ (pow_ne_zero _ ht0)]
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, Subalgebra.coe_pow]
      exact hv
    rw [hθ, hsplit, map_mul, map_pow, hpt, zero_pow hN, zero_mul]
  let ev : MvPolynomial (Fin S.L) k →ₐ[k] κ := ψ.comp (AlgHom.codRestrict
    ((S.coaction hρ).comp S.baseEmbedding) _
    (fun p => coaction_mem_of_mem_baseAlgebra hρ hA0 hD hF a (embed_mem_ambient p)))
  have hev : ∀ p, ev p = MvPolynomial.aeval ((representationEval S.ρ g w₁ w₂).mulVec (P ∘ Sum.inl)) p := by
    intro p
    have := hpol (MvPolynomial.rename Sum.inl p)
    rw [MvPolynomial.aeval_rename, hQf, Sum.elim_comp_inl] at this
    exact this
  have hI : ∀ p ∈ S.quotientIdealI, ev p = 0 := by
    intro p hp
    have hw := embed_div_parameter_pow_mem_ambient p hp
    have htm := polynomial_mem_baseAlgebra (S := S) (MvPolynomial.X (Sum.inr (Sum.inl ())))
    have hsplit : (⟨S.coaction hρ (S.baseEmbedding p),
        coaction_mem_of_mem_baseAlgebra hρ hA0 hD hF a (embed_mem_ambient p)⟩ :
          coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a)) =
        ⟨S.coaction hρ S.tCoordinate, coaction_mem_of_mem_baseAlgebra hρ hA0 hD hF a htm⟩ ^ S.M *
          ⟨_, coaction_mem_of_mem_baseAlgebra hρ hA0 hD hF a hw⟩ := by
      have hv : S.coaction hρ (S.baseEmbedding p) = S.coaction hρ S.tCoordinate ^ S.M *
          S.coaction hρ (S.baseEmbedding p * (S.tCoordinate ^ S.M)⁻¹) := by
        rw [← map_pow, ← map_mul, mul_comm (S.baseEmbedding p), mul_inv_cancel_left₀ (pow_ne_zero _ ht0)]
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, Subalgebra.coe_pow]
      exact hv
    have hevp : ev p = ψ ⟨S.coaction hρ (S.baseEmbedding p),
        coaction_mem_of_mem_baseAlgebra hρ hA0 hD hF a (embed_mem_ambient p)⟩ := rfl
    rw [hevp, hsplit, map_mul, map_pow, hct, zero_pow hM, zero_mul]
  have hhP : MvPolynomial.aeval (P ∘ Sum.inl) h ≠ 0 := by
    intro h0
    have hinv : (S.baseEmbedding h)⁻¹ ∈ D.blowupChart a :=
      patch_le_normalizedPatch a (hfd ▸ inv_patchDenominator_mem_patch a)
    have hp : algebraMap S.AmbientFunctionField S.GroupFunctionField (S.baseEmbedding h) ∈
        coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) :=
      polynomial_mem_normalizedPatch a (MvPolynomial.rename Sum.inl h)
    have key := congrArg ψ (show (⟨_, hp⟩ : coordinateRing S.jetData.rank (S.L + S.jetData.rank)
        (D.blowupChart a)) * ⟨_, algebraMap_mem_coordinateRing_of_mem hinv⟩ = 1 from
      Subtype.ext (by rw [Subalgebra.coe_mul, Subalgebra.coe_one, ← map_mul, mul_inv_cancel₀ hh, map_one]))
    rw [map_mul, map_one, point_embedding a ψ h hp, h0, zero_mul] at key
    exact zero_ne_one key
  have hinvρ : (representationEval S.ρ g⁻¹ w₁⁻¹ w₂⁻¹).mulVec
      ((representationEval S.ρ g w₁ w₂).mulVec (P ∘ Sum.inl)) = P ∘ Sum.inl := by
    rw [Matrix.mulVec_mulVec, ← (hρ κ).1, inv_mul_cancel, inv_mul_cancel, inv_mul_cancel, (hρ κ).2.1,
      Units.val_one, one_smul, Matrix.one_mulVec]
  have hAev : ∃ p ∈ S.quotientIdealA, ev p ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hhP
    have hker : Ideal.map (MvPolynomial.map (algebraMap k κ)) S.quotientIdealA ≤
        RingHom.ker (MvPolynomial.aeval ((representationEval S.ρ g w₁ w₂).mulVec (P ∘ Sum.inl)) :
          MvPolynomial (Fin S.L) κ →ₐ[κ] κ) := by
      refine Ideal.map_le_iff_le_comap.mpr fun p hp => ?_
      rw [Ideal.mem_comap, RingHom.mem_ker, MvPolynomial.aeval_map_algebraMap, ← hev]
      exact hall p hp
    have h0 := RingHom.mem_ker.mp (hker ((S.quotientStable κ g⁻¹ w₁⁻¹ w₂⁻¹).2 h hA))
    rw [← hinvρ]
    refine Eq.trans ?_ h0
    show _ = (((MvPolynomial.aeval ((representationEval S.ρ g w₁ w₂).mulVec (P ∘ Sum.inl))).restrictScalars k).comp
      (MvPolynomial.aeval fun i => ∑ j, MvPolynomial.C (representationEval S.ρ g⁻¹ w₁⁻¹ w₂⁻¹ i j) *
        MvPolynomial.X j)) h
    rw [MvPolynomial.comp_aeval]
    refine congrArg (fun F => MvPolynomial.aeval F h) ?_
    funext i
    simp [Matrix.mulVec, dotProduct]
  obtain ⟨-, Hs, 𝔞f, 𝔟f, hArad, hHs⟩ := hC
  have hex : ∃ h' ∈ Hs, ev h' ≠ 0 := by
    by_contra hnone
    push Not at hnone
    obtain ⟨p, hpA, hp⟩ := hAev
    obtain ⟨e, he⟩ := hArad hpA
    have hker : p ^ e ∈ RingHom.ker ev := by
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp he
      rw [← hyz]
      refine add_mem ((Ideal.span_le.mpr ?_) hy) (RingHom.mem_ker.mpr (hI z hz))
      intro x hx
      exact RingHom.mem_ker.mpr (hnone x hx)
    rw [RingHom.mem_ker, map_pow] at hker
    exact hp (pow_eq_zero_iff'.mp hker).1
  obtain ⟨h', hh'Hs, hev'⟩ := hex
  obtain ⟨hh', hrad', hA', hchar'⟩ := hHs h' hh'Hs
  have hf₂ := coaction_mem_of_mem_baseAlgebra hρ hA0 hD hF a (embed_mem_ambient h')
  have hunit : IsUnit (ψ ⟨_, hf₂⟩) := isUnit_iff_ne_zero.mpr hev'
  obtain ⟨ψ₂, hψ₂⟩ := OpenCovers.exists_away_extension _ hf₂ ψ hunit
  let θ₂ : localizedChart hh' 1 →ₐ[k] κ := ψ₂.comp (AlgHom.codRestrict
    ((S.coaction hρ).comp (localizedChart hh' 1).val) _
    (fun z => coaction_mem_away_normalizedPatch hρ hA0 hD hF a hh' z z.2))
  have hQw : ∀ w, θ₂ ⟨S.ambientCoordinate w, ChartPoints.coord_mem_standardPatchRing hh' 1 w⟩ = Qf w :=
    fun w => (hψ₂ _ (coaction_mem_of_mem_baseAlgebra hρ hA0 hD hF a
      (polynomial_mem_baseAlgebra (MvPolynomial.X w)))).trans
        ((hpol (MvPolynomial.X w)).trans (MvPolynomial.aeval_X _ _))
  let y₁ := θ.comp (ChartPoints.patchRestriction hh b)
  let y₂ := θ₂.comp (ChartPoints.patchRestriction hh' 1)
  obtain ⟨φ₂, hc1', hc2', hs', hsu'⟩ := h62.1 h' hA'
  have hc₂ : S.IsCoordinateCompatible h' φ₂ := ⟨hc1', hc2'⟩
  obtain ⟨Λ₂, _, _, _, ι₂, ξ₂, hu₂, hinj₂, heq₂⟩ := hL h' hA' φ₂ hc₂ hs' hsu' κ y₂
  obtain ⟨φ₁, hc1, hc2, hs, hsu⟩ := h62.1 h hA
  have hc₁ : S.IsCoordinateCompatible h φ₁ := ⟨hc1, hc2⟩
  obtain ⟨Λ₃, _, _, _, ι₃, ξ₁, hu₁, hinj₃, heq₁⟩ := hL h hA φ₁ hc₁ hs hsu Λ₂ (ι₂.comp y₁)
  have hθ't : (ι₂.comp θ) ⟨S.tCoordinate, ChartPoints.coord_mem_standardPatchRing hh b (Sum.inr (Sum.inl ()))⟩ = 0 := by
    show ι₂ (θ _) = 0
    rw [hθt, map_zero]
  have hInF1 : S.InFormalFiber (S.uValues ξ₁) (S.baseMap ξ₁).toRingHom (S.tValue ξ₁) := by
    refine (ChartPoints.inFrameLocus_of_chart φ₁ (ι₂.comp θ) ι₃ ξ₁ hu₁ hc₁ heq₁ (hchar φ₁ hc₁) hb𝔟 hb
      hinj₃ ?_).mpr ?_
    · rw [hθ't, zero_pow hN]
    · intro z hz
      show ι₂ (θ _) = 0
      rw [h𝔞 z hz, map_zero]
  have ht₁ : S.tValue ξ₁ = 0 := by
    rw [ChartPoints.frame_tValue_eq_of_compatible φ₁ (ι₂.comp θ) ι₃ ξ₁ hu₁ hc₁ heq₁, hθ't, map_zero]
  have hcm₁ : ∀ l, S.coefficientMapValues ξ₁ l = ι₃ (ι₂ (P (Sum.inl l))) := by
    intro l
    rw [firstCoordinates_eq_of_parameter_eq_zero ξ₁ ht₁,
      ChartPoints.frame_coord_eq_of_compatible φ₁ (ι₂.comp θ) ι₃ ξ₁ hu₁ hc₁ heq₁ l]
    exact congrArg (fun x => ι₃ (ι₂ x)) (hθc (Sum.inl l))
  have hx₁ : ∀ j, S.xValues ξ₁ j = ι₃ (ι₂ (P (Sum.inr (Sum.inr j)))) := by
    intro j
    rw [ChartPoints.frame_xValue_eq_of_compatible φ₁ (ι₂.comp θ) ι₃ ξ₁ hu₁ hc₁ heq₁ j]
    exact congrArg (fun x => ι₃ (ι₂ x)) (hθc (Sum.inr (Sum.inr j)))
  have ht₂ : S.tValue ξ₂ = 0 := by
    rw [ChartPoints.frame_tValue_eq_of_compatible φ₂ θ₂ ι₂ ξ₂ hu₂ hc₂ heq₂]
    have : θ₂ ⟨S.tCoordinate, ChartPoints.coord_mem_standardPatchRing hh' 1 (Sum.inr (Sum.inl ()))⟩ = 0 :=
      (hQw _).trans (by simp [hQf])
    rw [this, map_zero]
  have hcm₂ : ∀ l, S.coefficientMapValues ξ₂ l =
      ι₂ (((representationEval S.ρ g w₁ w₂).mulVec (P ∘ Sum.inl)) l) := by
    intro l
    rw [firstCoordinates_eq_of_parameter_eq_zero ξ₂ ht₂,
      ChartPoints.frame_coord_eq_of_compatible φ₂ θ₂ ι₂ ξ₂ hu₂ hc₂ heq₂ l]
    exact congrArg ι₂ ((hQw (Sum.inl l)).trans (by simp [hQf]))
  have hx₂ : ∀ j, S.xValues ξ₂ j = ι₂ (Matrix.vecMul (P ∘ Sum.inr ∘ Sum.inr)
      (↑g⁻¹ : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) κ) j) := by
    intro j
    rw [ChartPoints.frame_xValue_eq_of_compatible φ₂ θ₂ ι₂ ξ₂ hu₂ hc₂ heq₂ j]
    exact congrArg ι₂ ((hQw (Sum.inr (Sum.inr j))).trans (by simp [hQf]))
  let ιc : κ →ₐ[k] Λ₃ := ι₃.comp ι₂
  let ξ₂' : S.ParameterRing →ₐ[k] Λ₃ := ι₃.comp ξ₂
  have hInF2 : S.InFormalFiber (S.uValues ξ₂') (S.baseMap ξ₂').toRingHom (S.tValue ξ₂') := by
    refine (h63a Λ₃ ξ₁ ξ₂' (Matrix.GeneralLinearGroup.map (ιc : κ →+* Λ₃) g) (Units.map (ιc : κ →* Λ₃) w₁)
      (Units.map (ιc : κ →* Λ₃) w₂) ?_ ?_ ?_ ?_).mp hInF1
    · rw [ht₁, zero_pow hN]
    · show ι₃ (S.tValue ξ₂) = _
      rw [ht₂, ht₁, map_zero, mul_zero]
    · funext l
      show ι₃ (S.coefficientMapValues ξ₂ l) = _
      rw [hcm₂ l, ← representationEval_map_algHom, show S.coefficientMapValues ξ₁ = ιc ∘ (P ∘ Sum.inl) from
        funext hcm₁]
      exact RingHom.map_mulVec (ιc : κ →+* Λ₃) _ _ l
    · funext j
      show ι₃ (S.xValues ξ₂ j) = _
      have hm : (↑(Matrix.GeneralLinearGroup.map (ιc : κ →+* Λ₃) g)⁻¹ :
          Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) Λ₃) =
          (↑g⁻¹ : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) κ).map ιc := by
        rw [← map_inv]
        ext i i'
        exact Matrix.GeneralLinearGroup.map_apply _ _ _ _
      rw [hx₂ j, hm, show S.xValues ξ₁ = ιc ∘ (P ∘ Sum.inr ∘ Sum.inr) from funext hx₁]
      exact RingHom.map_vecMul (ιc : κ →+* Λ₃) _ _ j
  have hu₂' : IsUnit (ξ₂' (S.parameterSubstitution ((MvPolynomial.rename Sum.inl) h'))) := hu₂.map ι₃
  have hmap := ((hchar' φ₂ hc₂ Λ₃ ξ₂' hu₂' (by
    show ι₃ (S.tValue ξ₂) ^ S.innerBound = 0
    rw [ht₂, map_zero, zero_pow hN])).mp hInF2).2
  have hlift : IsLocalization.Away.lift _ hu₂' =
      (ι₃ : Λ₂ →+* Λ₃).comp (IsLocalization.Away.lift _ hu₂) :=
    HahnSeriesPoints.away_lift_comp _ hu₂ _ hu₂'
  rw [hlift, RingHom.comp_assoc, heq₂] at hmap
  obtain ⟨b₀, hb₀, hb₀u⟩ := exists_isUnit_of_map_eq_top _ hmap
  have hyb₀ : y₂ b₀ ≠ 0 := by
    intro h0
    have h00 : ((ι₃ : Λ₂ →+* Λ₃).comp ((ι₂ : κ →+* Λ₂).comp (y₂ : _ →+* κ))) b₀ = 0 := by
      simp [h0]
    rw [h00] at hb₀u
    exact not_isUnit_zero hb₀u
  obtain ⟨e, he⟩ := hrad' hb₀
  have hex2 : ∃ b' ∈ ({b | ∃ a φ, ∃ (hb : toField hh' b ≠ 0), ∃ n jj nf,
      D.IsStandardPatch a h' hh' φ (𝔞f h') (𝔟f h') b hb n jj nf} : Set (S.DilatationPolynomialRing h')),
      y₂ b' ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hker : b₀ ^ e ∈ RingHom.ker y₂ := by
      refine (Ideal.span_le.mpr ?_) he
      intro x hx
      exact RingHom.mem_ker.mpr (hnone x hx)
    rw [RingHom.mem_ker, map_pow] at hker
    exact hyb₀ (pow_eq_zero_iff'.mp hker).1
  obtain ⟨b', ⟨a'', φ'', hb'', n'', jj'', nf'', hstd''⟩, hyb'⟩ := hex2
  obtain ⟨-, -, -, -, -, -, hfd'', hsd'', -, -, -, -, -⟩ := hstd''
  refine ⟨a'', ?_⟩
  have hm := coaction_patchGenerator_mem hρ hA0 hD hF a a''
  have hb'mem : S.coaction hρ (toField hh' b') ∈
      away (coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a))
        (S.coaction hρ (S.baseEmbedding h')) :=
    coaction_mem_away_normalizedPatch hρ hA0 hD hF a hh' _ (toField_mem_localizedChart hh' 1 b')
  have hsplit : (⟨S.coaction hρ (D.patchDenominator a''), Algebra.subset_adjoin (Or.inl hm)⟩ :
      away (coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a))
        (S.coaction hρ (S.baseEmbedding h'))) =
      ⟨S.coaction hρ (S.baseEmbedding h'), Algebra.subset_adjoin (Or.inl hf₂)⟩ ^
        (D.denominatorExponent a'' + 1) * ⟨_, hb'mem⟩ := by
    have hv : S.coaction hρ (D.patchDenominator a'') = S.coaction hρ (S.baseEmbedding h') ^
        (D.denominatorExponent a'' + 1) * S.coaction hρ (toField hh' b') := by
      rw [← map_pow, ← map_mul, patchDenominator.eq_1, hfd'', hsd'']
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow]
    exact hv
  have hy : ψ₂ ⟨_, hb'mem⟩ = y₂ b' := by
    show _ = ψ₂ _
    congr 1
  have hev'' : ψ ⟨_, hf₂⟩ ≠ 0 := hev'
  have hfin : ψ ⟨S.coaction hρ (D.patchDenominator a''), hm⟩ =
      ψ ⟨_, hf₂⟩ ^ (D.denominatorExponent a'' + 1) * y₂ b' := by
    rw [← hψ₂ _ hm, hsplit, map_mul, map_pow, hψ₂ _ hf₂, hy]
  rw [hfin]
  exact mul_ne_zero (pow_ne_zero _ hev'') hyb'

theorem exists_coaction_patchGenerator_ne_zero (hρ : IsRepresentation S.ρ) (h62 : S.SmoothChartsExist) (h63a : S.FormalFiberInvariance) (hL : S.LocalPointsLift) (hA0 : S.CoactionPreservesBaseAlgebra hρ)
    (hD : D.IsAdmissible) (hF : D.AllPatchesStandardOrTrivial) (hC : D.CoversByNormalizedPatches) (a : Fin D.numPatches)
    {κ : Type u} [Field κ] [Algebra k κ] (ψ : coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) →ₐ[k] κ) :
    ∃ a', ψ ⟨_, coaction_patchGenerator_mem hρ hA0 hD hF a a'⟩ ≠ 0 := by
  by_cases h0 : WeightComponents.coordinatePoint (regularFunctions_polynomial_le_normalizedPatch a) ψ
      (Sum.inr (Sum.inl ())) = 0
  · exact exists_coaction_patchGenerator_ne_zero_of_parameter_eq_zero hρ h62 h63a hL hA0 hD hF hC a ψ h0
  · obtain ⟨a₀, ha₀⟩ := hC.1
    exact ⟨a₀, coaction_patchGenerator_ne_zero_of_parameter_ne_zero hρ hA0 hD hF a ψ ha₀ h0⟩

theorem exists_partition_of_unity (hρ : IsRepresentation S.ρ) (h62 : S.SmoothChartsExist) (h63a : S.FormalFiberInvariance) (hL : S.LocalPointsLift) (hA0 : S.CoactionPreservesBaseAlgebra hρ)
    (hD : D.IsAdmissible) (hF : D.AllPatchesStandardOrTrivial) (hC : D.CoversByNormalizedPatches) (a : Fin D.numPatches) :
    ∃ c : Fin D.numPatches → S.GroupFunctionField, (∀ a', c a' ∈ coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a)) ∧ ∑ a', c a' * S.coaction hρ (D.patchDenominator a') = 1 := by
  classical
  let x : Fin D.numPatches → coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) :=
    fun a' => ⟨_, coaction_patchGenerator_mem hρ hA0 hD hF a a'⟩
  have htop : Ideal.span (Set.range x) = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    let _ : Field (coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) ⧸ m) :=
      Ideal.Quotient.field m
    obtain ⟨a', ha'⟩ := exists_coaction_patchGenerator_ne_zero hρ h62 h63a hL hA0 hD hF hC a
      (Ideal.Quotient.mkₐ k m)
    exact ha' (Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span ⟨a', rfl⟩)))
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (htop ▸ Submodule.mem_top : (1 : _) ∈ Ideal.span (Set.range x))
  refine ⟨fun a' => (c a' : S.GroupFunctionField), fun a' => (c a').2, ?_⟩
  simpa [x] using congrArg Subtype.val hc

end PatchAtlas

theorem covered_by_normalizedPatches (hρ : IsRepresentation S.ρ) (h62 : S.SmoothChartsExist) (h63a : S.FormalFiberInvariance) (hL : S.LocalPointsLift) (hA0 : S.CoactionPreservesBaseAlgebra hρ)
    (_hP : S.CenterVanishingCoactionInvariant hρ) (hCT : ∀ D : S.PatchAtlas, D.IsAdmissible → D.AllPatchesStandardOrTrivial → D.IsCovering → D.CoversByNormalizedPatches) : S.TranslatedDenominatorsGenerateUnitIdeal hρ := by
  intro D hD hF hCov a
  exact PatchAtlas.exists_partition_of_unity hρ h62 h63a hL hA0 hD hF (hCT D hD hF hCov) a

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes

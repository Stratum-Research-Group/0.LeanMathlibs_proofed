import Foliation.AllRanks.Local.DenseDecomposition.ChangeOfDenseCoordinatesStatement
import Foliation.CodimOne.CurvesInputs.ZetaExtendedDerivations
import Foliation.Curves.Local.NormalModule.ChangeOfTranscendenceBasis
import Foliation.Curves.Local.NormalModule.NearIdentityBasisChange
import Foliation.Curves.Local.NormalModule.NewtonApproximation
import Foliation.Curves.Local.Derivations.HenselizationFieldNormalForm
import Foliation.Curves.Local.Derivations.LocalTheoryComplete
import Foliation.Algebra.DerivationAlgebraicExtension

universe u

namespace Foliation.AllRanks.Local.DenseDecomposition

open Curves.Local.Derivations Curves.Local.NormalModule Foliation.Statement

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

section Step4
variable {E MM : Type*} [CommRing E] [Algebra k E] [Algebra E Ω] [IsScalarTower k E Ω]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem nu_lower_bound_change_matrix (pd : ι → Derivation k E Ω) (z : ι → E)
    (Ttil : Matrix ι ι E) (T : Matrix ι ι Ω) (N cz : ℝ) (hcz : cz ≤ 0)
    (hz0 : ∀ l, (cz : EReal) ≤ addVal (algebraMap E Ω (z l)))
    (hT : (N : EReal) < minEntryVal (Ttil.map (algebraMap E Ω) - T))
    (hdT : ∀ q, (N : EReal) < minEntryVal (Ttil.map (pd q))) :
    ((N + cz : ℝ) : EReal) < minEntryVal (Foliation.Curves.Local.NormalModule.differentialCoeffMatrix pd z Ttil - T) := by
  rw [lt_minEntryVal_iff] at hT ⊢
  intro i l
  have hsplit : (Foliation.Curves.Local.NormalModule.differentialCoeffMatrix pd z Ttil - T) i l =
      (Ttil.map (algebraMap E Ω) - T) i l + ∑ l', algebraMap E Ω (z l') * pd l (Ttil i l') := by
    simp only [Foliation.Curves.Local.NormalModule.differentialCoeffMatrix, Matrix.sub_apply, Matrix.map_apply]; ring
  rw [hsplit]
  have h1 : ((N + cz : ℝ) : EReal) < addVal ((Ttil.map (algebraMap E Ω) - T) i l) :=
    lt_of_le_of_lt (EReal.coe_le_coe_iff.2 (by linarith)) (hT i l)
  refine lt_of_lt_of_le (lt_min h1 ?_) (min_nu_le_nu_add' _ _)
  refine lt_nu_sum' _ _ _ fun l' _ => ?_
  rw [nu_mul_eq_add_nu]
  have := (lt_minEntryVal_iff.1 (hdT l)) i l'
  simp only [Matrix.map_apply] at this
  rw [EReal.coe_add]
  calc (N : EReal) + cz < addVal (pd l (Ttil i l')) + cz := EReal.add_lt_add_right_coe this cz
    _ ≤ addVal (pd l (Ttil i l')) + addVal (algebraMap E Ω (z l')) := add_le_add le_rfl (hz0 l')
    _ = _ := add_comm _ _

end Step4

section

variable {F : MonomialFrame K} (S : DenseBlockData F)

theorem K_le_relAlgClosureAdjoin_of_dfree (hS : IsStandardDenseData S) : K ≤ relAlgClosureAdjoin S.towerTopField (Set.range S.denseBlock) := by
  intro x hx
  have h1 : IsAlgebraic ((IntermediateField.adjoin S.baseWithTower (Set.range S.denseBlock)).restrictScalars k) x :=
    hS.z_span x hx
  rw [IntermediateField.restrictScalars_adjoin] at h1
  have h2 : IntermediateField.adjoin k ((S.baseWithTower : Set Ω) ∪ Set.range S.denseBlock) ≤
      IntermediateField.adjoin k ((S.towerTopField : Set Ω) ∪ Set.range S.denseBlock) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro w (hw | hw)
    · exact IntermediateField.subset_adjoin k _ (Or.inl (S.baseWithTower_le_towerTopField hw))
    · exact IntermediateField.subset_adjoin k _ (Or.inr hw)
  exact (Curves.Local.Derivations.mem_relAlgClosure_iff _ _).2 (isAlgebraic_of_intermediateField_le h2 h1).isIntegral

theorem Ka_le_relAlgClosureAdjoin_of_dfree (hS : IsStandardDenseData S) : algClosureInCompletion K ≤ relAlgClosureAdjoin S.towerTopField (Set.range S.denseBlock) :=
  relAlgClosure_le_relAlgClosure_of_le_relAlgClosure (K_le_relAlgClosureAdjoin_of_dfree S hS)

theorem isAlgebraic_adjoin_towerTopField_z_of_dfree (hS : IsStandardDenseData S) (a : algClosureInCompletion K) :
    IsAlgebraic (IntermediateField.adjoin S.towerTopField (Set.range S.denseBlock)) (a : Ω) := by
  have h1 : (a : Ω) ∈ relAlgClosureAdjoin S.towerTopField (Set.range S.denseBlock) := Ka_le_relAlgClosureAdjoin_of_dfree S hS a.2
  have h2 : IsAlgebraic (IntermediateField.adjoin k ((S.towerTopField : Set Ω) ∪ Set.range S.denseBlock)) (a : Ω) :=
    (Curves.Local.NormalModule.mem_relAlgClosure_iff _ _).1 h1
  have hle' : IntermediateField.adjoin k ((S.towerTopField : Set Ω) ∪ Set.range S.denseBlock) ≤
      (IntermediateField.adjoin S.towerTopField (Set.range S.denseBlock)).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    rintro w (hw | hw)
    · exact (IntermediateField.mem_restrictScalars k).2
        (IntermediateField.algebraMap_mem _ (⟨w, hw⟩ : S.towerTopField))
    · exact (IntermediateField.mem_restrictScalars k).2 (IntermediateField.subset_adjoin _ _ hw)
  exact isAlgebraic_of_le_subfield (F1 := (IntermediateField.adjoin k ((S.towerTopField : Set Ω) ∪ Set.range S.denseBlock)).toSubfield)
    (F2 := (IntermediateField.adjoin S.towerTopField (Set.range S.denseBlock)).toSubfield) (fun x hx => hle' hx) h2

theorem withDenseBlock_dfree_of_linearIndependent (hS : IsStandardDenseData S) (zn : Fin S.trdeg → algClosureInCompletion K) (hzK : ∀ i, (zn i : Ω) ∈ K)
    (hli : LinearIndependent Ω (fun i => S.restrictToRelative (differentialOf K (zn i : Ω)))) :
    IsStandardDenseData (S.withDenseBlock (fun i => (zn i : Ω))) := by
  classical
  have hk : CharZero k := hS.std.1.1
  have hLJKa : S.towerTopField ≤ algClosureInCompletion K := S.tower.L_le_Ka hS.std.2 hS.maxThick.1 _
  letI : Algebra S.towerTopField (algClosureInCompletion K) := (IntermediateField.inclusion hLJKa).toRingHom.toAlgebra
  haveI : IsScalarTower S.towerTopField (algClosureInCompletion K) Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : CharZero S.towerTopField := charZero_of_injective_algebraMap (algebraMap k S.towerTopField).injective
  let φ : algClosureInCompletion K →ₐ[S.towerTopField] Ω := IsScalarTower.toAlgHom S.towerTopField (algClosureInCompletion K) Ω
  have hφ : Function.Injective φ := Subtype.val_injective
  have hKi : LinearIndependent (algClosureInCompletion K) (fun i => KaehlerDifferential.D S.towerTopField (algClosureInCompletion K) (zn i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have key : ∀ θ ∈ S.relativeDerivations, ∑ j, (c j : Ω) * θ (zn j) = 0 := by
      intro θ hθ
      let lin : algClosureInCompletion K →ₗ[S.towerTopField] Ω :=
        { toFun := θ
          map_add' := θ.map_add
          map_smul' := fun c x => by
            show θ (algebraMap S.towerTopField (algClosureInCompletion K) c * x) = (c : Ω) * θ x
            rw [Derivation.leibniz, hθ (algebraMap S.towerTopField (algClosureInCompletion K) c) c.2, smul_zero, add_zero]
            rfl }
      let θL : Derivation S.towerTopField (algClosureInCompletion K) Ω := Derivation.mk' lin (fun a b => θ.leibniz a b)
      have h1 := congrArg θL.liftKaehlerDifferential hc
      rw [map_sum, map_zero] at h1
      simp only [map_smul, Derivation.liftKaehlerDifferential_comp_D] at h1
      simpa [θL, lin, Algebra.smul_def] using h1
    have h2 : ∑ j, (c j : Ω) • S.restrictToRelative (differentialOf K (zn j : Ω)) = 0 := by
      refine LinearMap.ext fun θ => ?_
      simp only [DenseBlockData.restrictToRelative, DenseBlockData.evalAt_coe]
      rw [LinearMap.sum_apply]
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, Submodule.subtype_apply, dform_apply,
        smul_eq_mul, LinearMap.zero_apply]
      exact key θ θ.2
    have := Fintype.linearIndependent_iff.1 hli (fun j => (c j : Ω)) h2 i
    exact Subtype.ext this
  have hAI : AlgebraicIndependent S.towerTopField zn :=
    Algebra.algebraicIndependentOfKaehlerLinearIndependent (↥S.towerTopField) (↥(algClosureInCompletion K)) (Fin S.trdeg) zn hKi
  let zA : Fin S.trdeg → algClosureInCompletion K := fun l => ⟨S.denseBlock l, DenseBlockData.field_le_Ka (hS.z_mem l)⟩
  have hzAi : AlgebraicIndependent S.towerTopField zA :=
    AlgebraicIndependent.of_comp φ (CodimOne.CurvesInputs.z_algebraicIndependent_over_towerTopField S hS)
  have hzA : IsTranscendenceBasis S.towerTopField zA := by
    refine (isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic).2 ⟨hzAi, ⟨fun a => ?_⟩⟩
    set RA := Algebra.adjoin S.towerTopField (Set.range zA) with hRA
    have hmap : RA.map φ = Algebra.adjoin S.towerTopField (Set.range S.denseBlock) := by
      rw [hRA, AlgHom.map_adjoin, ← Set.range_comp]; rfl
    have h3 : IsAlgebraic (IntermediateField.adjoin S.towerTopField (Set.range S.denseBlock)) (a : Ω) :=
      isAlgebraic_adjoin_towerTopField_z_of_dfree S hS a
    have h4 : IsAlgebraic (RA.map φ) (φ a) := by
      rw [hmap]; exact IntermediateField.isAlgebraic_adjoin_iff.1 h3
    exact h4.of_ringHom_of_comp_eq (Subalgebra.equivMapOfInjective RA φ hφ) φ
      (Subalgebra.equivMapOfInjective RA φ hφ).surjective hφ (RingHom.ext fun _ => rfl)
  have hzn : IsTranscendenceBasis S.towerTopField zn :=
    hAI.isTranscendenceBasis_of_lift_trdeg_le_of_finite hzA.lift_cardinalMk_eq_trdeg.ge
  have hzalg := hzn.isAlgebraic
  letI : Algebra S.baseWithTower S.towerTopField := (IntermediateField.inclusion S.baseWithTower_le_towerTopField).toRingHom.toAlgebra
  haveI : IsScalarTower S.baseWithTower S.towerTopField Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  refine ⟨hS.std, hS.maxThick, hS.tower_mem, hzK, ?_, ?_, hS.Rf_isChart⟩
  · have h1 : AlgebraicIndependent S.towerTopField (φ ∘ zn) := hAI.map' hφ
    show AlgebraicIndependent S.baseWithTower (fun i => (zn i : Ω))
    exact AlgebraicIndependent.restrictScalars (RingHom.injective _) h1
  · intro a ha
    set zΩ : Fin S.trdeg → Ω := fun i => (zn i : Ω) with hzΩ
    set RA := Algebra.adjoin S.towerTopField (Set.range zn) with hRA
    have hmap : RA.map φ = Algebra.adjoin S.towerTopField (Set.range zΩ) := by
      rw [hRA, AlgHom.map_adjoin, ← Set.range_comp]; rfl
    have h1 : IsAlgebraic RA (⟨a, DenseBlockData.field_le_Ka ha⟩ : algClosureInCompletion K) := hzalg.isAlgebraic _
    have h2 : IsAlgebraic (RA.map φ) (φ ⟨a, DenseBlockData.field_le_Ka ha⟩) :=
      h1.ringHom_of_comp_eq (Subalgebra.equivMapOfInjective RA φ hφ) φ
        (Subalgebra.equivMapOfInjective RA φ hφ).injective (RingHom.ext fun _ => rfl)
    rw [hmap] at h2
    exact S.isAlgebraic_adjoin_baseWithTower_of_adjoin_towerTopField zΩ (IntermediateField.isAlgebraic_adjoin_iff.2 h2)

end

section

variable {F : MonomialFrame K}

theorem exists_newZ_of_invertible_matrix (S : DenseBlockData F) (hS : IsStandardDenseData S) (hL3 : BreadthNotAttainedAndApproximation K F)
    (M : Matrix (Fin S.trdeg) (Fin S.trdeg) Ω) (hMK : ∀ i l, M i l ∈ completionIn K) (hMu : IsUnit M.det) (Λ : ℝ) :
    ∃ znew : Fin S.trdeg → Ω, IsStandardDenseData (S.withDenseBlock znew) ∧
      LinearIndependent Ω (S.withDenseBlock znew).relativeDifferentialDense ∧
      Submodule.span Ω (Set.range (S.withDenseBlock znew).relativeDifferentialDense) = ⊤ ∧
      ∃ ε : Matrix (Fin S.trdeg) (Fin S.trdeg) Ω, (∀ i q, (Λ : EReal) < addVal (ε i q)) ∧
        ∀ i, (S.withDenseBlock znew).relativeDifferentialDense i = ∑ q, (1 + ε) i q • ∑ l, M q l • S.relativeDifferentialDense l := by
  classical
  have hB : TowerFieldsBasicFacts K F := CodimOne.CurvesInputs.towerFieldsBasicFacts_of_std S hS
  have hL15 : MaxThickTowerDerivationStructure K F := (CodimOne.CurvesInputs.frame_hypotheses_of_std S hS).2.2.2.2.1
  have hdz : S.PartialDenseExists := DenseBlockData.partialDenseExists_of_dFree S hS hB
  have hLJKa : S.towerTopField ≤ algClosureInCompletion K := CodimOne.CurvesInputs.towerTopField_le_Ka_of_std S hS
  have hle : K ≤ algClosureInCompletion K := Curves.Local.NormalModule.le_relAlgClosure K

  set Wb := CodimOne.CurvesInputs.dzBasis S hS hB hdz with hWb
  have hdzW : ∀ l q, S.relativeDifferentialDense l (Wb q) = if q = l then 1 else 0 := by
    intro l q
    show S.restrictToRelative (differentialOf K ((CodimOne.CurvesInputs.zInKa S hS l : algClosureInCompletion K) : Ω)) (Wb q) = _
    simp only [DenseBlockData.restrictToRelative, DenseBlockData.evalAt_coe, LinearMap.comp_apply, Submodule.subtype_apply, dform_apply]
    rw [CodimOne.CurvesInputs.dzBasis_apply, CodimOne.CurvesInputs.partialDenseDerivation_zInKa S hS hdz]
    exact if_congr eq_comm rfl rfl
  set dzB : Module.Basis (Fin S.trdeg) Ω (Module.Dual Ω S.relativeDerivations) := Wb.dualBasis with hdzB_def
  have hdzB : ∀ l, dzB l = S.relativeDifferentialDense l := fun l =>
    Wb.ext (fun q => by rw [hdzB_def, Module.Basis.dualBasis_apply_self, hdzW])

  let d : algClosureInCompletion K → Module.Dual Ω S.relativeDerivations := fun h => S.restrictToRelative (differentialOf K (h : Ω))
  have hd : ∀ h, d h = ∑ l, S.partialDenseDerivation l h • dzB l := by
    intro h
    refine LinearMap.ext fun θ => ?_
    have hθ := CodimOne.CurvesInputs.eq_sum_partialDenseDerivation_of_mem_Wz S hS hB hdz θ.1 θ.2
    simp only [d, DenseBlockData.restrictToRelative, DenseBlockData.evalAt_coe, LinearMap.comp_apply, Submodule.subtype_apply, dform_apply]
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, hdzB, smul_eq_mul]
    conv_lhs => rw [hθ]
    rw [CodimOne.CurvesInputs.derivation_finsetSum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Derivation.smul_apply, smul_eq_mul, mul_comm]
    congr 1
    show _ = S.restrictToRelative (differentialOf K ((CodimOne.CurvesInputs.zInKa S hS l : algClosureInCompletion K) : Ω)) θ
    simp only [DenseBlockData.restrictToRelative, DenseBlockData.evalAt_coe, LinearMap.comp_apply, Submodule.subtype_apply, dform_apply]

  obtain ⟨cT, -, hcT'⟩ := exists_nonpos_real_le_nu_of_fintype (fun p : Fin S.trdeg × Fin S.trdeg => M⁻¹ p.1 p.2)
  have hcT : (cT : EReal) ≤ minEntryVal M⁻¹ := le_minEntryVal_iff.2 fun i j => hcT' (i, j)
  obtain ⟨cz, hcz0, hcz⟩ := exists_nonpos_real_le_nu_of_fintype (fun l : Fin S.trdeg => S.denseBlock l)
  set N' := max Λ 0 - cT + 2 with hN'def
  set N := N' - cz with hNdef

  have hdense : Dense (S.towerTopField : Set Ω) := hL15.2.1 S.tower hS.maxThick
  have step : ∀ i l, ∃ h' : K, (N : EReal) < addVal ((h' : Ω) - M i l) ∧
      ∀ q, (N : EReal) < addVal (S.partialDenseDerivation q (IntermediateField.inclusion hle h')) := by
    intro i l
    obtain ⟨a, ha, haL⟩ := Metric.dense_iff.1 hdense (M i l) (Real.exp (-N)) (Real.exp_pos _)
    have hN1 : (N : EReal) < addVal (M i l - a) := by
      rw [coe_lt_nu_iff', ← dist_eq_norm, dist_comm]; exact Metric.mem_ball.1 ha
    obtain ⟨a', ha'L, ha'Kh, ha'le⟩ := hL3.2 S.towerTopField S.baseWithTower (CodimOne.CurvesInputs.isBaseField_towerTopField S hS) (DenseBlockData.baseWithTower_le_K_of_dFree S hS)
      S.towerTopField_eq_relAlgClosure_baseWithTower' (M i l) (hMK i l) a haL
    have hT' : (N : EReal) < addVal (M i l - a') := lt_of_lt_of_le hN1 ha'le
    have ha'Ka : a' ∈ algClosureInCompletion K := hLJKa ha'L
    obtain ⟨form⟩ := exists_normalForm_of_mem_henselizationField K hS.std.1 hle ⟨a', ha'Ka⟩ ha'Kh
    obtain ⟨h', hh'1, hh'2⟩ := exists_approx_of_henselRootForm K (algClosureInCompletion K) hle ⟨a', ha'Ka⟩ form (Finset.univ.image S.partialDense) N
    refine ⟨h', ?_, fun q => ?_⟩
    · have e : (h' : Ω) - M i l = ((h' : Ω) - a') + -(M i l - a') := by ring
      rw [e]
      exact lt_of_lt_of_le (lt_min hh'1 (by rw [nu_neg_eq_nu]; exact hT')) (min_nu_le_nu_add' _ _)
    · have h2 := hh'2 (S.partialDense q) (Finset.mem_image_of_mem _ (Finset.mem_univ q))
      have h0 : S.partialDenseDerivation q ⟨a', ha'Ka⟩ = 0 := CodimOne.CurvesInputs.partialDenseDerivation_eq_zero_of_mem_towerTopField S hdz q ⟨a', ha'Ka⟩ ha'L
      have e : S.partialDenseDerivation q (IntermediateField.inclusion hle h') =
          ((S.partialDense q (IntermediateField.inclusion hle h' - ⟨a', ha'Ka⟩) : algClosureInCompletion K) : Ω) := by
        rw [map_sub, show ((S.partialDense q (IntermediateField.inclusion hle h') - S.partialDense q ⟨a', ha'Ka⟩ : algClosureInCompletion K) : Ω)
          = ((S.partialDense q (IntermediateField.inclusion hle h') : algClosureInCompletion K) : Ω) - ((S.partialDense q ⟨a', ha'Ka⟩ : algClosureInCompletion K) : Ω)
          from rfl, ← CodimOne.CurvesInputs.partialDenseDerivation_apply S q ⟨a', ha'Ka⟩, h0, sub_zero]
        rfl
      rw [e]; exact h2
  choose Tt hTt using step
  let Ttil : Matrix (Fin S.trdeg) (Fin S.trdeg) (algClosureInCompletion K) := fun i l => IntermediateField.inclusion hle (Tt i l)
  have hTtil : (N : EReal) < minEntryVal (Ttil.map (algebraMap (algClosureInCompletion K) Ω) - M) :=
    lt_minEntryVal_iff.2 fun i l => (hTt i l).1
  have hdT : ∀ q, (N : EReal) < minEntryVal (Ttil.map (S.partialDenseDerivation q)) := fun q =>
    lt_minEntryVal_iff.2 fun i l => (hTt i l).2 q
  have hz : ∀ l l', S.partialDenseDerivation l (CodimOne.CurvesInputs.zInKa S hS l') = if l = l' then 1 else 0 := by
    intro l l'; rw [CodimOne.CurvesInputs.partialDenseDerivation_zInKa S hS hdz]; exact if_congr eq_comm rfl rfl
  have hz0 : ∀ l, (cz : EReal) ≤ addVal (algebraMap (algClosureInCompletion K) Ω (CodimOne.CurvesInputs.zInKa S hS l)) := fun l => hcz l

  set Tst := Foliation.Curves.Local.NormalModule.differentialCoeffMatrix S.partialDenseDerivation (CodimOne.CurvesInputs.zInKa S hS) Ttil with hTst_def
  have h4 : (N' : EReal) < minEntryVal (Tst - M) := by
    have := nu_lower_bound_change_matrix S.partialDenseDerivation (CodimOne.CurvesInputs.zInKa S hS) Ttil M N cz hcz0 hz0 hTtil hdT
    rwa [show N + cz = N' by rw [hNdef]; ring] at this

  obtain ⟨hepsN, hNc, hΛ⟩ := Foliation.Curves.Local.NormalModule.lt_minEntryVal_sub_mul_inv_and_bounds M Tst N' cT 0 Λ hcT le_rfl
    (by rw [hN'def]; linarith) h4
  set eps := (Tst - M) * M⁻¹ with heps_def
  have heps : 0 < minEntryVal eps := lt_trans (by exact_mod_cast hNc) hepsN
  have hu := Foliation.Curves.Local.NormalModule.isUnit_det_one_add heps
  have hMinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hMu
  have hTst : Tst = (1 + eps) * M := by
    rw [heps_def, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, hMinv, Matrix.mul_one]; abel
  set zn : Fin S.trdeg → algClosureInCompletion K := fun i => ∑ l, Ttil i l * CodimOne.CurvesInputs.zInKa S hS l with hzn
  set Fv : Fin S.trdeg → Module.Dual Ω S.relativeDerivations := fun i => d (zn i) with hFv
  have hnew : Fv = matAct (1 + eps) (matAct M dzB) := by
    funext i
    rw [hFv]
    simp only
    rw [Foliation.Curves.Local.NormalModule.differential_sum_mul_eq_matAct_differentialCoeffMatrix S.partialDenseDerivation (CodimOne.CurvesInputs.zInKa S hS) hz dzB d hd Ttil i, ← matAct_mul, ← hTst]
  have hMu' : IsUnit ((1 + eps) * M).det := by rw [Matrix.det_mul]; exact hu.mul hMu
  have hback : ∀ j, dzB j = matAct ((1 + eps) * M)⁻¹ Fv j := by
    intro j
    rw [hnew, ← matAct_mul (1 + eps) M, ← matAct_mul, Matrix.nonsing_inv_mul _ hMu', matAct_one]
  have hspan : ⊤ ≤ Submodule.span Ω (Set.range Fv) := by
    rw [← dzB.span_eq]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    rw [hback j]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hli : LinearIndependent Ω Fv := by
    have := Module.Finite.of_basis dzB
    exact linearIndependent_of_top_le_span_of_card_eq_finrank hspan (Module.finrank_eq_card_basis dzB).symm
  have hzK : ∀ i, (zn i : Ω) ∈ K := by
    intro i
    rw [hzn]
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul]
    exact sum_mem fun l _ => mul_mem (Tt i l).2 (hS.z_mem l)
  have hStd := withDenseBlock_dfree_of_linearIndependent S hS zn hzK hli
  refine ⟨fun i => (zn i : Ω), hStd, hli, top_le_iff.1 hspan, eps, fun i q => ?_, fun i => ?_⟩
  · have h1 : (Λ : EReal) < ((N' + cT : ℝ) : EReal) := EReal.coe_lt_coe_iff.2 (by linarith)
    exact lt_of_lt_of_le (lt_trans h1 hepsN) (minEntryVal_le eps i q)
  · have := congrFun hnew i
    simp only [matAct, hdzB] at this
    exact this

end

theorem changeOfDenseCoordinatesExists (K : IntermediateField k Ω) (F : MonomialFrame K) : ChangeOfDenseCoordinatesExists K F := by
  intro S hS M hMK hMu Λ
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hL3, _⟩ := allStatements_of_std K F hS.std
  exact exists_newZ_of_invertible_matrix S hS hL3 M hMK hMu Λ

end Foliation.AllRanks.Local.DenseDecomposition

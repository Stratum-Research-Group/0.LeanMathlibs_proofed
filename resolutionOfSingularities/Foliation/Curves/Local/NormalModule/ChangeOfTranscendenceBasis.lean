import Foliation.Curves.Local.NormalModule.DenseBlockBase
import Foliation.Curves.Local.NormalModule.NearIdentityBasisChange
import Foliation.Curves.Local.NormalModule.NewtonApproximation
import Foliation.Curves.Local.NormalModule.RelativeAlgebraicClosure
import Foliation.Curves.Local.NormalModule.AnnihilatorRestriction
import Foliation.Curves.Local.Derivations.HenselizationFieldNormalForm
import Foliation.Algebra.DerivationAlgebraicExtension

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations NormalModule

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

namespace DenseBlockData

variable {F : MonomialFrame K} (S : DenseBlockData F)

theorem evalAt_coe (x : algClosureInCompletion K) : differentialOf K (x : Ω) = dform (k := k) (KK := Ω) x := by
  unfold differentialOf; rw [dif_pos x.2]

theorem towerTopField_eq_relAlgClosure_baseWithTower' : S.towerTopField = relAlgClosure S.baseWithTower :=
  le_antisymm (S.L_le_relAlgClosure_baseWithTower _) (by
    have := relAlgClosure_mono S.baseWithTower_le_towerTopField
    rwa [relAlgClosure_L_eq_self] at this)

theorem baseWithTower_le_K' (hS : S.IsStandard) : S.baseWithTower ≤ K := by
  unfold baseWithTower; rw [IntermediateField.adjoin_le_iff]
  rintro w ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨p, rfl⟩)
  · exact hS.standard.2.valueCoord_mem i
  · exact hS.standard.2.residueCoord_mem j
  · exact hS.tower_mem_field p

theorem Ka_le_relAlgClosureAdjoin (hS : S.IsStandard) : algClosureInCompletion K ≤ relAlgClosureAdjoin S.towerTopField (Set.range S.denseBlock) :=
  relAlgClosure_le_relAlgClosure_of_le_relAlgClosure (S.field_le_relAlgClosureAdjoin_towerTopField_z hS)

theorem isAlgebraic_adjoin_towerTopField_range_z (hS : S.IsStandard) (a : algClosureInCompletion K) :
    IsAlgebraic (IntermediateField.adjoin S.towerTopField (Set.range S.denseBlock)) (a : Ω) := by
  have h1 : (a : Ω) ∈ relAlgClosureAdjoin S.towerTopField (Set.range S.denseBlock) := S.Ka_le_relAlgClosureAdjoin hS a.2
  have h2 : IsAlgebraic (IntermediateField.adjoin k ((S.towerTopField : Set Ω) ∪ Set.range S.denseBlock)) (a : Ω) :=
    (mem_relAlgClosure_iff _ _).1 h1
  have hle' : IntermediateField.adjoin k ((S.towerTopField : Set Ω) ∪ Set.range S.denseBlock) ≤
      (IntermediateField.adjoin S.towerTopField (Set.range S.denseBlock)).restrictScalars k := by
    rw [IntermediateField.adjoin_le_iff]
    rintro w (hw | hw)
    · exact (IntermediateField.mem_restrictScalars k).2
        (IntermediateField.algebraMap_mem _ (⟨w, hw⟩ : S.towerTopField))
    · exact (IntermediateField.mem_restrictScalars k).2 (IntermediateField.subset_adjoin _ _ hw)
  exact isAlgebraic_of_le_subfield (F1 := (IntermediateField.adjoin k ((S.towerTopField : Set Ω) ∪ Set.range S.denseBlock)).toSubfield)
    (F2 := (IntermediateField.adjoin S.towerTopField (Set.range S.denseBlock)).toSubfield) (fun x hx => hle' hx) h2

theorem isAlgebraic_adjoin_baseWithTower_of_adjoin_towerTopField (zΩ : Fin S.trdeg → Ω) {a : Ω}
    (h3 : IsAlgebraic (IntermediateField.adjoin S.towerTopField (Set.range zΩ)) a) :
    IsAlgebraic (IntermediateField.adjoin S.baseWithTower (Set.range zΩ)) a := by
  have hcl : (IntermediateField.adjoin S.towerTopField (Set.range zΩ)).toSubfield ≤
      (algebraicClosure (IntermediateField.adjoin S.baseWithTower (Set.range zΩ)).toSubfield Ω).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro y (⟨c, rfl⟩ | ⟨i, rfl⟩)
    · refine mem_algebraicClosure_iff.2 ?_
      have hc : (c : Ω) ∈ relAlgClosure S.baseWithTower := S.towerTopField_eq_relAlgClosure_baseWithTower' ▸ c.2
      have hc1 : IsAlgebraic S.baseWithTower (c : Ω) := (mem_relAlgClosure_iff _ _).1 hc
      refine isAlgebraic_of_le_subfield (F1 := S.baseWithTower.toSubfield) ?_ hc1
      intro x hx
      exact IntermediateField.algebraMap_mem _ (⟨x, hx⟩ : S.baseWithTower)
    · exact mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap
        (⟨zΩ i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ :
          (IntermediateField.adjoin S.baseWithTower (Set.range zΩ)).toSubfield))
  exact isAlgebraic_trans_subfield (fun y hy => mem_algebraicClosure_iff.1 (hcl hy)) h3

theorem withDenseBlock_isStandard_of_linearIndependent_dz (hS : S.IsStandard) (zn : Fin S.trdeg → algClosureInCompletion K) (hzK : ∀ i, (zn i : Ω) ∈ K)
    (hli : LinearIndependent Ω (fun i => S.restrictToRelative (differentialOf K (zn i : Ω)))) :
    (S.withDenseBlock (fun i => (zn i : Ω))).IsStandard := by
  classical
  have hk : CharZero k := hS.standard.1.1
  have hLJKa := S.towerTopField_le_Ka hS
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
      simp only [restrictToRelative, evalAt_coe]
      rw [LinearMap.sum_apply]
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, Submodule.subtype_apply, dform_apply,
        smul_eq_mul, LinearMap.zero_apply]
      exact key θ θ.2
    have := Fintype.linearIndependent_iff.1 hli (fun j => (c j : Ω)) h2 i
    exact Subtype.ext this

  have hAI : AlgebraicIndependent S.towerTopField zn :=
    Algebra.algebraicIndependentOfKaehlerLinearIndependent (↥S.towerTopField) (↥(algClosureInCompletion K)) (Fin S.trdeg) zn hKi

  let zA : Fin S.trdeg → algClosureInCompletion K := fun l => ⟨S.denseBlock l, field_le_Ka (hS.denseBlock_mem_field l)⟩
  have hzAi : AlgebraicIndependent S.towerTopField zA :=
    AlgebraicIndependent.of_comp φ (S.algebraicIndependent_z_towerTopField hS)
  have hzA : IsTranscendenceBasis S.towerTopField zA := by
    refine (isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic).2 ⟨hzAi, ⟨fun a => ?_⟩⟩
    set RA := Algebra.adjoin S.towerTopField (Set.range zA) with hRA
    have hmap : RA.map φ = Algebra.adjoin S.towerTopField (Set.range S.denseBlock) := by
      rw [hRA, AlgHom.map_adjoin, ← Set.range_comp]; rfl
    have h3 : IsAlgebraic (IntermediateField.adjoin S.towerTopField (Set.range S.denseBlock)) (a : Ω) :=
      S.isAlgebraic_adjoin_towerTopField_range_z hS a
    have h4 : IsAlgebraic (RA.map φ) (φ a) := by
      rw [hmap]; exact IntermediateField.isAlgebraic_adjoin_iff.1 h3
    exact h4.of_ringHom_of_comp_eq (Subalgebra.equivMapOfInjective RA φ hφ) φ
      (Subalgebra.equivMapOfInjective RA φ hφ).surjective hφ (RingHom.ext fun _ => rfl)

  have hzn : IsTranscendenceBasis S.towerTopField zn :=
    hAI.isTranscendenceBasis_of_lift_trdeg_le_of_finite hzA.lift_cardinalMk_eq_trdeg.ge
  have hzalg := hzn.isAlgebraic

  letI : Algebra S.baseWithTower S.towerTopField := (IntermediateField.inclusion S.baseWithTower_le_towerTopField).toRingHom.toAlgebra
  haveI : IsScalarTower S.baseWithTower S.towerTopField Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  refine ⟨hS.standard, hS.derivation_mem_field, hS.exists_derivation_ne_zero, hS.tower_maxThick, hS.tower_mem_field, hzK, ?_, ?_, hS.flatChart_isChart⟩
  · have h1 : AlgebraicIndependent S.towerTopField (φ ∘ zn) := hAI.map' hφ
    show AlgebraicIndependent S.baseWithTower (fun i => (zn i : Ω))
    exact AlgebraicIndependent.restrictScalars (RingHom.injective _) h1
  · intro a ha
    set zΩ : Fin S.trdeg → Ω := fun i => (zn i : Ω) with hzΩ
    set RA := Algebra.adjoin S.towerTopField (Set.range zn) with hRA
    have hmap : RA.map φ = Algebra.adjoin S.towerTopField (Set.range zΩ) := by
      rw [hRA, AlgHom.map_adjoin, ← Set.range_comp]; rfl
    have h1 : IsAlgebraic RA (⟨a, field_le_Ka ha⟩ : algClosureInCompletion K) := hzalg.isAlgebraic _
    have h2 : IsAlgebraic (RA.map φ) (φ ⟨a, field_le_Ka ha⟩) :=
      h1.ringHom_of_comp_eq (Subalgebra.equivMapOfInjective RA φ hφ) φ
        (Subalgebra.equivMapOfInjective RA φ hφ).injective (RingHom.ext fun _ => rfl)
    rw [hmap] at h2
    exact S.isAlgebraic_adjoin_baseWithTower_of_adjoin_towerTopField zΩ (IntermediateField.isAlgebraic_adjoin_iff.2 h2)

end DenseBlockData

end Foliation.Curves.Local.NormalModule

namespace Foliation.Curves.Local.NormalModule

open Derivations NormalModule

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

section

theorem exists_nonpos_real_le_nu_of_fintype {ι : Type*} [Fintype ι] (f : ι → Ω) :
    ∃ c : ℝ, c ≤ 0 ∧ ∀ i, (c : EReal) ≤ addVal (f i) := by
  refine ⟨-∑ i, |addValReal (f i)|, neg_nonpos.2 (Finset.sum_nonneg fun i _ => abs_nonneg _), fun i => ?_⟩
  by_cases h : f i = 0
  · rw [h, nu_zero']; exact le_top
  · rw [nu_eq_neg_log_norm h]
    refine EReal.coe_le_coe_iff.2 ?_
    have h1 : |addValReal (f i)| ≤ ∑ j, |addValReal (f j)| :=
      Finset.single_le_sum (f := fun j => |addValReal (f j)|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := neg_abs_le (addValReal (f i))
    have h3 : addValReal (f i) = -Real.log ‖f i‖ := rfl
    linarith

theorem exists_real_add_nu_le_of_bdd (θ : Derivation k Ω Ω) (hθ : IsBoundedDerivation θ) :
    ∃ c : ℝ, ∀ g : Ω, (c : EReal) + addVal g ≤ addVal (θ g) := by
  obtain ⟨c, -, hc⟩ := EReal.lt_iff_exists_real_btwn.mp hθ
  refine ⟨c, fun g => ?_⟩
  by_cases hg : g = 0
  · rw [hg, map_zero, nu_zero']; exact le_top
  by_cases hθg : θ g = 0
  · rw [hθg, nu_zero']; exact le_top
  have h2 : derivationOrder θ ≤ addVal (θ g) - addVal g := by unfold derivationOrder; exact iInf_le_of_le g (iInf_le _ hg)
  have h1 : (c : EReal) ≤ addVal (θ g) - addVal g := le_trans hc.le h2
  rw [nu_eq_neg_log_norm hg, nu_eq_neg_log_norm hθg] at *
  rw [← EReal.coe_sub] at h1
  rw [← EReal.coe_add]
  have := EReal.coe_le_coe_iff.1 h1
  exact EReal.coe_le_coe_iff.2 (by linarith)

end

open NormalModule

namespace DenseBlockData

variable {F : MonomialFrame K} (S : DenseBlockData F)

theorem existsBasisNearCompanion' (hB : TowerFieldsBasicFacts K F) (hL15 : MaxThickTowerDerivationStructure K F) (hL3 : BreadthNotAttainedAndApproximation K F) : S.ExistsBasisNearCompanion := by
  classical
  intro hS hD hz1 hext ω T α hTK hTu hTω hlast Λ0
  have hdz : S.PartialDenseExists := S.partialDenseExists_of_isStandard hS hB
  have hLJKa := S.towerTopField_le_Ka hS
  have hle : K ≤ algClosureInCompletion K := le_relAlgClosure_self K

  obtain ⟨nab, hnab, hcon⟩ := (S.normalConnection_isConnection hL15 hB hS hD hext).2
  have hnabf : ⇑nab = S.normalConnection hext := funext hnab

  set Wb := dzBasis S hS hB hdz with hWb
  have hdzW : ∀ l q, S.relativeDifferentialDense l (Wb q) = if q = l then 1 else 0 := by
    intro l q
    show S.restrictToRelative (differentialOf K ((zKa S hS l : algClosureInCompletion K) : Ω)) (Wb q) = _
    simp only [restrictToRelative, evalAt_coe, LinearMap.comp_apply, Submodule.subtype_apply, dform_apply]
    rw [dzBasis_apply, partialDenseDerivation_zKa S hS hdz]
    exact if_congr eq_comm rfl rfl
  set dzB : Module.Basis (Fin S.trdeg) Ω (Module.Dual Ω S.relativeDerivations) := Wb.dualBasis with hdzB_def
  have hdzB : ∀ l, dzB l = S.relativeDifferentialDense l := fun l =>
    Wb.ext (fun q => by rw [hdzB_def, Module.Basis.dualBasis_apply_self, hdzW])

  let d : algClosureInCompletion K → Module.Dual Ω S.relativeDerivations := fun h => S.restrictToRelative (differentialOf K (h : Ω))
  have hd : ∀ h, d h = ∑ l, S.partialDenseDerivation l h • dzB l := by
    intro h
    refine LinearMap.ext fun θ => ?_
    have hθ := eq_sum_partialDenseDerivation_of_mem_Wz S hS hB hdz θ.1 θ.2
    simp only [d, restrictToRelative, evalAt_coe, LinearMap.comp_apply, Submodule.subtype_apply, dform_apply]
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, hdzB, smul_eq_mul]
    conv_lhs => rw [hθ]
    rw [sum_derivation_apply_Ka]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Derivation.smul_apply, smul_eq_mul, mul_comm]
    congr 1
    show _ = S.restrictToRelative (differentialOf K ((zKa S hS l : algClosureInCompletion K) : Ω)) θ
    simp only [restrictToRelative, evalAt_coe, LinearMap.comp_apply, Submodule.subtype_apply, dform_apply]

  have hDD := (extendedDerivation_mem_boundedDerivations_and_eq_Df S hS hL15 hB).1
  obtain ⟨φ0, hphi⟩ := exists_real_add_nu_le_of_bdd S.extendedDerivation ((hL15.2.2.2.2.2.1 _).1 hDD)
  obtain ⟨cT, -, hcT'⟩ := exists_nonpos_real_le_nu_of_fintype (fun p : Fin S.trdeg × Fin S.trdeg => T⁻¹ p.1 p.2)
  have hcT : (cT : EReal) ≤ minEntryVal T⁻¹ := le_minEntryVal_iff.2 fun i j => hcT' (i, j)
  obtain ⟨cα, hcα0, hcα⟩ := exists_nonpos_real_le_nu_of_fintype α
  set c0 := min φ0 cα with hc0
  have hc00 : c0 ≤ 0 := (min_le_right _ _).trans hcα0
  have hc0phi : c0 ≤ φ0 := min_le_left _ _
  have hc0α : ∀ q, (c0 : EReal) ≤ addVal (α q) := fun q =>
    (EReal.coe_le_coe_iff.2 (min_le_right _ _)).trans (hcα q)
  set N := max Λ0 0 - cT - c0 + 2 with hNdef
  have hN : max Λ0 0 - cT - c0 + 1 < N := by rw [hNdef]; linarith

  have hdense : Dense (S.towerTopField : Set Ω) := hL15.2.1 S.tower hS.tower_maxThick
  have step : ∀ i l, ∃ h' : K, (N : EReal) < addVal ((h' : Ω) - T i l) ∧
      ∀ q, (N : EReal) < addVal (S.partialDenseDerivation q (IntermediateField.inclusion hle h')) := by
    intro i l
    obtain ⟨a, ha, haL⟩ := Metric.dense_iff.1 hdense (T i l) (Real.exp (-N)) (Real.exp_pos _)
    have hN1 : (N : EReal) < addVal (T i l - a) := by
      rw [coe_lt_nu_iff', ← dist_eq_norm, dist_comm]; exact Metric.mem_ball.1 ha
    obtain ⟨a', ha'L, ha'Kh, ha'le⟩ := hL3.2 S.towerTopField S.baseWithTower (S.isBaseField_towerTopField hS) (S.baseWithTower_le_K' hS)
      S.towerTopField_eq_relAlgClosure_baseWithTower' (T i l) (hTK i l) a haL
    have hT' : (N : EReal) < addVal (T i l - a') := lt_of_lt_of_le hN1 ha'le
    have ha'Ka : a' ∈ algClosureInCompletion K := hLJKa ha'L
    obtain ⟨form⟩ := exists_normalForm_of_mem_henselizationField K hS.standard.1 hle ⟨a', ha'Ka⟩ ha'Kh
    obtain ⟨h', hh'1, hh'2⟩ := exists_approx_of_henselRootForm K (algClosureInCompletion K) hle ⟨a', ha'Ka⟩ form (Finset.univ.image S.partialDense) N
    refine ⟨h', ?_, fun q => ?_⟩
    · have e : (h' : Ω) - T i l = ((h' : Ω) - a') + -(T i l - a') := by ring
      rw [e]
      exact lt_of_lt_of_le (lt_min hh'1 (by rw [nu_neg_eq_nu]; exact hT')) (min_nu_le_nu_add' _ _)
    · have h2 := hh'2 (S.partialDense q) (Finset.mem_image_of_mem _ (Finset.mem_univ q))
      have h0 : S.partialDenseDerivation q ⟨a', ha'Ka⟩ = 0 := partialDenseDerivation_eq_zero_of_mem_towerTopField S hdz q ⟨a', ha'Ka⟩ ha'L
      have e : S.partialDenseDerivation q (IntermediateField.inclusion hle h') =
          ((S.partialDense q (IntermediateField.inclusion hle h' - ⟨a', ha'Ka⟩) : algClosureInCompletion K) : Ω) := by
        rw [map_sub, show ((S.partialDense q (IntermediateField.inclusion hle h') - S.partialDense q ⟨a', ha'Ka⟩ : algClosureInCompletion K) : Ω)
          = ((S.partialDense q (IntermediateField.inclusion hle h') : algClosureInCompletion K) : Ω) - ((S.partialDense q ⟨a', ha'Ka⟩ : algClosureInCompletion K) : Ω)
          from rfl, ← partialDenseDerivation_apply S q ⟨a', ha'Ka⟩, h0, sub_zero]
        rfl
      rw [e]; exact h2
  choose Tt hTt using step
  let Ttil : Matrix (Fin S.trdeg) (Fin S.trdeg) (algClosureInCompletion K) := fun i l => IntermediateField.inclusion hle (Tt i l)
  have hTtil : (N : EReal) < minEntryVal (Ttil.map (algebraMap (algClosureInCompletion K) Ω) - T) :=
    lt_minEntryVal_iff.2 fun i l => (hTt i l).1
  have hdT : ∀ q, (N : EReal) < minEntryVal (Ttil.map (S.partialDenseDerivation q)) := fun q =>
    lt_minEntryVal_iff.2 fun i l => (hTt i l).2 q
  have hz : ∀ l l', S.partialDenseDerivation l (zKa S hS l') = if l = l' then 1 else 0 := by
    intro l l'; rw [partialDenseDerivation_zKa S hS hdz]; exact if_congr eq_comm rfl rfl
  have hz0 : ∀ l, 0 ≤ addVal (algebraMap (algClosureInCompletion K) Ω (zKa S hS l)) := fun l =>
    zero_le_nu_iff.2 (hz1 l)
  have hTω' : ∀ i : Fin S.trdeg, (⇑nab)^[i] ω = matAct T dzB i := by
    intro i; rw [hnabf, hTω i]; simp only [matAct, hdzB]
  have hlast' : (⇑nab)^[S.trdeg] ω = -∑ q : Fin S.trdeg, α q • (⇑nab)^[q] ω := by
    rw [hnabf]; exact hlast
  obtain ⟨hli, hspan, hBex, hBall⟩ := Foliation.Curves.Local.NormalModule.differentialBasis_and_connectionMatrix_near_companion S.extendedDerivation φ0 hphi nab hcon dzB ω α hlast' T hTu
    hTω' Λ0 N cT c0 hcT hc00 hc0phi hc0α hN S.partialDenseDerivation (zKa S hS) hz hz0 d hd Ttil hTtil hdT

  set zn : Fin S.trdeg → algClosureInCompletion K := fun i => ∑ l, Ttil i l * zKa S hS l with hzn
  have hzK : ∀ i, (zn i : Ω) ∈ K := by
    intro i
    rw [hzn]
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul]
    exact sum_mem fun l _ => mul_mem (Tt i l).2 (hS.denseBlock_mem_field l)
  have hStd := S.withDenseBlock_isStandard_of_linearIndependent_dz hS zn hzK hli
  refine ⟨fun i => (zn i : Ω), hStd, hli, top_le_iff.1 hspan, ?_, ?_⟩
  · obtain ⟨Bn, hBn⟩ := hBex
    exact ⟨Bn, fun i => by rw [← hnabf]; exact hBn i⟩
  · intro Bn hBn
    exact hBall Bn (fun i => by rw [hnabf]; exact hBn i)

end DenseBlockData

end Foliation.Curves.Local.NormalModule

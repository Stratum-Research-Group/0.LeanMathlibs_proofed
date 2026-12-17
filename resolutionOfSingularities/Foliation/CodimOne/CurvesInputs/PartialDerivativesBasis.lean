import Foliation.Statement.CodimOneInputsLocalStep
import Foliation.Curves.Local.NormalModule.NormalModuleResults
import Foliation.Curves.Local.ThickTowers.StandardSettingFacts
namespace Foliation.CodimOne.CurvesInputs end Foliation.CodimOne.CurvesInputs

universe u
namespace Foliation.Curves.Local.NormalModule
open Derivations
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

namespace DenseBlockData
variable {F : MonomialFrame K} (S : DenseBlockData F)

theorem x_mem_frameFieldAlgClosure_of_dFree (hstd : Statement.IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) (i : Fin F.valueRank) : F.valueCoord i ∈ frameFieldAlgClosure F := by
  have hf := hstd.std.2
  rw [← hf.valuePow_valueCoord i]
  exact hB.1 _ (Submodule.subset_span ⟨F.valueCoord i, ⟨hf.valueCoord_mem i, hf.valueCoord_ne_zero i⟩, rfl⟩)

theorem t_mem_frameFieldAlgClosure_of_towerFieldsBasicFacts (hB : TowerFieldsBasicFacts K F) (j : Fin F.residueTrdeg) : F.residueCoord j ∈ frameFieldAlgClosure F :=
  hB.2.1 (le_relAlgClosure _ (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩))

theorem tower_L_le_towerTopField_of_dFree (hstd : Statement.IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) (j : ℕ) (hj : j ≤ S.tower.numBlocks) :
    S.tower.stageField F j ≤ S.towerTopField :=
  (hB.2.2.2.1 S.tower hstd.maxThick.1 j S.tower.numBlocks hj).1

theorem frameFieldAlgClosure_le_towerTopField_of_dFree (hstd : Statement.IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) : frameFieldAlgClosure F ≤ S.towerTopField :=
  S.tower_L_le_towerTopField_of_dFree hstd hB 0 (Nat.zero_le _)

theorem towerTopField_le_Ka_of_dFree (hstd : Statement.IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) : S.towerTopField ≤ algClosureInCompletion K :=
  (hB.2.2.2.1 S.tower hstd.maxThick.1 S.tower.numBlocks S.tower.numBlocks le_rfl).2

theorem tower_yy_mem_L_succ (p : S.tower.Index) : S.tower.elemAt p ∈ S.tower.stageField F (p.1.val + 1) := by
  simp only [BlockTower.stageField, dif_pos p.1.isLt]
  exact le_relAlgClosure _ (IntermediateField.subset_adjoin _ _ (Or.inr ⟨p.2, rfl⟩))

theorem tower_yy_mem_towerTopField_of_dFree (hstd : Statement.IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) (p : S.tower.Index) : S.tower.elemAt p ∈ S.towerTopField :=
  S.tower_L_le_towerTopField_of_dFree hstd hB _ p.1.isLt (S.tower_yy_mem_L_succ p)

theorem baseWithTower_le_towerTopField_of_dFree (hstd : Statement.IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) : S.baseWithTower ≤ S.towerTopField := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro y ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨p, rfl⟩)
  · exact S.frameFieldAlgClosure_le_towerTopField_of_dFree hstd hB (S.x_mem_frameFieldAlgClosure_of_dFree hstd hB i)
  · exact S.frameFieldAlgClosure_le_towerTopField_of_dFree hstd hB (t_mem_frameFieldAlgClosure_of_towerFieldsBasicFacts hB j)
  · exact S.tower_yy_mem_towerTopField_of_dFree hstd hB p

theorem baseWithTower_le_K_of_dFree (hstd : Statement.IsStandardDenseData S) : S.baseWithTower ≤ K := by
  have hf := hstd.std.2
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro y ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨p, rfl⟩)
  · exact hf.valueCoord_mem i
  · exact hf.residueCoord_mem j
  · exact hstd.tower_mem p

theorem tower_L_le_relAlgClosure_baseWithTower (j : ℕ) : S.tower.stageField F j ≤ relAlgClosure S.baseWithTower := by
  induction j with
  | zero =>
    refine relAlgClosure_mono (IntermediateField.adjoin.mono _ _ _ ?_)
    intro y hy; exact Or.inl hy
  | succ j ih =>
    simp only [BlockTower.stageField]
    split_ifs with h
    · refine relAlgClosure_le ?_ (relAlgClosure_closed S.baseWithTower)
      refine IntermediateField.adjoin_le_iff.2 ?_
      rintro y (hy | ⟨t, rfl⟩)
      · exact ih hy
      · exact le_relAlgClosure _ (IntermediateField.subset_adjoin _ _ (Or.inr ⟨⟨⟨j, h⟩, t⟩, rfl⟩))
    · exact ih

theorem towerTopField_eq_relAlgClosure_baseWithTower_of_dFree (hstd : Statement.IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) : S.towerTopField = relAlgClosure S.baseWithTower :=
  le_antisymm (S.tower_L_le_relAlgClosure_baseWithTower _)
    (relAlgClosure_le (S.baseWithTower_le_towerTopField_of_dFree hstd hB) (mem_tower_L_of_isAlgebraic F S.tower S.tower.numBlocks))

theorem isTowerTopGaloisStable_of_dFree (hstd : Statement.IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) : S.IsTowerTopGaloisStable := by
  intro σ hσ a ha
  have hLJ := S.towerTopField_eq_relAlgClosure_baseWithTower_of_dFree hstd hB
  rw [hLJ] at ha ⊢
  obtain ⟨p, hp0, hpa⟩ := (mem_relAlgClosure_iff _ _).1 ha
  refine (mem_relAlgClosure_iff _ _).2 ⟨p, hp0, ?_⟩
  have hK1Ka : S.baseWithTower ≤ algClosureInCompletion K := (S.baseWithTower_le_K_of_dFree hstd).trans (le_relAlgClosure K)
  let φ : S.baseWithTower →+* algClosureInCompletion K := (IntermediateField.inclusion hK1Ka).toRingHom
  let q := p.map φ
  have hcomp : ((algClosureInCompletion K).val.toRingHom).comp φ = algebraMap S.baseWithTower Ω := by ext c; rfl
  have key : ∀ b : algClosureInCompletion K, ((q.eval b : algClosureInCompletion K) : Ω) = Polynomial.aeval (b : Ω) p := by
    intro b
    rw [Polynomial.aeval_def, Polynomial.eval_map, ← hcomp]
    exact Polynomial.hom_eval₂ p φ ((algClosureInCompletion K).val.toRingHom) b
  have hq0 : q.eval a = 0 := by
    apply Subtype.ext; rw [key]; simpa using hpa
  have hσq : q.map σ.toRingEquiv.toRingHom = q := by
    rw [Polynomial.map_map]
    congr 1
    ext c
    have hcK : ((φ c : algClosureInCompletion K) : Ω) ∈ K := (S.baseWithTower_le_K_of_dFree hstd) c.2
    exact congrArg Subtype.val (hσ.1 (φ c) hcK)
  have h2 : q.eval (σ a) = 0 := by
    have := Polynomial.eval₂_hom σ.toRingEquiv.toRingHom a (p := q)
    rw [hq0, map_zero, ← Polynomial.eval_map, hσq] at this
    simpa using this
  rw [← key, h2]; rfl

end DenseBlockData

namespace DenseBlockData
variable {F : MonomialFrame K} (S : DenseBlockData F)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in

theorem partialDenseExists_of_dFree (hstd : Statement.IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) : S.PartialDenseExists := by
  intro q
  have hk : CharZero k := hstd.std.1.1
  have hΩ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  set L := S.towerTopField with hLdef
  have hK1L := S.baseWithTower_le_towerTopField_of_dFree hstd hB
  let iKL : Algebra S.baseWithTower L := (IntermediateField.inclusion hK1L).toRingHom.toAlgebra
  have : IsScalarTower S.baseWithTower L Ω := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic S.baseWithTower L := ⟨fun y => by
    have h1 : IsAlgebraic S.baseWithTower (y : Ω) := by
      have hy : (y : Ω) ∈ relAlgClosure S.baseWithTower := (S.towerTopField_eq_relAlgClosure_baseWithTower_of_dFree hstd hB) ▸ y.2
      exact (mem_relAlgClosure_iff _ _).1 hy
    exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom S.baseWithTower L Ω)
      (algebraMap L Ω).injective).1 h1⟩
  have hzL : AlgebraicIndependent L S.denseBlock := AlgebraicIndependent.extendScalars L hstd.z_indep
  let E0 : IntermediateField L Ω := IntermediateField.adjoin L (Set.range S.denseBlock)
  let e := hzL.aevalEquivField
  have : Algebra.FormallyEtale (MvPolynomial (Fin S.trdeg) L) (FractionRing (MvPolynomial (Fin S.trdeg) L)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (MvPolynomial (Fin S.trdeg) L))
  let D0 : Derivation L (MvPolynomial (Fin S.trdeg) L) (FractionRing (MvPolynomial (Fin S.trdeg) L)) :=
    (Algebra.linearMap (MvPolynomial (Fin S.trdeg) L) (FractionRing (MvPolynomial (Fin S.trdeg) L))).compDer (MvPolynomial.pderiv q)
  obtain ⟨D1, hD1⟩ := ThickTowers.exists_derivation_extend_of_formallyEtale (R := L) (S := (MvPolynomial (Fin S.trdeg) L)) (T := FractionRing (MvPolynomial (Fin S.trdeg) L))
    (M := FractionRing (MvPolynomial (Fin S.trdeg) L)) D0
  let D2 : Derivation L E0 E0 := (ThickTowers.exists_derivation_transport_algEquiv e D1).choose
  have hD2 : ∀ a, D2 (e a) = e (D1 a) := (ThickTowers.exists_derivation_transport_algEquiv e D1).choose_spec
  have hD2z : ∀ l (hl : S.denseBlock l ∈ E0), D2 ⟨S.denseBlock l, hl⟩ = if l = q then 1 else 0 := by
    intro l hl
    have he : e (algebraMap (MvPolynomial (Fin S.trdeg) L) (FractionRing (MvPolynomial (Fin S.trdeg) L)) (MvPolynomial.X l)) = ⟨S.denseBlock l, hl⟩ := by
      apply Subtype.ext
      rw [AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe]
      simp
    rw [← he, hD2]
    have := congrArg (fun d : Derivation L (MvPolynomial (Fin S.trdeg) L) (FractionRing (MvPolynomial (Fin S.trdeg) L)) => d (MvPolynomial.X l)) hD1
    simp only [Derivation.compAlgebraMap_apply] at this
    rw [this]
    simp only [D0, Algebra.linearMap_apply, MvPolynomial.pderiv_X,
      Pi.single_apply]
    split_ifs with h
    · subst h; simp
    · simp [Pi.single_apply, h]
  have hE0Ka : E0.toSubfield ≤ (algClosureInCompletion K).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.2 ?_
    rintro y (⟨c, rfl⟩ | ⟨l, rfl⟩)
    · exact S.towerTopField_le_Ka_of_dFree hstd hB c.2
    · exact le_relAlgClosure K (hstd.z_mem l)
  let fE : E0 →+* algClosureInCompletion K :=
    { toFun := fun x => ⟨x, hE0Ka x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let fL : L →+* algClosureInCompletion K :=
    { toFun := fun x => ⟨x, S.towerTopField_le_Ka_of_dFree hstd hB x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let iE : Algebra E0 (algClosureInCompletion K) := fE.toAlgebra
  let iL : Algebra L (algClosureInCompletion K) := fL.toAlgebra
  have : IsScalarTower L E0 (algClosureInCompletion K) := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E0 (algClosureInCompletion K) Ω := .of_algebraMap_eq fun _ => rfl
  have hzspan : ∀ y ∈ K, IsAlgebraic E0.toSubfield y := by
    intro y hy
    have h1 := hstd.z_span y hy
    have hle : (IntermediateField.adjoin S.baseWithTower (Set.range S.denseBlock)).toSubfield ≤ E0.toSubfield := by
      rw [IntermediateField.adjoin_toSubfield, IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.2 ?_
      rintro w (⟨c, rfl⟩ | ⟨l, rfl⟩)
      · exact Subfield.subset_closure (Or.inl ⟨⟨c, hK1L c.2⟩, rfl⟩)
      · exact Subfield.subset_closure (Or.inr ⟨l, rfl⟩)
    exact isAlgebraic_of_le_subfield hle h1
  have : Algebra.IsAlgebraic E0 (algClosureInCompletion K) := ⟨fun a => by
    have h1 : IsAlgebraic E0.toSubfield (a : Ω) := by
      refine isAlgebraic_trans_subfield (F2 := K.toSubfield) (fun y hy => hzspan y hy) ?_
      exact (mem_relAlgClosure_iff K _).1 a.2
    exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom E0 (algClosureInCompletion K) Ω)
      (algebraMap (algClosureInCompletion K) Ω).injective).1 h1⟩
  have : CharZero E0 := (algebraMap E0 Ω).charZero
  have : Algebra.IsSeparable E0 (algClosureInCompletion K) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale E0 (algClosureInCompletion K) := Algebra.FormallyEtale.of_isSeparable _ _
  obtain ⟨D3, hD3⟩ := ThickTowers.exists_derivation_extend_of_formallyEtale (R := L) (S := E0) (T := algClosureInCompletion K) (M := algClosureInCompletion K)
    ((Algebra.linearMap E0 (algClosureInCompletion K)).compDer D2)
  let θ : Derivation k (algClosureInCompletion K) (algClosureInCompletion K) := Derivation.mk'
    { toFun := fun a => D3 a
      map_add' := fun a b => map_add D3 a b
      map_smul' := fun c a => by
        have hc : (c • a : algClosureInCompletion K) = (algebraMap k L c) • a := Subtype.ext (by
          simp only [Algebra.smul_def]; rfl)
        simp only [RingHom.id_apply]
        rw [hc, D3.map_smul]
        exact Subtype.ext (by simp only [Algebra.smul_def]; rfl) }
    (fun a b => D3.leibniz a b)
  refine ⟨θ, fun a => ?_, fun l => ?_⟩
  · have ha : (a : Ω) ∈ algClosureInCompletion K := S.towerTopField_le_Ka_of_dFree hstd hB a.2
    simp only [derivationToFun, dif_pos ha]
    have : (⟨(a : Ω), ha⟩ : algClosureInCompletion K) = algebraMap L (algClosureInCompletion K) a := rfl
    show ((D3 ⟨(a : Ω), ha⟩ : algClosureInCompletion K) : Ω) = 0
    rw [this, D3.map_algebraMap]; rfl
  · have hl : S.denseBlock l ∈ E0 := IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
    have ha : S.denseBlock l ∈ algClosureInCompletion K := le_relAlgClosure K (hstd.z_mem l)
    simp only [derivationToFun, dif_pos ha]
    have : (⟨S.denseBlock l, ha⟩ : algClosureInCompletion K) = algebraMap E0 (algClosureInCompletion K) ⟨S.denseBlock l, hl⟩ := rfl
    show ((D3 ⟨S.denseBlock l, ha⟩ : algClosureInCompletion K) : Ω) = _
    have h3 := congrArg (fun d : Derivation L E0 (algClosureInCompletion K) => d ⟨S.denseBlock l, hl⟩) hD3
    simp only [Derivation.compAlgebraMap_apply] at h3
    rw [this, h3]
    show ((algebraMap E0 (algClosureInCompletion K) (D2 ⟨S.denseBlock l, hl⟩) : algClosureInCompletion K) : Ω) = _
    rw [hD2z l hl]
    split_ifs <;> rfl

end DenseBlockData

noncomputable section
variable {F : MonomialFrame K}

section

variable (S : DenseBlockData F)

def _root_.Foliation.CodimOne.CurvesInputs.derivationRestrictLJ (hle : S.towerTopField ≤ algClosureInCompletion K) (x : Derivation k (algClosureInCompletion K) Ω) : Derivation k S.towerTopField Ω :=
  Derivation.mk'
    { toFun := fun a => x ⟨a, hle a.2⟩
      map_add' := fun a b => by
        have : (⟨((a + b : S.towerTopField) : Ω), hle (a + b).2⟩ : algClosureInCompletion K) = ⟨a, hle a.2⟩ + ⟨b, hle b.2⟩ := rfl
        rw [this, map_add]
      map_smul' := fun c a => by
        have : (⟨((c • a : S.towerTopField) : Ω), hle (c • a).2⟩ : algClosureInCompletion K) = c • ⟨a, hle a.2⟩ := rfl
        rw [this, x.map_smul]; rfl }
    (fun a b => by
      have : (⟨((a * b : S.towerTopField) : Ω), hle (a * b).2⟩ : algClosureInCompletion K) = ⟨a, hle a.2⟩ * ⟨b, hle b.2⟩ := rfl
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [this, Derivation.leibniz]
      simp [Algebra.smul_def, smul_eq_mul])

theorem _root_.Foliation.CodimOne.CurvesInputs.derivationRestrictLJ_apply (hle : S.towerTopField ≤ algClosureInCompletion K) (x : Derivation k (algClosureInCompletion K) Ω) (a : S.towerTopField) :
    CodimOne.CurvesInputs.derivationRestrictLJ S hle x a = x ⟨a, hle a.2⟩ := rfl

theorem _root_.Foliation.CodimOne.CurvesInputs.eq_of_mem_boundedDerivations_of_eqOn_towerTopField (hstd : Statement.IsStandardDenseData S) (hC15 : MaxThickTowerDerivationStructure K F) {θ θ' : Derivation k Ω Ω}
    (hθ : θ ∈ boundedDerivations k Ω) (hθ' : θ' ∈ boundedDerivations k Ω) (h : ∀ a : S.towerTopField, θ a = θ' a) : θ = θ' := by
  obtain ⟨θ0, -, hu⟩ := (hC15.2.2.1 S.tower hstd.maxThick).1 (θ'.compAlgebraMap S.towerTopField)
  have e1 := hu θ ⟨hθ, fun a => by rw [h a]; rfl⟩
  have e2 := hu θ' ⟨hθ', fun a => rfl⟩
  rw [e1, e2]

theorem _root_.Foliation.CodimOne.CurvesInputs.derivationRestrictKa_injective_on_boundedDerivations_and_isCompl_Wz (hstd : Statement.IsStandardDenseData S) (hC15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) :
    (∀ θ ∈ boundedDerivations k Ω, derivationRestrictKa K θ = 0 → θ = 0) ∧ IsCompl (boundedDerivationsRestricted K) S.relativeDerivations := by
  have hle := DenseBlockData.towerTopField_le_Ka_of_dFree S hstd hB
  have hkill : ∀ θ ∈ boundedDerivations k Ω, (∀ a : S.towerTopField, θ a = 0) → θ = 0 := fun θ hθ h =>
    CodimOne.CurvesInputs.eq_of_mem_boundedDerivations_of_eqOn_towerTopField S hstd hC15 hθ (zero_mem _) (fun a => by rw [h a]; rfl)
  refine ⟨fun θ hθ h0 => hkill θ hθ (fun a => ?_), ?_⟩
  · have := congrArg (fun x : Derivation k (algClosureInCompletion K) Ω => x ⟨a, hle a.2⟩) h0
    simpa using this
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro x ⟨θ, hθ, rfl⟩ hW
    have : θ = 0 := hkill θ hθ (fun a => by simpa using hW ⟨a, hle a.2⟩ a.2)
    rw [this, map_zero]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    obtain ⟨θ, hθ, -⟩ := (hC15.2.2.1 S.tower hstd.maxThick).1 (CodimOne.CurvesInputs.derivationRestrictLJ S hle x)
    rw [Submodule.mem_sup]
    refine ⟨derivationRestrictKa K θ, ⟨θ, hθ.1, rfl⟩, x - derivationRestrictKa K θ, fun a ha => ?_, by abel⟩
    have := hθ.2 ⟨a, ha⟩
    rw [CodimOne.CurvesInputs.derivationRestrictLJ_apply] at this
    simp only [Derivation.sub_apply, derivationRestrictKa_apply]
    rw [this, sub_self]

theorem _root_.Foliation.CodimOne.CurvesInputs.baseWithTower_le_towerTopField_of_dFree' (hstd : Statement.IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) : S.baseWithTower ≤ S.towerTopField := by
  have hL0 : frameFieldAlgClosure F ≤ S.towerTopField := (hB.2.2.2.1 S.tower hstd.maxThick.1 0 S.tower.numBlocks (Nat.zero_le _)).1
  have hfr := hstd.std.2
  unfold DenseBlockData.baseWithTower
  rw [IntermediateField.adjoin_le_iff]
  rintro w ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨p, rfl⟩)
  · apply hL0
    rw [← hfr.valuePow_valueCoord i]
    refine hB.1 _ (Submodule.subset_span ⟨F.valueCoord i, ⟨hfr.valueCoord_mem i, hfr.valueCoord_ne_zero i⟩, rfl⟩)
  · apply hL0; apply hB.2.1
    refine mem_algebraicClosure_iff.mpr ?_
    exact isAlgebraic_algebraMap (R := IntermediateField.adjoin k (Set.range F.residueCoord)) (A := Ω)
      ⟨F.residueCoord j, IntermediateField.subset_adjoin k _ ⟨j, rfl⟩⟩
  · obtain ⟨j, t⟩ := p
    have h1 : S.tower.stageField F (j.val + 1) ≤ S.towerTopField :=
      (hB.2.2.2.1 S.tower hstd.maxThick.1 (j.val + 1) S.tower.numBlocks j.isLt).1
    apply h1
    have h2 : S.tower.stageField F (j.val + 1) = relAlgClosureAdjoin (S.tower.stageField F j) (Set.range (S.tower.generator j)) := by
      show (if h : j.val < S.tower.numBlocks then relAlgClosureAdjoin (S.tower.stageField F j) (Set.range (S.tower.generator ⟨j.val, h⟩)) else _) = _
      rw [dif_pos j.isLt]
    rw [h2]
    refine mem_algebraicClosure_iff.mpr ?_
    exact isAlgebraic_algebraMap (R := IntermediateField.adjoin k ((S.tower.stageField F j : Set Ω) ∪ Set.range (S.tower.generator j)))
      (A := Ω) ⟨S.tower.elemAt ⟨j, t⟩, IntermediateField.subset_adjoin k _ (Or.inr ⟨t, rfl⟩)⟩

theorem _root_.Foliation.CodimOne.CurvesInputs.isAlgebraic_adjoin_towerTopField_z (hstd : Statement.IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) (a : algClosureInCompletion K) :
    IsAlgebraic (IntermediateField.adjoin k ((S.towerTopField : Set Ω) ∪ Set.range S.denseBlock)) (a : Ω) := by
  set E := IntermediateField.adjoin k ((S.towerTopField : Set Ω) ∪ Set.range S.denseBlock)
  have hK : K ≤ (algebraicClosure E Ω).restrictScalars k := by
    intro x hx
    have h1 : IsAlgebraic ((IntermediateField.adjoin S.baseWithTower (Set.range S.denseBlock)).restrictScalars k) x :=
      hstd.z_span x hx
    rw [IntermediateField.restrictScalars_adjoin] at h1
    have h2 : IntermediateField.adjoin k ((S.baseWithTower : Set Ω) ∪ Set.range S.denseBlock) ≤ E := by
      rw [IntermediateField.adjoin_le_iff]
      rintro w (hw | hw)
      · exact IntermediateField.subset_adjoin k _ (Or.inl (CodimOne.CurvesInputs.baseWithTower_le_towerTopField_of_dFree' S hstd hB hw))
      · exact IntermediateField.subset_adjoin k _ (Or.inr hw)
    exact mem_algebraicClosure_iff.mpr (isAlgebraic_of_le_intermediateField h2 h1)
  have h3 : IsAlgebraic (algebraicClosure E Ω) (a : Ω) := isAlgebraic_of_le_intermediateField hK (isAlgebraic_Ka a)
  exact IsAlgebraic.restrictScalars E h3

def _root_.Foliation.CodimOne.CurvesInputs.zInKa (hstd : Statement.IsStandardDenseData S) (l : Fin S.trdeg) : algClosureInCompletion K := ⟨S.denseBlock l, intermediateField_le_Ka (hstd.z_mem l)⟩

theorem _root_.Foliation.CodimOne.CurvesInputs.dz_spec_of_partialDenseExists (hdz : S.PartialDenseExists) (q : Fin S.trdeg) :
    (∀ a : S.towerTopField, derivationToFun (S.partialDense q) a = 0) ∧ ∀ l, derivationToFun (S.partialDense q) (S.denseBlock l) = if l = q then 1 else 0 := by
  unfold DenseBlockData.partialDense; rw [dif_pos (hdz q)]; exact (hdz q).choose_spec

theorem _root_.Foliation.CodimOne.CurvesInputs.partialDenseDerivation_apply (q : Fin S.trdeg) (a : algClosureInCompletion K) : S.partialDenseDerivation q a = ((S.partialDense q a : algClosureInCompletion K) : Ω) := rfl

theorem _root_.Foliation.CodimOne.CurvesInputs.derivationToFun_eq_coe_apply (θ : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (a : algClosureInCompletion K) : derivationToFun θ a = ((θ a : algClosureInCompletion K) : Ω) := by
  unfold derivationToFun; rw [dif_pos a.2]

theorem _root_.Foliation.CodimOne.CurvesInputs.partialDenseDerivation_eq_zero_of_mem_towerTopField (hdz : S.PartialDenseExists) (q : Fin S.trdeg) (a : algClosureInCompletion K) (ha : (a : Ω) ∈ S.towerTopField) : S.partialDenseDerivation q a = 0 := by
  have := (CodimOne.CurvesInputs.dz_spec_of_partialDenseExists S hdz q).1 ⟨a, ha⟩
  rwa [show ((⟨(a : Ω), ha⟩ : S.towerTopField) : Ω) = ((a : algClosureInCompletion K) : Ω) from rfl, CodimOne.CurvesInputs.derivationToFun_eq_coe_apply] at this

theorem _root_.Foliation.CodimOne.CurvesInputs.partialDenseDerivation_zInKa (hstd : Statement.IsStandardDenseData S) (hdz : S.PartialDenseExists) (q l : Fin S.trdeg) :
    S.partialDenseDerivation q (CodimOne.CurvesInputs.zInKa S hstd l) = if l = q then 1 else 0 := by
  have := (CodimOne.CurvesInputs.dz_spec_of_partialDenseExists S hdz q).2 l
  rwa [show S.denseBlock l = ((CodimOne.CurvesInputs.zInKa S hstd l : algClosureInCompletion K) : Ω) from rfl, CodimOne.CurvesInputs.derivationToFun_eq_coe_apply] at this

theorem _root_.Foliation.CodimOne.CurvesInputs.partialDenseDerivation_mem_Wz (hdz : S.PartialDenseExists) (q : Fin S.trdeg) : S.partialDenseDerivation q ∈ S.relativeDerivations := fun a ha => CodimOne.CurvesInputs.partialDenseDerivation_eq_zero_of_mem_towerTopField S hdz q a ha

theorem _root_.Foliation.CodimOne.CurvesInputs.derivation_finsetSum_apply {ι : Type*} (s : Finset ι) (f : ι → Derivation k (algClosureInCompletion K) Ω) (a : algClosureInCompletion K) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

theorem _root_.Foliation.CodimOne.CurvesInputs.eq_zero_of_mem_Wz_of_z_eq_zero (hstd : Statement.IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) (δ : Derivation k (algClosureInCompletion K) Ω)
    (h1 : δ ∈ S.relativeDerivations) (h2 : ∀ l, δ (CodimOne.CurvesInputs.zInKa S hstd l) = 0) : δ = 0 := by
  ext a
  refine eq_zero_of_isAlgebraic_constantsKa hstd.std δ a (isAlgebraic_of_le_intermediateField ?_ (CodimOne.CurvesInputs.isAlgebraic_adjoin_towerTopField_z S hstd hB a))
  rw [IntermediateField.adjoin_le_iff]
  rintro w (hw | ⟨l, rfl⟩)
  · exact mem_constantsKa δ (a := ⟨w, DenseBlockData.towerTopField_le_Ka_of_dFree S hstd hB hw⟩) (h1 _ hw)
  · exact mem_constantsKa δ (h2 l)

theorem _root_.Foliation.CodimOne.CurvesInputs.eq_sum_partialDenseDerivation_of_mem_Wz (hstd : Statement.IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) (hdz : S.PartialDenseExists) (θ : Derivation k (algClosureInCompletion K) Ω)
    (hθ : θ ∈ S.relativeDerivations) : θ = ∑ q, θ (CodimOne.CurvesInputs.zInKa S hstd q) • S.partialDenseDerivation q := by
  rw [← sub_eq_zero]
  refine CodimOne.CurvesInputs.eq_zero_of_mem_Wz_of_z_eq_zero S hstd hB _ (sub_mem hθ (Submodule.sum_mem _ fun q _ =>
    Submodule.smul_mem _ _ (CodimOne.CurvesInputs.partialDenseDerivation_mem_Wz S hdz q))) (fun l => ?_)
  rw [Derivation.sub_apply, CodimOne.CurvesInputs.derivation_finsetSum_apply]
  simp [CodimOne.CurvesInputs.partialDenseDerivation_zInKa S hstd hdz, mul_ite]

def _root_.Foliation.CodimOne.CurvesInputs.dzBasis (hstd : Statement.IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) (hdz : S.PartialDenseExists) : Module.Basis (Fin S.trdeg) Ω S.relativeDerivations :=
  Module.Basis.mk (v := fun q => (⟨S.partialDenseDerivation q, CodimOne.CurvesInputs.partialDenseDerivation_mem_Wz S hdz q⟩ : S.relativeDerivations))
    (by
      rw [Fintype.linearIndependent_iff]
      intro g hg l
      have := congrArg (fun x : S.relativeDerivations => (x : Derivation k (algClosureInCompletion K) Ω) (CodimOne.CurvesInputs.zInKa S hstd l)) hg
      simp only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero] at this
      rw [CodimOne.CurvesInputs.derivation_finsetSum_apply] at this
      simpa [CodimOne.CurvesInputs.partialDenseDerivation_zInKa S hstd hdz, mul_ite] using this)
    (by
      rintro ⟨θ, hθ⟩ -
      have h := CodimOne.CurvesInputs.eq_sum_partialDenseDerivation_of_mem_Wz S hstd hB hdz θ hθ
      have : (⟨θ, hθ⟩ : S.relativeDerivations) = ∑ q, θ (CodimOne.CurvesInputs.zInKa S hstd q) • (⟨S.partialDenseDerivation q, CodimOne.CurvesInputs.partialDenseDerivation_mem_Wz S hdz q⟩ : S.relativeDerivations) := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        simp only [Submodule.coe_smul]
        exact h
      rw [this]
      exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩))

theorem _root_.Foliation.CodimOne.CurvesInputs.dzBasis_apply (hstd : Statement.IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) (hdz : S.PartialDenseExists) (q : Fin S.trdeg) :
    ((CodimOne.CurvesInputs.dzBasis S hstd hB hdz q : S.relativeDerivations) : Derivation k (algClosureInCompletion K) Ω) = S.partialDenseDerivation q := by
  simp [CodimOne.CurvesInputs.dzBasis]

def _root_.Foliation.CodimOne.CurvesInputs.restrictToWz : normalSubmodule K →ₗ[Ω] Module.Dual Ω S.relativeDerivations := (S.relativeDerivations.subtype.dualMap).domRestrict (normalSubmodule K)

theorem _root_.Foliation.CodimOne.CurvesInputs.restrictToWz_apply (ω : normalSubmodule K) : CodimOne.CurvesInputs.restrictToWz S ω = S.restrictToRelative ω := rfl

theorem _root_.Foliation.CodimOne.CurvesInputs.restrictToWz_bijective (hc : IsCompl (boundedDerivationsRestricted K) S.relativeDerivations) : Function.Bijective (CodimOne.CurvesInputs.restrictToWz S) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨ω, hω⟩ h0
    ext1
    apply LinearMap.ext
    intro x
    have hx : x ∈ boundedDerivationsRestricted K ⊔ S.relativeDerivations := by rw [hc.sup_eq_top]; trivial
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
    have e1 : ω u = 0 := (Submodule.mem_dualAnnihilator ω).mp hω u hu
    have e2 : ω w = 0 := by
      have := congrArg (fun f : Module.Dual Ω S.relativeDerivations => f ⟨w, hw⟩) h0
      simpa [CodimOne.CurvesInputs.restrictToWz_apply, DenseBlockData.restrictToRelative] using this
    simp [map_add, e1, e2]
  · intro lam
    let P := Submodule.projectionOnto S.relativeDerivations (boundedDerivationsRestricted K) hc.symm
    refine ⟨⟨lam ∘ₗ P, (Submodule.mem_dualAnnihilator _).mpr fun u hu => ?_⟩, ?_⟩
    · simp [P, Submodule.projectionOnto_apply_right hc.symm ⟨u, hu⟩]
    · apply LinearMap.ext
      intro w
      simp [CodimOne.CurvesInputs.restrictToWz_apply, DenseBlockData.restrictToRelative, P, Submodule.projectionOnto_apply_left hc.symm w]

end

end

end Foliation.Curves.Local.NormalModule

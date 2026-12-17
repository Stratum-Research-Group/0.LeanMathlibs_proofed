import Foliation.Curves.Local.NormalModule.ConnectionOnNormalModuleDefs
import Foliation.Curves.Local.ThickTowers.DerivationsOnAlgebraicExtensions

universe u
namespace Foliation.Curves.Local.NormalModule
open Derivations

section SF
variable {Ω : Type u} [Field Ω]

theorem isAlgebraic_of_le_subfield {F1 F2 : Subfield Ω} (h : F1 ≤ F2) {x : Ω} (hx : IsAlgebraic F1 x) :
    IsAlgebraic F2 x := by
  let : Algebra F1 F2 := (Subfield.inclusion h).toAlgebra
  have : IsScalarTower F1 F2 Ω := .of_algebraMap_eq fun _ => rfl
  exact hx.tower_top F2

theorem isAlgebraic_trans_of_le_subfield {F1 F2 : Subfield Ω} (h : F1 ≤ F2) (hF2 : ∀ y ∈ F2, IsAlgebraic F1 y)
    {x : Ω} (hx : IsAlgebraic F2 x) : IsAlgebraic F1 x := by
  let : Algebra F1 F2 := (Subfield.inclusion h).toAlgebra
  have : IsScalarTower F1 F2 Ω := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic F1 F2 := ⟨fun y => by
    have h1 := hF2 y y.2
    exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom F1 F2 Ω)
      (algebraMap F2 Ω).injective).1 h1⟩
  exact hx.restrictScalars F1

theorem isAlgebraic_trans_subfield {F1 F2 : Subfield Ω} (hF2 : ∀ y ∈ F2, IsAlgebraic F1 y)
    {x : Ω} (hx : IsAlgebraic F2 x) : IsAlgebraic F1 x := by
  have hle : F1 ⊔ F2 ≤ (algebraicClosure F1 Ω).toSubfield := by
    refine sup_le (fun y hy => ?_) (fun y hy => ?_)
    · exact (mem_algebraicClosure_iff).2 (isAlgebraic_algebraMap (⟨y, hy⟩ : F1))
    · exact (mem_algebraicClosure_iff).2 (hF2 y hy)
  refine isAlgebraic_trans_of_le_subfield (le_sup_left : F1 ≤ F1 ⊔ F2) (fun y hy => ?_)
    (isAlgebraic_of_le_subfield (le_sup_right : F2 ≤ F1 ⊔ F2) hx)
  exact (mem_algebraicClosure_iff).1 (hle hy)

end SF

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

theorem isAlgebraic_iff_toSubfield (E : IntermediateField k Ω) (x : Ω) :
    IsAlgebraic E x ↔ IsAlgebraic E.toSubfield x := Iff.rfl

theorem mem_relAlgClosure_iff (E : IntermediateField k Ω) (x : Ω) :
    x ∈ relAlgClosure E ↔ IsAlgebraic E x := by
  unfold relAlgClosure
  rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]

theorem le_relAlgClosure_self (E : IntermediateField k Ω) : E ≤ relAlgClosure E := fun x hx =>
  (mem_relAlgClosure_iff E x).2 (isAlgebraic_algebraMap (⟨x, hx⟩ : E))

theorem relAlgClosure_mono {E E' : IntermediateField k Ω} (h : E ≤ E') : relAlgClosure E ≤ relAlgClosure E' := fun x hx =>
  (mem_relAlgClosure_iff E' x).2 ((isAlgebraic_iff_toSubfield _ _).2 (isAlgebraic_of_le_subfield (F1 := E.toSubfield)
    (F2 := E'.toSubfield) h ((isAlgebraic_iff_toSubfield _ _).1 ((mem_relAlgClosure_iff E x).1 hx))))

theorem relAlgClosure_le {E A : IntermediateField k Ω} (h : E ≤ A) (hA : ∀ x, IsAlgebraic A x → x ∈ A) :
    relAlgClosure E ≤ A := fun x hx =>
  hA x ((isAlgebraic_iff_toSubfield _ _).2 (isAlgebraic_of_le_subfield (F1 := E.toSubfield) (F2 := A.toSubfield) h
    ((isAlgebraic_iff_toSubfield _ _).1 ((mem_relAlgClosure_iff E x).1 hx))))

theorem relAlgClosure_closed (E : IntermediateField k Ω) (x : Ω) (hx : IsAlgebraic (relAlgClosure E) x) :
    x ∈ relAlgClosure E :=
  (mem_relAlgClosure_iff E x).2 ((isAlgebraic_iff_toSubfield _ _).2 (isAlgebraic_trans_subfield (F1 := E.toSubfield)
    (F2 := (relAlgClosure E).toSubfield) (fun y hy => (mem_relAlgClosure_iff E y).1 hy) hx))

theorem relAlgClosure_idem (E : IntermediateField k Ω) : relAlgClosure (relAlgClosure E) = relAlgClosure E :=
  le_antisymm (relAlgClosure_le le_rfl (relAlgClosure_closed E)) (le_relAlgClosure_self _)

theorem exists_tower_L_eq_relAlgClosure (F : MonomialFrame K) (T : BlockTower Ω) (j : ℕ) :
    ∃ E : IntermediateField k Ω, T.stageField F j = relAlgClosure E := by
  induction j with
  | zero => exact ⟨frameField F, rfl⟩
  | succ j ih =>
    simp only [BlockTower.stageField]
    split_ifs with h
    · exact ⟨_, rfl⟩
    · exact ih

theorem relAlgClosure_tower_L (F : MonomialFrame K) (T : BlockTower Ω) (j : ℕ) : relAlgClosure (T.stageField F j) = T.stageField F j := by
  obtain ⟨E, hE⟩ := exists_tower_L_eq_relAlgClosure F T j
  rw [hE, relAlgClosure_idem]

theorem mem_tower_L_of_isAlgebraic (F : MonomialFrame K) (T : BlockTower Ω) (j : ℕ) (x : Ω)
    (hx : IsAlgebraic (T.stageField F j) x) : x ∈ T.stageField F j := by
  have := (mem_relAlgClosure_iff (T.stageField F j) x).2 hx
  rwa [relAlgClosure_tower_L] at this

namespace DenseBlockData
variable {F : MonomialFrame K} (S : DenseBlockData F)

theorem x_mem_frameFieldAlgClosure (hstd : S.IsStandard) (hB : TowerFieldsBasicFacts K F) (i : Fin F.valueRank) : F.valueCoord i ∈ frameFieldAlgClosure F := by
  have hf := hstd.standard.2
  rw [← hf.valuePow_valueCoord i]
  exact hB.1 _ (Submodule.subset_span ⟨F.valueCoord i, ⟨hf.valueCoord_mem i, hf.valueCoord_ne_zero i⟩, rfl⟩)

theorem t_mem_frameFieldAlgClosure (hB : TowerFieldsBasicFacts K F) (j : Fin F.residueTrdeg) : F.residueCoord j ∈ frameFieldAlgClosure F :=
  hB.2.1 (le_relAlgClosure_self _ (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩))

theorem L_le_towerTopField (hstd : S.IsStandard) (hB : TowerFieldsBasicFacts K F) (j : ℕ) (hj : j ≤ S.tower.numBlocks) :
    S.tower.stageField F j ≤ S.towerTopField :=
  (hB.2.2.2.1 S.tower hstd.tower_maxThick.1 j S.tower.numBlocks hj).1

theorem frameFieldAlgClosure_le_towerTopField (hstd : S.IsStandard) (hB : TowerFieldsBasicFacts K F) : frameFieldAlgClosure F ≤ S.towerTopField :=
  S.L_le_towerTopField hstd hB 0 (Nat.zero_le _)

theorem towerTopField_le_Ka' (hstd : S.IsStandard) (hB : TowerFieldsBasicFacts K F) : S.towerTopField ≤ algClosureInCompletion K :=
  (hB.2.2.2.1 S.tower hstd.tower_maxThick.1 S.tower.numBlocks S.tower.numBlocks le_rfl).2

theorem yy_mem_L (p : S.tower.Index) : S.tower.elemAt p ∈ S.tower.stageField F (p.1.val + 1) := by
  simp only [BlockTower.stageField, dif_pos p.1.isLt]
  exact le_relAlgClosure_self _ (IntermediateField.subset_adjoin _ _ (Or.inr ⟨p.2, rfl⟩))

theorem yy_mem_towerTopField (hstd : S.IsStandard) (hB : TowerFieldsBasicFacts K F) (p : S.tower.Index) : S.tower.elemAt p ∈ S.towerTopField :=
  S.L_le_towerTopField hstd hB _ p.1.isLt (S.yy_mem_L p)

theorem baseWithTower_le_towerTopField' (hstd : S.IsStandard) (hB : TowerFieldsBasicFacts K F) : S.baseWithTower ≤ S.towerTopField := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro y ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨p, rfl⟩)
  · exact S.frameFieldAlgClosure_le_towerTopField hstd hB (S.x_mem_frameFieldAlgClosure hstd hB i)
  · exact S.frameFieldAlgClosure_le_towerTopField hstd hB (t_mem_frameFieldAlgClosure hB j)
  · exact S.yy_mem_towerTopField hstd hB p

theorem baseWithTower_le_K (hstd : S.IsStandard) : S.baseWithTower ≤ K := by
  have hf := hstd.standard.2
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro y ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨p, rfl⟩)
  · exact hf.valueCoord_mem i
  · exact hf.residueCoord_mem j
  · exact hstd.tower_mem_field p

theorem L_le_relAlgClosure_baseWithTower' (j : ℕ) : S.tower.stageField F j ≤ relAlgClosure S.baseWithTower := by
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
      · exact le_relAlgClosure_self _ (IntermediateField.subset_adjoin _ _ (Or.inr ⟨⟨⟨j, h⟩, t⟩, rfl⟩))
    · exact ih

theorem towerTopField_eq_relAlgClosure_baseWithTower (hstd : S.IsStandard) (hB : TowerFieldsBasicFacts K F) : S.towerTopField = relAlgClosure S.baseWithTower :=
  le_antisymm (S.L_le_relAlgClosure_baseWithTower' _)
    (relAlgClosure_le (S.baseWithTower_le_towerTopField' hstd hB) (mem_tower_L_of_isAlgebraic F S.tower S.tower.numBlocks))

theorem isTowerTopGaloisStable_of_isStandard (hstd : S.IsStandard) (hB : TowerFieldsBasicFacts K F) : S.IsTowerTopGaloisStable := by
  intro σ hσ a ha
  have hLJ := S.towerTopField_eq_relAlgClosure_baseWithTower hstd hB
  rw [hLJ] at ha ⊢
  obtain ⟨p, hp0, hpa⟩ := (mem_relAlgClosure_iff _ _).1 ha
  refine (mem_relAlgClosure_iff _ _).2 ⟨p, hp0, ?_⟩
  have hK1Ka : S.baseWithTower ≤ algClosureInCompletion K := (S.baseWithTower_le_K hstd).trans (le_relAlgClosure_self K)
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
    have hcK : ((φ c : algClosureInCompletion K) : Ω) ∈ K := (S.baseWithTower_le_K hstd) c.2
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

theorem partialDenseExists_of_isStandard (hstd : S.IsStandard) (hB : TowerFieldsBasicFacts K F) : S.PartialDenseExists := by
  intro q
  have hk : CharZero k := hstd.standard.1.1
  have hΩ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  set L := S.towerTopField with hLdef
  have hK1L := S.baseWithTower_le_towerTopField' hstd hB
  let iKL : Algebra S.baseWithTower L := (IntermediateField.inclusion hK1L).toRingHom.toAlgebra
  have : IsScalarTower S.baseWithTower L Ω := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic S.baseWithTower L := ⟨fun y => by
    have h1 : IsAlgebraic S.baseWithTower (y : Ω) := by
      have hy : (y : Ω) ∈ relAlgClosure S.baseWithTower := (S.towerTopField_eq_relAlgClosure_baseWithTower hstd hB) ▸ y.2
      exact (mem_relAlgClosure_iff _ _).1 hy
    exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom S.baseWithTower L Ω)
      (algebraMap L Ω).injective).1 h1⟩
  have hzL : AlgebraicIndependent L S.denseBlock := AlgebraicIndependent.extendScalars L hstd.denseBlock_algebraicIndependent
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
    · exact S.towerTopField_le_Ka' hstd hB c.2
    · exact le_relAlgClosure_self K (hstd.denseBlock_mem_field l)
  let fE : E0 →+* algClosureInCompletion K :=
    { toFun := fun x => ⟨x, hE0Ka x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let fL : L →+* algClosureInCompletion K :=
    { toFun := fun x => ⟨x, S.towerTopField_le_Ka' hstd hB x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let iE : Algebra E0 (algClosureInCompletion K) := fE.toAlgebra
  let iL : Algebra L (algClosureInCompletion K) := fL.toAlgebra
  have : IsScalarTower L E0 (algClosureInCompletion K) := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower E0 (algClosureInCompletion K) Ω := .of_algebraMap_eq fun _ => rfl
  have hzspan : ∀ y ∈ K, IsAlgebraic E0.toSubfield y := by
    intro y hy
    have h1 := hstd.isAlgebraic_adjoin_denseBlock y hy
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
  · have ha : (a : Ω) ∈ algClosureInCompletion K := S.towerTopField_le_Ka' hstd hB a.2
    simp only [derivationToFun, dif_pos ha]
    have : (⟨(a : Ω), ha⟩ : algClosureInCompletion K) = algebraMap L (algClosureInCompletion K) a := rfl
    show ((D3 ⟨(a : Ω), ha⟩ : algClosureInCompletion K) : Ω) = 0
    rw [this, D3.map_algebraMap]; rfl
  · have hl : S.denseBlock l ∈ E0 := IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
    have ha : S.denseBlock l ∈ algClosureInCompletion K := le_relAlgClosure_self K (hstd.denseBlock_mem_field l)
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

end Foliation.Curves.Local.NormalModule

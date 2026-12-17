import Foliation.Curves.Local.NormalModule.ConnectionMatrixOnDz
import Foliation.AllRanks.Local.DenseDecomposition.DenseBlockStatementsAnyDerivation

universe u

namespace Foliation.AllRanks.Local.DenseDecomposition

open Curves.Local.NormalModule DenseBlockData Foliation.Statement

open Curves.Local.Derivations

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

section

variable (S : DenseBlockData F)

theorem towerTopField_le_Ka_of_towerFieldsBasicFacts (hstd : IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) : S.towerTopField ≤ algClosureInCompletion K :=
  ((hB.2.2.2.1 S.tower hstd.maxThick.1 S.tower.numBlocks S.tower.numBlocks le_rfl).2)

end

section DataSec

variable (S : DenseBlockData F)

end DataSec

end

end Foliation.AllRanks.Local.DenseDecomposition

namespace Foliation.AllRanks.Local.DenseDecomposition

open Curves.Local.NormalModule DenseBlockData Foliation.Statement
open Curves.Local.Derivations

section SF
variable {Ω : Type u} [Field Ω]

end SF

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

section DataSec
variable {F : MonomialFrame K} (S : DenseBlockData F)

theorem frame_x_mem_frameFieldAlgClosure (hstd : IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) (i : Fin F.valueRank) : F.valueCoord i ∈ frameFieldAlgClosure F := by
  have hf := hstd.std.2
  rw [← hf.valuePow_valueCoord i]
  exact hB.1 _ (Submodule.subset_span ⟨F.valueCoord i, ⟨hf.valueCoord_mem i, hf.valueCoord_ne_zero i⟩, rfl⟩)

theorem towerField_le_towerTopField (hstd : IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) (j : ℕ) (hj : j ≤ S.tower.numBlocks) :
    S.tower.stageField F j ≤ S.towerTopField :=
  (hB.2.2.2.1 S.tower hstd.maxThick.1 j S.tower.numBlocks hj).1

theorem frameFieldAlgClosure_le_towerTopField_of_dfree (hstd : IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) : frameFieldAlgClosure F ≤ S.towerTopField :=
  towerField_le_towerTopField S hstd hB 0 (Nat.zero_le _)

theorem towerTopField_le_Ka_of_dfree_basic (hstd : IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) : S.towerTopField ≤ algClosureInCompletion K :=
  (hB.2.2.2.1 S.tower hstd.maxThick.1 S.tower.numBlocks S.tower.numBlocks le_rfl).2

theorem towerElement_mem_towerTopField (hstd : IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) (p : S.tower.Index) : S.tower.elemAt p ∈ S.towerTopField :=
  towerField_le_towerTopField S hstd hB _ p.1.isLt (S.yy_mem_L p)

theorem baseWithTower_le_towerTopField_of_dfree (hstd : IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) : S.baseWithTower ≤ S.towerTopField := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro y ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨p, rfl⟩)
  · exact frameFieldAlgClosure_le_towerTopField_of_dfree S hstd hB (frame_x_mem_frameFieldAlgClosure S hstd hB i)
  · exact frameFieldAlgClosure_le_towerTopField_of_dfree S hstd hB (t_mem_frameFieldAlgClosure hB j)
  · exact towerElement_mem_towerTopField S hstd hB p

theorem towerTopField_eq_relAlgClosure_baseWithTower (hstd : IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) : S.towerTopField = relAlgClosure S.baseWithTower :=
  le_antisymm (S.L_le_relAlgClosure_baseWithTower' _)
    (relAlgClosure_le (baseWithTower_le_towerTopField_of_dfree S hstd hB) (mem_tower_L_of_isAlgebraic F S.tower S.tower.numBlocks))

end DataSec

section DataSec
variable {F : MonomialFrame K} (S : DenseBlockData F)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in

theorem partialDenseExists_of_dfree (hstd : IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) : S.PartialDenseExists := by
  intro q
  have hk : CharZero k := hstd.std.1.1
  have hΩ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  set L := S.towerTopField with hLdef
  have hK1L := baseWithTower_le_towerTopField_of_dfree S hstd hB
  let iKL : Algebra S.baseWithTower L := (IntermediateField.inclusion hK1L).toRingHom.toAlgebra
  have : IsScalarTower S.baseWithTower L Ω := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic S.baseWithTower L := ⟨fun y => by
    have h1 : IsAlgebraic S.baseWithTower (y : Ω) := by
      have hy : (y : Ω) ∈ relAlgClosure S.baseWithTower := (towerTopField_eq_relAlgClosure_baseWithTower S hstd hB) ▸ y.2
      exact (Curves.Local.NormalModule.mem_relAlgClosure_iff _ _).1 hy
    exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom S.baseWithTower L Ω)
      (algebraMap L Ω).injective).1 h1⟩
  have hzL : AlgebraicIndependent L S.denseBlock := AlgebraicIndependent.extendScalars L hstd.z_indep
  let E0 : IntermediateField L Ω := IntermediateField.adjoin L (Set.range S.denseBlock)
  let e := hzL.aevalEquivField
  have : Algebra.FormallyEtale (MvPolynomial (Fin S.trdeg) L) (FractionRing (MvPolynomial (Fin S.trdeg) L)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (MvPolynomial (Fin S.trdeg) L))
  let D0 : Derivation L (MvPolynomial (Fin S.trdeg) L) (FractionRing (MvPolynomial (Fin S.trdeg) L)) :=
    (Algebra.linearMap (MvPolynomial (Fin S.trdeg) L) (FractionRing (MvPolynomial (Fin S.trdeg) L))).compDer (MvPolynomial.pderiv q)
  obtain ⟨D1, hD1⟩ := Curves.Local.ThickTowers.exists_derivation_extend_of_formallyEtale (R := L) (S := (MvPolynomial (Fin S.trdeg) L)) (T := FractionRing (MvPolynomial (Fin S.trdeg) L))
    (M := FractionRing (MvPolynomial (Fin S.trdeg) L)) D0
  let D2 : Derivation L E0 E0 := (Curves.Local.ThickTowers.exists_derivation_transport_algEquiv e D1).choose
  have hD2 : ∀ a, D2 (e a) = e (D1 a) := (Curves.Local.ThickTowers.exists_derivation_transport_algEquiv e D1).choose_spec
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
    · exact towerTopField_le_Ka_of_dfree_basic S hstd hB c.2
    · exact Curves.Local.NormalModule.le_relAlgClosure K (hstd.z_mem l)
  let fE : E0 →+* algClosureInCompletion K :=
    { toFun := fun x => ⟨x, hE0Ka x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let fL : L →+* algClosureInCompletion K :=
    { toFun := fun x => ⟨x, towerTopField_le_Ka_of_dfree_basic S hstd hB x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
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
      exact (Curves.Local.NormalModule.mem_relAlgClosure_iff K _).1 a.2
    exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom E0 (algClosureInCompletion K) Ω)
      (algebraMap (algClosureInCompletion K) Ω).injective).1 h1⟩
  have : CharZero E0 := (algebraMap E0 Ω).charZero
  have : Algebra.IsSeparable E0 (algClosureInCompletion K) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale E0 (algClosureInCompletion K) := Algebra.FormallyEtale.of_isSeparable _ _
  obtain ⟨D3, hD3⟩ := Curves.Local.ThickTowers.exists_derivation_extend_of_formallyEtale (R := L) (S := E0) (T := algClosureInCompletion K) (M := algClosureInCompletion K)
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
  · have ha : (a : Ω) ∈ algClosureInCompletion K := towerTopField_le_Ka_of_dfree_basic S hstd hB a.2
    simp only [derivationToFun, dif_pos ha]
    have : (⟨(a : Ω), ha⟩ : algClosureInCompletion K) = algebraMap L (algClosureInCompletion K) a := rfl
    show ((D3 ⟨(a : Ω), ha⟩ : algClosureInCompletion K) : Ω) = 0
    rw [this, D3.map_algebraMap]; rfl
  · have hl : S.denseBlock l ∈ E0 := IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
    have ha : S.denseBlock l ∈ algClosureInCompletion K := Curves.Local.NormalModule.le_relAlgClosure K (hstd.z_mem l)
    simp only [derivationToFun, dif_pos ha]
    have : (⟨S.denseBlock l, ha⟩ : algClosureInCompletion K) = algebraMap E0 (algClosureInCompletion K) ⟨S.denseBlock l, hl⟩ := rfl
    show ((D3 ⟨S.denseBlock l, ha⟩ : algClosureInCompletion K) : Ω) = _
    have h3 := congrArg (fun d : Derivation L E0 (algClosureInCompletion K) => d ⟨S.denseBlock l, hl⟩) hD3
    simp only [Derivation.compAlgebraMap_apply] at h3
    rw [this, h3]
    show ((algebraMap E0 (algClosureInCompletion K) (D2 ⟨S.denseBlock l, hl⟩) : algClosureInCompletion K) : Ω) = _
    rw [hD2z l hl]
    split_ifs <;> rfl

end DataSec

end Foliation.AllRanks.Local.DenseDecomposition

namespace Foliation.AllRanks.Local.DenseDecomposition

open Curves.Local.NormalModule DenseBlockData Foliation.Statement

open Curves.Local.Derivations

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

section

variable (S : DenseBlockData F)

theorem eq_of_mem_boundedDerivations_of_agree_towerTopField (hstd : IsStandardDenseData S) (hC15 : MaxThickTowerDerivationStructure K F) {θ θ' : Derivation k Ω Ω}
    (hθ : θ ∈ boundedDerivations k Ω) (hθ' : θ' ∈ boundedDerivations k Ω) (h : ∀ a : S.towerTopField, θ a = θ' a) : θ = θ' := by
  obtain ⟨θ0, -, hu⟩ := (hC15.2.2.1 S.tower hstd.maxThick).1 (θ'.compAlgebraMap S.towerTopField)
  have e1 := hu θ ⟨hθ, fun a => by rw [h a]; rfl⟩
  have e2 := hu θ' ⟨hθ', fun a => rfl⟩
  rw [e1, e2]

theorem derivationRestrictKa_injective_on_boundedDerivations_and_isCompl_Wz (hstd : IsStandardDenseData S) (hC15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) :
    (∀ θ ∈ boundedDerivations k Ω, derivationRestrictKa K θ = 0 → θ = 0) ∧ IsCompl (boundedDerivationsRestricted K) S.relativeDerivations := by
  have hle := towerTopField_le_Ka_of_towerFieldsBasicFacts S hstd hB
  have hkill : ∀ θ ∈ boundedDerivations k Ω, (∀ a : S.towerTopField, θ a = 0) → θ = 0 := fun θ hθ h =>
    eq_of_mem_boundedDerivations_of_agree_towerTopField S hstd hC15 hθ (zero_mem _) (fun a => by rw [h a]; rfl)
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
    obtain ⟨θ, hθ, -⟩ := (hC15.2.2.1 S.tower hstd.maxThick).1 (restrictToLJ S hle x)
    rw [Submodule.mem_sup]
    refine ⟨derivationRestrictKa K θ, ⟨θ, hθ.1, rfl⟩, x - derivationRestrictKa K θ, fun a ha => ?_, by abel⟩
    have := hθ.2 ⟨a, ha⟩
    rw [restrictToLJ_apply] at this
    simp only [Derivation.sub_apply, derivationRestrictKa_apply]
    rw [this, sub_self]

theorem baseWithTower_le_towerTopField_of_basic (hstd : IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) : S.baseWithTower ≤ S.towerTopField := by
  have hL0 : frameFieldAlgClosure F ≤ S.towerTopField := (hB.2.2.2.1 S.tower hstd.maxThick.1 0 S.tower.numBlocks (Nat.zero_le _)).1
  have hfr := hstd.std.2
  unfold baseWithTower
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

theorem isAlgebraic_Ka_over_towerTopField_z (hstd : IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) (a : algClosureInCompletion K) :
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
      · exact IntermediateField.subset_adjoin k _ (Or.inl (baseWithTower_le_towerTopField_of_basic S hstd hB hw))
      · exact IntermediateField.subset_adjoin k _ (Or.inr hw)
    exact mem_algebraicClosure_iff.mpr (isAlgebraic_of_le_intermediateField h2 h1)
  have h3 : IsAlgebraic (algebraicClosure E Ω) (a : Ω) := isAlgebraic_of_le_intermediateField hK (isAlgebraic_Ka a)
  exact IsAlgebraic.restrictScalars E h3

def blockVariableInKa (hstd : IsStandardDenseData S) (l : Fin S.trdeg) : algClosureInCompletion K := ⟨S.denseBlock l, intermediateField_le_Ka (hstd.z_mem l)⟩

theorem partialDenseDerivation_blockVariableInKa (hstd : IsStandardDenseData S) (hdz : S.PartialDenseExists) (q l : Fin S.trdeg) :
    S.partialDenseDerivation q (blockVariableInKa S hstd l) = if l = q then 1 else 0 := by
  have := (dz_spec S hdz q).2 l
  rwa [show S.denseBlock l = ((blockVariableInKa S hstd l : algClosureInCompletion K) : Ω) from rfl, derivationToFun_coe_Ka] at this

theorem eq_zero_of_mem_Wz_of_kills_z (hstd : IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) (δ : Derivation k (algClosureInCompletion K) Ω)
    (h1 : δ ∈ S.relativeDerivations) (h2 : ∀ l, δ (blockVariableInKa S hstd l) = 0) : δ = 0 := by
  ext a
  refine eq_zero_of_isAlgebraic_constantsKa hstd.std δ a (isAlgebraic_of_le_intermediateField ?_ (isAlgebraic_Ka_over_towerTopField_z S hstd hB a))
  rw [IntermediateField.adjoin_le_iff]
  rintro w (hw | ⟨l, rfl⟩)
  · exact mem_constantsKa δ (a := ⟨w, towerTopField_le_Ka_of_towerFieldsBasicFacts S hstd hB hw⟩) (h1 _ hw)
  · exact mem_constantsKa δ (h2 l)

theorem eq_sum_partialDenseDerivation_of_mem_Wz (hstd : IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) (hdz : S.PartialDenseExists) (θ : Derivation k (algClosureInCompletion K) Ω)
    (hθ : θ ∈ S.relativeDerivations) : θ = ∑ q, θ (blockVariableInKa S hstd q) • S.partialDenseDerivation q := by
  rw [← sub_eq_zero]
  refine eq_zero_of_mem_Wz_of_kills_z S hstd hB _ (sub_mem hθ (Submodule.sum_mem _ fun q _ =>
    Submodule.smul_mem _ _ (partialDenseDerivation_mem_Wz S hdz q))) (fun l => ?_)
  rw [Derivation.sub_apply, sum_derivation_apply_Ka]
  simp [partialDenseDerivation_blockVariableInKa S hstd hdz, mul_ite]

end

section DataSec

variable (S : DenseBlockData F)

end DataSec

end

end Foliation.AllRanks.Local.DenseDecomposition

namespace Foliation.AllRanks.Local.DenseDecomposition

open Curves.Local.NormalModule DenseBlockData Foliation.Statement

open Curves.Local.Derivations

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

section

variable (S : DenseBlockData F)

theorem extendedBasisDerivation_mem_boundedDerivations_and_eq_on_towerTopField (hstd : IsStandardDenseData S) (hC15 : MaxThickTowerDerivationStructure K F) (e : S.FlatCoordIndex) :
    S.extendedBasisDerivation e ∈ boundedDerivations k Ω ∧ ∀ a : S.towerTopField, S.extendedBasisDerivation e a = ((S.basisDerivation e a : S.towerTopField) : Ω) := by
  obtain ⟨θ, hθ, -⟩ := (hC15.2.2.1 S.tower hstd.maxThick).1 ((Algebra.linearMap S.towerTopField Ω).compDer (S.basisDerivation e))
  have hex : ∃ θ : Derivation k Ω Ω, θ ∈ boundedDerivations k Ω ∧ ∀ a : S.towerTopField, θ a = ((S.basisDerivation e a : S.towerTopField) : Ω) :=
    ⟨θ, hθ.1, fun a => hθ.2 a⟩
  unfold extendedBasisDerivation; rw [dif_pos hex]; exact hex.choose_spec

theorem theta_isBasisDerivation (hstd : IsStandardDenseData S) (hC10 : ChartDerivationLatticeBasis K F) (e : S.FlatCoordIndex) : S.flatChart.IsBasisDerivation e (S.basisDerivation e) := by
  have h := (hC10 S.tower hstd.maxThick.1 S.flatChart hstd.Rf_isChart).1 e
  unfold basisDerivation TowerChart.basisDerivation; rw [dif_pos h.exists]; exact h.exists.choose_spec

theorem frameCoord_mem_towerTopField (hstd : IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) (e : S.FlatCoordIndex) : S.flatChart.coord e ∈ S.towerTopField := by
  have hfr := hstd.std.2
  have hL0 : frameFieldAlgClosure F ≤ S.towerTopField := (hB.2.2.2.1 S.tower hstd.maxThick.1 0 S.tower.numBlocks (Nat.zero_le _)).1
  rcases e with i | j | p
  · exact hL0 (hB.1 _ (hstd.Rf_isChart.isBaseChart.exponent_mem i))
  · exact hL0 (t_mem_frameFieldAlgClosure hB j)
  · exact (hB.2.2.2.2 S.tower hstd.maxThick.1 S.flatChart hstd.Rf_isChart p).2.2

theorem frameCoord_ne_zero (hstd : IsStandardDenseData S) (i : Fin F.valueRank) : S.flatChart.coord (.inl i) ≠ 0 :=
  hstd.std.2.valuePow_ne_zero _ (hstd.Rf_isChart.isBaseChart.exponent_mem i)

def frameCoordInKa (hstd : IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) (e : S.FlatCoordIndex) : algClosureInCompletion K :=
  ⟨S.flatChart.coord e, towerTopField_le_Ka_of_towerFieldsBasicFacts S hstd hB (frameCoord_mem_towerTopField S hstd hB e)⟩

theorem dualCoordForm_extendedBasisDerivation_eq_ite (hstd : IsStandardDenseData S) (hC15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) (hC10 : ChartDerivationLatticeBasis K F)
    (e e' : S.FlatCoordIndex) : dualCoordForm S e (derivationRestrictKa K (S.extendedBasisDerivation e')) = if e = e' then 1 else 0 := by
  unfold dualCoordForm
  rw [LinearMap.smul_apply, show S.flatChart.coord e = ((frameCoordInKa S hstd hB e : algClosureInCompletion K) : Ω) from rfl, evalAt_apply,
    derivationRestrictKa_apply, show ((frameCoordInKa S hstd hB e : algClosureInCompletion K) : Ω) = ((⟨S.flatChart.coord e, frameCoord_mem_towerTopField S hstd hB e⟩ : S.towerTopField) : Ω)
      from rfl, (extendedBasisDerivation_mem_boundedDerivations_and_eq_on_towerTopField S hstd hC15 e').2,
    theta_isBasisDerivation S hstd hC10 e' e _ rfl, smul_eq_mul]
  by_cases h : e = e'
  · subst h
    rcases e with i | j | p
    · simp [frameCoord_ne_zero S hstd i]
    · simp
    · simp
  · rw [if_neg (Ne.symm h), if_neg h, mul_zero]

theorem mem_normalSubmodule_of_kills_extendedBasisDerivation (hstd : IsStandardDenseData S) (hC15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) (hC10 : ChartDerivationLatticeBasis K F)
    (ω : DerivationDual k (algClosureInCompletion K) Ω) (hω : ∀ e, ω (derivationRestrictKa K (S.extendedBasisDerivation e)) = 0) : ω ∈ normalSubmodule K := by
  obtain ⟨hfin, hrank⟩ := hC15.2.2.2.1 S.tower hstd.maxThick
  let v : S.FlatCoordIndex → boundedDerivations k Ω := fun e => ⟨S.extendedBasisDerivation e, (extendedBasisDerivation_mem_boundedDerivations_and_eq_on_towerTopField S hstd hC15 e).1⟩
  have hli : LinearIndependent Ω v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg e0
    have h1 := congrArg (fun x : boundedDerivations k Ω => pairRestrict (dualCoordForm S e0) (x : Derivation k Ω Ω)) hg
    simp only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero, map_sum, map_smul,
      map_zero, v] at h1
    simpa [pairRestrict_apply, dualCoordForm_extendedBasisDerivation_eq_ite S hstd hC15 hB hC10, smul_eq_mul, mul_ite] using h1
  have hcard : Fintype.card S.FlatCoordIndex = Module.finrank Ω (boundedDerivations k Ω) := by
    rw [hrank]; simp [FlatCoordIndex, Fintype.card_sum, BlockTower.numElems]; ring
  unfold normalSubmodule
  rw [Submodule.mem_dualAnnihilator]
  rintro x ⟨θ, hθ, rfl⟩
  rcases isEmpty_or_nonempty S.FlatCoordIndex with hI | hI
  · have h0 : Module.finrank Ω (boundedDerivations k Ω) = 0 := by rw [← hcard]; exact Fintype.card_eq_zero
    have hbot : boundedDerivations k Ω = ⊥ := Submodule.finrank_eq_zero.mp h0
    have hθ0 : θ = 0 := by
      have : θ ∈ (⊥ : Submodule Ω (Derivation k Ω Ω)) := hbot ▸ hθ
      exact (Submodule.mem_bot Ω).mp this
    rw [hθ0, map_zero, map_zero]
  let b := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hsum := b.sum_repr ⟨θ, hθ⟩
  have h2 := congrArg (fun y : boundedDerivations k Ω => pairRestrict ω (y : Derivation k Ω Ω)) hsum
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul] at h2
  rw [← pairRestrict_apply, ← h2]
  refine Finset.sum_eq_zero fun e _ => ?_
  simp [b, coe_basisOfLinearIndependentOfCardEqFinrank, v, pairRestrict_apply, hω e]

theorem nn_mem_normalSubmodule (hstd : IsStandardDenseData S) (hC15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) (hC10 : ChartDerivationLatticeBasis K F)
    (l : Fin S.trdeg) : normalDz S l ∈ normalSubmodule K := by
  refine mem_normalSubmodule_of_kills_extendedBasisDerivation S hstd hC15 hB hC10 _ fun e' => ?_
  unfold normalDz
  rw [LinearMap.sub_apply, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, dualCoordForm_extendedBasisDerivation_eq_ite S hstd hC15 hB hC10, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [show S.denseBlock l = ((blockVariableInKa S hstd l : algClosureInCompletion K) : Ω) from rfl, evalAt_apply, derivationRestrictKa_apply, sub_self]

def frameCoefficientInKa (hstd : IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) (e : S.FlatCoordIndex) : algClosureInCompletion K :=
  if e.isLeft then S.derivation (frameCoordInKa S hstd hB e) * (frameCoordInKa S hstd hB e)⁻¹ else S.derivation (frameCoordInKa S hstd hB e)

theorem frameCoefficientInKa_coe (hstd : IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) (e : S.FlatCoordIndex) : ((frameCoefficientInKa S hstd hB e : algClosureInCompletion K) : Ω) = S.coeff e := by
  rcases e with i | j | p
  · simp only [frameCoefficientInKa, Sum.isLeft_inl, if_true]
    show ((S.derivation (frameCoordInKa S hstd hB (.inl i)) : algClosureInCompletion K) : Ω) * ((frameCoordInKa S hstd hB (.inl i) : algClosureInCompletion K) : Ω)⁻¹ =
      S.derivationFn (S.flatChart.monomial i) / S.flatChart.monomial i
    rw [← Df_coe_Ka, div_eq_mul_inv]; rfl
  · simp only [frameCoefficientInKa, Sum.isLeft_inr, Bool.false_eq_true, if_false]
    rw [← Df_coe_Ka]; rfl
  · simp only [frameCoefficientInKa, Sum.isLeft_inr, Bool.false_eq_true, if_false]
    rw [← Df_coe_Ka]; rfl

theorem lieDeriv_dualCoordForm_eq_evalAt_f (hstd : IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) (hext : ExtendsDerivation S.derivation S.extendedDerivation) (e : S.FlatCoordIndex) :
    lieDeriv hext (dualCoordForm S e) = differentialOf K (S.coeff e) := by
  rw [← frameCoefficientInKa_coe S hstd hB e, evalAt_coe_eq_dform]
  unfold dualCoordForm
  rw [show S.flatChart.coord e = ((frameCoordInKa S hstd hB e : algClosureInCompletion K) : Ω) from rfl, evalAt_coe_eq_dform]
  rcases e with i | j | p
  · simp only [Sum.isLeft_inl, if_true]
    ext θ
    simp only [lieDeriv_apply, LinearMap.smul_apply, dform_apply, derivationBracket_apply, smul_eq_mul, frameCoefficientInKa,
      Sum.isLeft_inl, if_true]
    set c := frameCoordInKa S hstd hB (.inl i) with hcdef
    have hc0' : (c : Ω) ≠ 0 := frameCoord_ne_zero S hstd i
    have hDc : S.extendedDerivation (c : Ω) = ((S.derivation c : algClosureInCompletion K) : Ω) := hext c
    rw [Derivation.leibniz, Derivation.leibniz_inv, Derivation.leibniz θ, Derivation.leibniz_inv θ, hDc]
    simp only [smul_eq_mul, Algebra.smul_def, IntermediateField.algebraMap_apply]
    push_cast
    field_simp
    ring
  · simp only [Sum.isLeft_inr, Bool.false_eq_true, if_false, one_smul, frameCoefficientInKa]
    exact lieDeriv_dform hext _
  · simp only [Sum.isLeft_inr, Bool.false_eq_true, if_false, one_smul, frameCoefficientInKa]
    exact lieDeriv_dform hext _

theorem restrictToRelative_dualCoordForm_eq_zero (hstd : IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) (e : S.FlatCoordIndex) : S.restrictToRelative (dualCoordForm S e) = 0 := by
  apply LinearMap.ext
  rintro ⟨θ, hθ⟩
  show dualCoordForm S e θ = 0
  unfold dualCoordForm
  rw [LinearMap.smul_apply, show S.flatChart.coord e = ((frameCoordInKa S hstd hB e : algClosureInCompletion K) : Ω) from rfl, evalAt_apply,
    hθ _ (frameCoord_mem_towerTopField S hstd hB e), smul_zero]

theorem restrictToRelative_evalAt_eq_sum_relativeDifferentialDense (hstd : IsStandardDenseData S) (hB : TowerFieldsBasicFacts K F) (hdz : S.PartialDenseExists) (a : algClosureInCompletion K) :
    S.restrictToRelative (differentialOf K (a : Ω)) = ∑ q, S.partialDenseFn q a • S.relativeDifferentialDense q := by
  apply LinearMap.ext
  rintro ⟨θ, hθ⟩
  show differentialOf K (a : Ω) θ = _
  rw [evalAt_apply, LinearMap.sum_apply]
  conv_lhs => rw [eq_sum_partialDenseDerivation_of_mem_Wz S hstd hB hdz θ hθ]
  rw [sum_derivation_apply_Ka]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [LinearMap.smul_apply, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, partialDenseDerivation_apply]
  have h1 : S.relativeDifferentialDense q ⟨θ, hθ⟩ = θ (blockVariableInKa S hstd q) := by
    show differentialOf K (S.denseBlock q) θ = _
    rw [show S.denseBlock q = ((blockVariableInKa S hstd q : algClosureInCompletion K) : Ω) from rfl, evalAt_apply]
  have h2 : S.partialDenseFn q (a : Ω) = ((S.partialDense q a : algClosureInCompletion K) : Ω) := derivationToFun_coe_Ka _ a
  rw [h1, h2, mul_comm]

end

section DataSec

variable (S : DenseBlockData F)

theorem normalConnectionMatrixFormula_of_interface (hC15 : MaxThickTowerDerivationStructure K F) (hB : TowerFieldsBasicFacts K F) (hC10 : ChartDerivationLatticeBasis K F) : NormalConnectionMatrixFormula S := by
  intro hstd _ hext l
  have hdz := partialDenseExists_of_dfree S hstd hB
  have hc := (derivationRestrictKa_injective_on_boundedDerivations_and_isCompl_Wz S hstd hC15 hB).2
  have hnn := nn_mem_normalSubmodule S hstd hC15 hB hC10 l
  have hres : S.restrictToRelative (normalDz S l) = S.relativeDifferentialDense l := by
    unfold normalDz
    rw [restrictToRelative_eq_dualMap, map_sub, map_sum]
    simp [map_smul, ← restrictToRelative_eq_dualMap, restrictToRelative_dualCoordForm_eq_zero S hstd hB, relativeDifferentialDense]
  unfold normalConnection
  rw [← hres, liftToNormal_restrictToRelative S hc _ hnn]
  unfold normalDz
  change S.restrictToRelative (lieDerivHom hext (differentialOf K (S.denseBlock l) - ∑ e, S.extendedBasisDerivation e (S.denseBlock l) • dualCoordForm S e)) = _
  rw [map_sub, map_sum]
  simp only [show ∀ x, lieDerivHom hext x = lieDeriv hext x from fun _ => rfl, lieDeriv_smul, lieDeriv_dualCoordForm_eq_evalAt_f S hstd hB hext]
  rw [show S.denseBlock l = ((blockVariableInKa S hstd l : algClosureInCompletion K) : Ω) from rfl, evalAt_coe_eq_dform, lieDeriv_dform, ← evalAt_coe_eq_dform]
  rw [restrictToRelative_eq_dualMap, map_sub, map_sum]
  simp only [map_add, map_smul, ← restrictToRelative_eq_dualMap, restrictToRelative_dualCoordForm_eq_zero S hstd hB, smul_zero, zero_add]
  rw [restrictToRelative_evalAt_eq_sum_relativeDifferentialDense S hstd hB hdz]
  simp only [← frameCoefficientInKa_coe S hstd hB, restrictToRelative_evalAt_eq_sum_relativeDifferentialDense S hstd hB hdz, Finset.smul_sum, smul_smul]
  unfold connectionEntry
  simp only [sub_smul, Finset.sum_sub_distrib, Finset.sum_smul]
  congr 1
  · refine Finset.sum_congr rfl fun q _ => ?_
    congr 2
    show _ = S.derivationFn (S.denseBlock l)
    exact (Df_coe_Ka S (blockVariableInKa S hstd l)).symm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun q _ => ?_
    rw [frameCoefficientInKa_coe]; rfl

end DataSec

end

end Foliation.AllRanks.Local.DenseDecomposition

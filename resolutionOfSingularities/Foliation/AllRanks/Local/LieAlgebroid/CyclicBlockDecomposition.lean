import Foliation.AllRanks.Local.LieAlgebroid.LiftedBoundaryCompletion
import Foliation.Algebra.CyclicVector

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

set_option linter.style.haveILetI false

open Curves.Local.Derivations Splitting

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

noncomputable def classRep {e : ℕ} {ι : Type*} [DecidableEq ι] (cls : Fin e → ι) (l : Fin e) : Fin e :=
  (Finset.univ.filter fun l' => cls l' = cls l).min' ⟨l, by simp⟩

theorem apply_classRep {e : ℕ} {ι : Type*} [DecidableEq ι] (cls : Fin e → ι) (l : Fin e) : cls (classRep cls l) = cls l := by
  have h := Finset.min'_mem (Finset.univ.filter fun l' => cls l' = cls l) ⟨l, by simp⟩
  unfold classRep; simpa using h

theorem classRep_eq_iff {e : ℕ} {ι : Type*} [DecidableEq ι] (cls : Fin e → ι) (l l' : Fin e) :
    classRep cls l = classRep cls l' ↔ cls l = cls l' := by
  constructor
  · intro h; rw [← apply_classRep cls l, h, apply_classRep cls l']
  · intro h; unfold classRep; congr 1; ext x; simp [h]

noncomputable def derivationOfStable (K : IntermediateField k Ω) (Dh : Derivation k Ω Ω) (hDK : ∀ a ∈ K, Dh a ∈ K) :
    Derivation ℤ K K where
  toFun a := ⟨Dh a, hDK a a.2⟩
  map_add' a b := Subtype.ext (by simp)
  map_smul' z a := Subtype.ext (by simp)
  map_one_eq_zero' := Subtype.ext (by simp)
  leibniz' a b := Subtype.ext (by simp [Derivation.leibniz, smul_eq_mul])

theorem sum_dite_eq_sum_subtype {M : Type*} [AddCommMonoid M] {e : ℕ} (p : Fin e → Prop) [DecidablePred p]
    (g : {l // p l} → M) :
    ∑ l, (if h : p l then g ⟨l, h⟩ else 0) = ∑ s : {l // p l}, g s := by
  classical
  rw [← Finset.sum_filter_of_ne (p := p) (fun l _ hne => by by_contra hp; exact hne (dif_neg hp))]
  rw [Finset.sum_subtype (p := p) (Finset.univ.filter p) (fun x => by simp)]
  exact Finset.sum_congr rfl fun s _ => dif_pos s.2

section Blocks

variable (K : IntermediateField k Ω) (Dh : Derivation k Ω Ω) (hDK : ∀ a ∈ K, Dh a ∈ K)
  {e : ℕ} (B : Matrix (Fin e) (Fin e) Ω) (hBK : ∀ l l', B l l' ∈ K) {ι : Type*} [DecidableEq ι] (cls : Fin e → ι)

abbrev BlockMembers (b : ℕ) : Type := {l : Fin e // ((classRep cls l : Fin e) : ℕ) = b}

noncomputable def blockConnection (b : ℕ) : (BlockMembers cls b → K) →+ (BlockMembers cls b → K) where
  toFun w s := derivationOfStable K Dh hDK (w s) + ∑ s', w s' * ⟨B s'.1 s.1, hBK s'.1 s.1⟩
  map_zero' := by funext s; simp
  map_add' v w := by
    funext s
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    abel

theorem blockConnection_smul (b : ℕ) (a : K) (w : BlockMembers cls b → K) :
    blockConnection K Dh hDK B hBK cls b (a • w) = derivationOfStable K Dh hDK a • w + a • blockConnection K Dh hDK B hBK cls b w := by
  funext s
  simp only [blockConnection, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Derivation.leibniz]
  rw [mul_add, Finset.mul_sum]
  simp only [← mul_assoc]
  ring

noncomputable def extendFromBlock (b : ℕ) : (BlockMembers cls b → K) →ₗ[K] (Fin e → K) where
  toFun v l := if h : ((classRep cls l : Fin e) : ℕ) = b then v ⟨l, h⟩ else 0
  map_add' v w := by funext l; by_cases h : ((classRep cls l : Fin e) : ℕ) = b <;> simp [h]
  map_smul' a v := by funext l; by_cases h : ((classRep cls l : Fin e) : ℕ) = b <;> simp [h]

theorem nablaVec_extendFromBlock (hBc : ∀ l l', B l l' ≠ 0 → cls l' = cls l) (b : ℕ) (v : BlockMembers cls b → K) :
    nablaVec Dh B (fun l => (extendFromBlock K cls b v l : Ω)) =
      fun l => (extendFromBlock K cls b (blockConnection K Dh hDK B hBK cls b v) l : Ω) := by
  funext l''
  simp only [nablaVec, Pi.add_apply, Matrix.vecMul, dotProduct, extendFromBlock, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : ((classRep cls l'' : Fin e) : ℕ) = b
  · rw [dif_pos h, dif_pos h]
    simp only [blockConnection, AddMonoidHom.coe_mk, ZeroHom.coe_mk, IntermediateField.coe_add, IntermediateField.coe_sum,
      IntermediateField.coe_mul]
    congr 1
    have : ∀ l, ((if h' : ((classRep cls l : Fin e) : ℕ) = b then v ⟨l, h'⟩ else 0 : K) : Ω) * B l l'' =
        if h' : ((classRep cls l : Fin e) : ℕ) = b then (v ⟨l, h'⟩ : Ω) * B l l'' else 0 := by
      intro l; split_ifs <;> simp
    simp only [this]
    rw [sum_dite_eq_sum_subtype (fun l => ((classRep cls l : Fin e) : ℕ) = b) (fun s => (v s : Ω) * B s.1 l'')]
  · rw [dif_neg h, dif_neg h]
    simp only [ZeroMemClass.coe_zero, map_zero, zero_add]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : ((classRep cls l : Fin e) : ℕ) = b
    · rw [dif_pos hl]
      by_cases hB0 : B l l'' = 0
      · rw [hB0, mul_zero]
      · exfalso; apply h
        have hc := hBc l l'' hB0
        have : classRep cls l'' = classRep cls l := (classRep_eq_iff cls l'' l).2 hc
        rw [this]; exact hl
    · rw [dif_neg hl]; simp

end Blocks

noncomputable def extendFromBlockAmbient (K : IntermediateField k Ω) {e : ℕ} {ι : Type*} [DecidableEq ι] (cls : Fin e → ι) (b : ℕ)
    (v : BlockMembers cls b → K) : Fin e → Ω := fun l => (extendFromBlock K cls b v l : Ω)

theorem extendFromBlockAmbient_sum_smul (K : IntermediateField k Ω) {e : ℕ} {ι : Type*} [DecidableEq ι] (cls : Fin e → ι) (b : ℕ)
    {J : Type*} [Fintype J] (c : J → K) (v : J → BlockMembers cls b → K) :
    extendFromBlockAmbient K cls b (∑ j, c j • v j) = ∑ j, (c j : Ω) • extendFromBlockAmbient K cls b (v j) := by
  funext l
  simp only [extendFromBlockAmbient, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, IntermediateField.coe_sum,
    IntermediateField.coe_mul]

open Classical in

theorem exists_cyclic_blocks_slope_gt [CharZero k] (K : IntermediateField k Ω) (Dh : Derivation k Ω Ω) (hDK : ∀ a ∈ K, Dh a ∈ K)
    (hD0 : ∃ a ∈ K, Dh a ≠ 0) {e : ℕ} (B : Matrix (Fin e) (Fin e) Ω) (hBK : ∀ l l', B l l' ∈ K)
    {ι : Type*} [DecidableEq ι] (cls : Fin e → ι) (hBc : ∀ l l', B l l' ≠ 0 → cls l' = cls l) (φ : EReal)
    (hAbove : ∀ (d : ℕ) (Em : Matrix (Fin d) (Fin e) Ω) (Bs : Matrix (Fin d) (Fin d) Ω), 0 < d →
      LinearIndependent Ω Em → Statement.entrywiseDeriv Dh Em + Em * B = Bs * Em →
      ∀ v α : Fin d → Ω, IsCyclicVectorData Dh Bs v α → φ < cyclicSlope α) :
    ∃ (W : Matrix (Fin e) (Fin e) Ω) (pos blk : Fin e → ℕ) (qlen : ℕ → ℕ) (α : ℕ → ℕ → Ω),
      (∀ i l, W i l ∈ K) ∧ IsUnit W.det ∧ (∀ i l, W i l ≠ 0 → cls l = cls i) ∧
      (∀ l l', blk l = blk l' ↔ cls l = cls l') ∧
      (∀ l, pos l < qlen (blk l)) ∧ (∀ l, ∀ j < qlen (blk l), ∃! l', blk l' = blk l ∧ pos l' = j) ∧
      (∀ l, ∀ j < qlen (blk l), α (blk l) j ∈ K) ∧
      (∀ l l', blk l' = blk l → pos l' = pos l + 1 → nablaVec Dh B (W l) = W l') ∧
      (∀ l, pos l + 1 = qlen (blk l) →
        nablaVec Dh B (W l) + ∑ l', (if blk l' = blk l then α (blk l) (pos l') else 0) • W l' = 0) ∧
      (∀ l, φ < cyclicSlope (fun j : Fin (qlen (blk l)) => α (blk l) j)) := by
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hδ : derivationOfStable K Dh hDK ≠ 0 := by
    obtain ⟨a, ha, hne⟩ := hD0
    intro h; apply hne
    have := congrArg (fun d : Derivation ℤ K K => ((d ⟨a, ha⟩ : K) : Ω)) h
    simpa [derivationOfStable] using this
  have hcyc : ∀ b : ℕ, ∃ (m : BlockMembers cls b → K)
      (bs : Module.Basis (Fin (Module.finrank K (BlockMembers cls b → K))) K (BlockMembers cls b → K)),
      ∀ i, bs i = (blockConnection K Dh hDK B hBK cls b)^[(i : ℕ)] m := fun b =>
    Algebra.cyclicVectorExists K (BlockMembers cls b → K) (derivationOfStable K Dh hDK) (blockConnection K Dh hDK B hBK cls b) hδ
      (blockConnection_smul K Dh hDK B hBK cls b)
  choose m bs hbs using hcyc
  set N := blockConnection K Dh hDK B hBK cls with hN
  set qlen : ℕ → ℕ := fun b => Module.finrank K (BlockMembers cls b → K) with hqlen
  have hcard : ∀ b, Fintype.card (BlockMembers cls b) = qlen b := fun b => by
    simp only [hqlen, Module.finrank_fintype_fun_eq_card]
  set eb : ∀ b, BlockMembers cls b ≃ Fin (qlen b) := fun b => Fintype.equivFinOfCardEq (hcard b) with heb
  set blk : Fin e → ℕ := fun l => ((classRep cls l : Fin e) : ℕ) with hblk
  set pos : Fin e → ℕ := fun l => ((eb (blk l) ⟨l, rfl⟩ : Fin _) : ℕ) with hpos
  set W : Matrix (Fin e) (Fin e) Ω := fun l => extendFromBlockAmbient K cls (blk l) (bs (blk l) (eb (blk l) ⟨l, rfl⟩)) with hW
  set α : ℕ → ℕ → Ω := fun b j => if h : j < qlen b then
    -(((bs b).repr ((N b)^[qlen b] (m b)) ⟨j, h⟩ : K) : Ω) else 0 with hα
  have W_eq : ∀ b (s : BlockMembers cls b), W s.1 = extendFromBlockAmbient K cls b (bs b (eb b s)) := by
    rintro b ⟨l, h⟩; subst h; rfl
  have pos_eq : ∀ b (s : BlockMembers cls b), pos s.1 = (eb b s : ℕ) := by
    rintro b ⟨l, h⟩; subst h; rfl
  have blk_eq : ∀ b (s : BlockMembers cls b), blk s.1 = b := fun b s => s.2
  have hnabW : ∀ b v, nablaVec Dh B (extendFromBlockAmbient K cls b v) = extendFromBlockAmbient K cls b (N b v) := fun b v =>
    nablaVec_extendFromBlock K Dh hDK B hBK cls hBc b v

  have nextJ : ∀ b (s s' : BlockMembers cls b), (eb b s' : ℕ) = (eb b s : ℕ) + 1 → nablaVec Dh B (W s.1) = W s'.1 := by
    intro b s s' h
    rw [W_eq, W_eq, hnabW, hbs, hbs, h]
    congr 1
    exact (Function.iterate_succ_apply' _ _ _).symm

  have lastJ : ∀ b (s : BlockMembers cls b), (eb b s : ℕ) + 1 = qlen b →
      nablaVec Dh B (W s.1) = -∑ j : Fin (qlen b), α b j • W ((eb b).symm j).1 := by
    intro b s h
    rw [W_eq, hnabW, hbs]
    have h1 : N b ((N b)^[(eb b s : ℕ)] (m b)) = (N b)^[qlen b] (m b) := by
      calc N b ((N b)^[(eb b s : ℕ)] (m b)) = (N b)^[(eb b s : ℕ) + 1] (m b) :=
            (Function.iterate_succ_apply' _ _ _).symm
        _ = (N b)^[qlen b] (m b) := by rw [h]
    rw [h1, ← (bs b).sum_repr ((N b)^[qlen b] (m b)), extendFromBlockAmbient_sum_smul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [W_eq, Equiv.apply_symm_apply]
    simp only [hα]
    rw [dif_pos j.2, Fin.eta, neg_smul, neg_neg]

  have hsumI : ∀ l, ∑ l', (if blk l' = blk l then α (blk l) (pos l') else 0) • W l' =
      ∑ j : Fin (qlen (blk l)), α (blk l) j • W ((eb (blk l)).symm j).1 := by
    intro l
    have e1 : ∀ l', (if blk l' = blk l then α (blk l) (pos l') else 0) • W l' =
        if h : blk l' = blk l then α (blk l) (pos l') • W l' else 0 := by
      intro l'; split_ifs <;> simp
    simp only [e1]
    rw [sum_dite_eq_sum_subtype (fun l' => blk l' = blk l) (fun s => α (blk l) (pos s.1) • W s.1)]
    rw [← Equiv.sum_comp (eb (blk l)).symm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pos_eq (blk l) ((eb (blk l)).symm j), Equiv.apply_symm_apply]

  set WK : Fin e → Fin e → K := fun l => extendFromBlock K cls (blk l) (bs (blk l) (eb (blk l) ⟨l, rfl⟩)) with hWK
  have WK_eq : ∀ b (s : BlockMembers cls b), WK s.1 = extendFromBlock K cls b (bs b (eb b s)) := by
    rintro b ⟨l, h⟩; subst h; rfl
  have hspan : Submodule.span K (Set.range WK) = ⊤ := by
    refine eq_top_iff.2 fun v _ => ?_
    rw [pi_eq_sum_univ v]
    refine Submodule.sum_mem _ fun l0 _ => Submodule.smul_mem _ _ ?_
    set b := blk l0
    set s0 : BlockMembers cls b := ⟨l0, rfl⟩
    set v0 : BlockMembers cls b → K := fun s => if s = s0 then 1 else 0
    have hv0 : extendFromBlock K cls b v0 = fun j => if l0 = j then 1 else 0 := by
      funext j
      simp only [extendFromBlock, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases h : ((classRep cls j : Fin e) : ℕ) = b
      · rw [dif_pos h]
        by_cases hj : j = l0
        · subst hj; simp [v0, s0]
        · have : (⟨j, h⟩ : BlockMembers cls b) ≠ s0 := fun h' => hj (congrArg Subtype.val h')
          simp only [v0, this, if_false]
          rw [if_neg (Ne.symm hj)]
      · rw [dif_neg h]
        have hj : l0 ≠ j := fun h' => h (by rw [← h'])
        rw [if_neg hj]
    rw [← hv0, ← (bs b).sum_repr v0, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨((eb b).symm i).1, ?_⟩)
    rw [WK_eq, Equiv.apply_symm_apply]
  have hliK : LinearIndependent K WK :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge (by simp)
  have hdetK : IsUnit (Matrix.of WK).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hliK)
  have hWmap : W = (algebraMap K Ω).mapMatrix (Matrix.of WK) := by
    ext l l''
    rfl
  have hdet : IsUnit W.det := by
    rw [hWmap, ← RingHom.map_det]; exact hdetK.map _
  have hliW : LinearIndependent Ω (fun i => W i) :=
    Matrix.linearIndependent_rows_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hdet)

  refine ⟨W, pos, blk, qlen, α, fun i l => SetLike.coe_mem _, hdet, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro i l h
    have h' : (WK i l : Ω) ≠ 0 := h
    simp only [hWK, extendFromBlock, LinearMap.coe_mk, AddHom.coe_mk] at h'
    by_cases hc : ((classRep cls l : Fin e) : ℕ) = blk i
    · exact (classRep_eq_iff cls l i).1 (Fin.ext hc)
    · rw [dif_neg hc] at h'; exact absurd rfl h'
  · intro l l'
    rw [← classRep_eq_iff cls l l', ← Fin.val_inj]
  · intro l; exact (eb (blk l) ⟨l, rfl⟩).2
  · intro l j hj
    refine ⟨((eb (blk l)).symm ⟨j, hj⟩).1, ⟨blk_eq _ _, ?_⟩, ?_⟩
    · rw [pos_eq, Equiv.apply_symm_apply]
    · rintro l'' ⟨h1, h2⟩
      have : (⟨l'', h1⟩ : BlockMembers cls (blk l)) = (eb (blk l)).symm ⟨j, hj⟩ := by
        apply (eb (blk l)).injective
        rw [Equiv.apply_symm_apply]
        apply Fin.ext
        rw [← pos_eq (blk l) ⟨l'', h1⟩]
        exact h2
      exact congrArg Subtype.val this
  · intro l j hj
    simp only [hα, dif_pos hj]
    exact K.neg_mem (SetLike.coe_mem _)
  · intro l l' h1 h2
    refine nextJ (blk l) ⟨l, rfl⟩ ⟨l', h1⟩ ?_
    rw [← pos_eq (blk l) ⟨l', h1⟩, ← pos_eq (blk l) ⟨l, rfl⟩]; exact h2
  · intro l h
    rw [hsumI, lastJ (blk l) ⟨l, rfl⟩ (by rw [← pos_eq (blk l) ⟨l, rfl⟩]; exact h), neg_add_cancel]
  ·
    intro l
    set b := blk l with hb
    have hq : 0 < qlen b := by
      rw [← hcard b]; exact Fintype.card_pos_iff.2 ⟨⟨l, rfl⟩⟩
    set q := qlen b with hqdef
    set sj : Fin q → BlockMembers cls b := fun i => (eb b).symm i with hsj
    set Em : Matrix (Fin q) (Fin e) Ω := fun i => W (sj i).1 with hEm
    set Bs : Matrix (Fin q) (Fin q) Ω := fun i k' =>
      if (i : ℕ) + 1 < q then (if (k' : ℕ) = (i : ℕ) + 1 then 1 else 0) else -α b k' with hBs
    have hli : LinearIndependent Ω Em :=
      hliW.comp (fun i => (sj i).1) (Subtype.val_injective.comp (eb b).symm.injective)
    have hpos_sj : ∀ i, (eb b (sj i) : ℕ) = i := fun i => by rw [hsj, Equiv.apply_symm_apply]
    have hrow : ∀ i : Fin q, nablaVec Dh B (Em i) = ∑ k', Bs i k' • Em k' := by
      intro i
      by_cases hi : (i : ℕ) + 1 < q
      · rw [nextJ b (sj i) (sj ⟨(i : ℕ) + 1, hi⟩) (by rw [hpos_sj, hpos_sj])]
        simp only [hBs, if_pos hi, ite_smul, one_smul, zero_smul]
        rw [Finset.sum_eq_single (⟨(i : ℕ) + 1, hi⟩ : Fin q)]
        · rw [if_pos rfl]
        · intro k' _ hk'; rw [if_neg]; intro h; exact hk' (Fin.ext h)
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hlast : (eb b (sj i) : ℕ) + 1 = q := by rw [hpos_sj]; have := i.2; omega
        rw [lastJ b (sj i) hlast]
        simp only [hBs, if_neg hi, neg_smul, Finset.sum_neg_distrib]
        rfl
    have hstab : Statement.entrywiseDeriv Dh Em + Em * B = Bs * Em := by
      ext i l''
      have h := congrFun (hrow i) l''
      simpa [nablaVec, Matrix.vecMul, dotProduct, Statement.entrywiseDeriv, Matrix.mul_apply, Finset.sum_apply] using h
    set ei : Fin q → (Fin q → Ω) := fun i => Pi.single i 1 with hei
    have hnab_ei : ∀ i, nablaVec Dh Bs (ei i) = Bs i := by
      intro i; funext k'
      simp only [nablaVec, Pi.add_apply, Matrix.vecMul, dotProduct, hei, Pi.single_apply]
      have h0 : Dh (if k' = i then (1 : Ω) else 0) = 0 := by split_ifs <;> simp
      rw [h0, zero_add]
      simp [ite_mul, Finset.sum_ite_eq']
    have hiter : ∀ (i : ℕ) (hi : i < q), (nablaVec Dh Bs)^[i] (ei ⟨0, hq⟩) = ei ⟨i, hi⟩ := by
      intro i
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        rw [Function.iterate_succ_apply', ih (by omega), hnab_ei]
        funext k'
        simp only [hBs, hei, Pi.single_apply]
        rw [if_pos (show i + 1 < q from hi)]
        by_cases hk : (k' : ℕ) = i + 1
        · rw [if_pos hk, if_pos (Fin.ext hk)]
        · rw [if_neg hk, if_neg (fun h => hk (by rw [h]))]
    have hlastIt : (nablaVec Dh Bs)^[q] (ei ⟨0, hq⟩) = fun k' : Fin q => -α b k' := by
      have e1 : (nablaVec Dh Bs)^[q] (ei ⟨0, hq⟩) = (nablaVec Dh Bs)^[(q - 1) + 1] (ei ⟨0, hq⟩) := by
        rw [Nat.sub_add_cancel hq]
      rw [e1, Function.iterate_succ_apply', hiter (q - 1) (by omega), hnab_ei]
      funext k'
      simp only [hBs]
      rw [if_neg (show ¬ (q - 1 + 1 < q) by omega)]
    have hcyc : IsCyclicVectorData Dh Bs (ei ⟨0, hq⟩) (fun j : Fin q => α b j) := by
      refine ⟨?_, ?_⟩
      · convert (Pi.basisFun Ω (Fin q)).linearIndependent using 1
        funext i
        rw [Pi.basisFun_apply, hiter i i.2]
      · rw [hlastIt]
        funext k'
        rw [Pi.neg_apply, Finset.sum_apply]
        have e2 : ∀ j : Fin q, ((fun j : Fin q => α b j) j • (nablaVec Dh Bs)^[(j : ℕ)] (ei ⟨0, hq⟩)) k' =
            if k' = j then α b j else 0 := by
          intro j
          rw [hiter j j.2]
          simp [hei, Pi.single_apply]
        simp only [e2, Finset.sum_ite_eq]
        simp
    exact hAbove q Em Bs hq hli hstab (ei ⟨0, hq⟩) (fun j => α b j) hcyc

end Foliation.AllRanks.Local.LieAlgebroid

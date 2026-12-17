import Mathlib
import Foliation.AllRanks.Global.Stages.ResolutionInCharts
import Foliation.AllRanks.Global.Stages.EtaleInclusionSubalgebras

noncomputable section

namespace Foliation.AllRanks.Global.Stages.EtaleBaseChange

open TensorProduct Desingularization.LogRegularModels Compat.Torification

universe u

section BC

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

set_option maxHeartbeats 1000000 in
theorem isEtaleInclusion_of_integral_compositum (B N Cg D : Subalgebra k E) (Lf : IntermediateField k E)
    (hBN : B ≤ N) (hBCg : B ≤ Cg) (hEt : IsEtaleInclusion hBCg) (hNLf : ∀ x ∈ N, x ∈ Lf)
    (hNcl : ∀ x ∈ Lf, IsIntegral N x → x ∈ N) (hND : N ≤ D) (hCgD : Cg ≤ D)
    (hDI : ∀ T : Subalgebra k E, N ≤ T → Cg ≤ T → ∀ x ∈ D, IsIntegral T x)
    (hDF : ∀ x ∈ D, x ∈ IntermediateField.adjoin k ((Lf : Set E) ∪ Cg)) : IsEtaleInclusion hND := by
  letI iBCg : Algebra B Cg := (Subalgebra.inclusion hBCg).toRingHom.toAlgebra
  haveI : Algebra.Etale B Cg := hEt
  letI : Algebra B N := (Subalgebra.inclusion hBN).toRingHom.toAlgebra
  haveI : IsScalarTower B N E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower B Cg E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ψ : N ⊗[B] Cg →ₐ[B] E := Algebra.TensorProduct.lift (IsScalarTower.toAlgHom B N E)
    (IsScalarTower.toAlgHom B Cg E) (fun _ _ => Commute.all _ _)
  have hψ : ∀ (b : N) (c : Cg), ψ (b ⊗ₜ c) = (b : E) * (c : E) := fun b c =>
    Algebra.TensorProduct.lift_tmul _ _ _ b c
  letI : Algebra (N ⊗[B] Cg) E := ψ.toRingHom.toAlgebra
  have hψ1 : ∀ b : N, ψ (algebraMap N (N ⊗[B] Cg) b) = (b : E) := fun b => by
    rw [Algebra.TensorProduct.algebraMap_apply, hψ]; simp
  haveI : IsScalarTower N (N ⊗[B] Cg) E := IsScalarTower.of_algebraMap_eq fun b => (hψ1 b).symm
  let iNLf : N →+* Lf :=
    { toFun := fun a => ⟨a.1, hNLf a.1 a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  letI : Algebra N Lf := iNLf.toAlgebra
  haveI : IsScalarTower N Lf E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let j : N →ₐ[N] Lf := Algebra.ofId N Lf
  have hj : Function.Injective j := fun a b h => Subtype.ext (congrArg (fun x : Lf => (x : E)) h)
  have hjint : ∀ c, IsIntegral N (j c) := fun c => isIntegral_algebraMap
  have hLinj : Function.Injective (IsScalarTower.toAlgHom N Lf E) := (algebraMap Lf E).injective
  have hjr : ∀ l : Lf, IsIntegral N l → ∃ c, j c = l := by
    intro l hl
    have h1 : IsIntegral N (l : E) := hl.map (IsScalarTower.toAlgHom N Lf E)
    exact ⟨⟨l.1, hNcl l.1 l.2 h1⟩, rfl⟩
  have hImN : ∀ b ∈ N, b ∈ Set.range ψ := fun b hb => ⟨(⟨b, hb⟩ : N) ⊗ₜ (1 : Cg), by rw [hψ]; simp⟩
  have hImCg : ∀ c ∈ Cg, c ∈ Set.range ψ := fun c hc => ⟨(1 : N) ⊗ₜ (⟨c, hc⟩ : Cg), by rw [hψ]; simp⟩
  let ImK : Subalgebra k E :=
    { carrier := Set.range ψ
      mul_mem' := fun {a b} ha hb => ψ.range.mul_mem ha hb
      add_mem' := fun {a b} ha hb => ψ.range.add_mem ha hb
      algebraMap_mem' := fun c => hImN _ (N.algebraMap_mem c) }
  have hInt : ∀ x ∈ D, IsIntegral (N ⊗[B] Cg) x := fun x hx =>
    isIntegral_trans_of_subalgebra (R := N ⊗[B] Cg) ImK (fun t ht => by
      obtain ⟨u, rfl⟩ := ht; exact isIntegral_algebraMap (x := u))
      (hDI ImK (fun b hb => hImN b hb) (fun c hc => hImCg c hc) x hx)
  have hmuN : ∀ c ∈ Cg, c ∈ (tensorMul N (N ⊗[B] Cg) Lf E).range := fun c hc =>
    (AlgHom.mem_range _).2 ⟨((1 : N) ⊗ₜ (⟨c, hc⟩ : Cg)) ⊗ₜ (1 : Lf), by
      rw [tensorMul_tmul, _root_.map_one, mul_one]; show ψ _ = _; rw [hψ]; simp⟩
  have hmuL : ∀ l : Lf, (l : E) ∈ (tensorMul N (N ⊗[B] Cg) Lf E).range := fun l =>
    (AlgHom.mem_range _).2 ⟨(1 : N ⊗[B] Cg) ⊗ₜ l, by rw [tensorMul_tmul, _root_.map_one, one_mul]; rfl⟩
  have hFmu : ∀ x ∈ D, x ∈ (tensorMul N (N ⊗[B] Cg) Lf E).range := by
    intro x hx
    refine mem_subring_of_mem_adjoin_of_inv_mem (tensorMul N (N ⊗[B] Cg) Lf E).range.toSubring
      (fun c => hmuL ⟨_, Lf.algebraMap_mem c⟩) (fun y hy => inv_mem_range_tensorMul N (N ⊗[B] Cg) Lf E y hy) _ ?_ x
      (hDF x hx)
    rintro y (hy | hy)
    · exact hmuL ⟨y, hy⟩
    · exact hmuN y hy
  have hsig_tmul : ∀ (b : N) (t : N ⊗[B] Cg),
      tensorMulOfEmbedding N (N ⊗[B] Cg) Lf E N j (b ⊗ₜ t) = (b : E) * ψ t := fun b t => by
    rw [tensorMulOfEmbedding_tmul]; rfl
  have hψD : ∀ t : N ⊗[B] Cg, ψ t ∈ D := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simpa using D.zero_mem
    | tmul b c => rw [hψ]; exact D.mul_mem (hND b.2) (hCgD c.2)
    | add x y hx hy => rw [map_add ψ]; exact D.add_mem hx hy
  have hDsig : ∀ x, x ∈ D ↔ ∃ t, (tensorMulOfEmbedding N (N ⊗[B] Cg) Lf E N j).toRingHom t = x := by
    intro x
    constructor
    · intro hx
      exact (AlgHom.mem_range _).1 (mem_range_tensorMulOfEmbedding_of_isIntegral N (N ⊗[B] Cg) Lf E N j hj hjint hjr x
        (hFmu x hx) (hInt x hx))
    · rintro ⟨t, rfl⟩
      induction t using TensorProduct.induction_on with
      | zero => simpa using D.zero_mem
      | tmul b t =>
        show tensorMulOfEmbedding N (N ⊗[B] Cg) Lf E N j (b ⊗ₜ t) ∈ D
        rw [hsig_tmul]
        exact D.mul_mem (hND b.2) (hψD t)
      | add x y hx hy => rw [RingHom.map_add]; exact D.add_mem hx hy
  obtain ⟨f, hf, hf0, hk⟩ := exists_idempotent_ker_tensorMulOfEmbedding N (N ⊗[B] Cg) Lf E N j hj hjint hjr
  refine isEtaleInclusion_of_surjective_idempotent hND (N ⊗[N] (N ⊗[B] Cg)) (tensorMulOfEmbedding N (N ⊗[B] Cg) Lf E N j).toRingHom ?_ hDsig f hf hf0 hk
  intro b
  show tensorMulOfEmbedding N (N ⊗[B] Cg) Lf E N j (algebraMap N (N ⊗[N] (N ⊗[B] Cg)) b) = (b : E)
  rw [Algebra.TensorProduct.algebraMap_apply, hsig_tmul, _root_.map_one, mul_one]
  rfl

end BC

set_option maxHeartbeats 1000000 in
theorem rootChart_isEtaleOverAt_of_isEtaleOverAt (k E : Type u) [Field k] [CharZero k] [Field E] [Algebra k E] (B C : Subalgebra k E)
    (J : Set E) (ph s : E) (e : ℕ) (_hB : IsNormalDomE B) (_hC : IsNormalDomE C) (hJ : ∃ I : Ideal B, J = idealSet I)
    (hph : ph ∈ J) (_hph0 : ph ≠ 0) (_he : 0 < e) (_hs : s ^ e = ph)
    (P : Ideal (rootChart C (spanIn C J) ph s)) (_hP : P.IsPrime)
    (hEt : IsEtaleOverAt B C (idealSet P ∩ (C : Set E))) :
    IsEtaleOverAt (rootChart B J ph s) (rootChart C (spanIn C J) ph s) (idealSet P) := by
  obtain ⟨hBC, g, hgC, hgP, hBCg, hEtBCg⟩ := hEt
  have hgP' : g ∉ idealSet P := fun h => hgP (Set.mem_inter h hgC)
  have r1 : J ⊆ B := by
    obtain ⟨I, rfl⟩ := hJ
    rintro _ ⟨x, _, rfl⟩; exact x.2
  have r2 : J ⊆ spanIn C J := Submodule.subset_span
  have rBLf : ∀ b ∈ B, b ∈ IntermediateField.adjoin k ((B : Set E) ∪ {s}) := fun b hb =>
    IntermediateField.subset_adjoin k _ (Or.inl hb)
  have r3 : Algebra.adjoin k ((B : Set E) ∪ (fun f => f / ph) '' J) ≤
      Algebra.adjoin k ((C : Set E) ∪ (fun f => f / ph) '' spanIn C J) :=
    Algebra.adjoin_mono (Set.union_subset_union hBC (Set.image_mono r2))
  have r4 : Algebra.adjoin k ((B : Set E) ∪ (fun f => f / ph) '' J) ≤
      (IntermediateField.adjoin k ((B : Set E) ∪ {s})).toSubalgebra := by
    rw [Algebra.adjoin_le_iff]
    rintro y (hy | ⟨f, hf, rfl⟩)
    · exact rBLf y hy
    · exact (IntermediateField.adjoin k ((B : Set E) ∪ {s})).div_mem (rBLf f (r1 hf)) (rBLf ph (r1 hph))
  have hLfLC : ∀ x ∈ IntermediateField.adjoin k ((B : Set E) ∪ {s}),
      x ∈ IntermediateField.adjoin k ((C : Set E) ∪ {s}) := fun x hx =>
    IntermediateField.adjoin.mono k _ _ (Set.union_subset_union_left _ hBC) hx
  have r5 : rootChart B J ph s ≤ rootChart C (spanIn C J) ph s := by
    rintro x ⟨hxi, hxL⟩
    refine ⟨?_, hLfLC x hxL⟩
    exact isIntegral_trans_of_subalgebra (R := Algebra.adjoin k ((C : Set E) ∪ (fun f => f / ph) '' spanIn C J)) _
      (fun t ht => isIntegral_algebraMap (x := (⟨t, r3 ht⟩ : Algebra.adjoin k ((C : Set E) ∪ (fun f => f / ph) '' spanIn C J)))) hxi
  have r6 : ∀ t ∈ Algebra.adjoin k ((B : Set E) ∪ (fun f => f / ph) '' J), t ∈ rootChart B J ph s :=
    fun t ht => ⟨isIntegral_algebraMap (x := (⟨t, ht⟩ : Algebra.adjoin k ((B : Set E) ∪ (fun f => f / ph) '' J))), r4 ht⟩
  have rCR : ∀ c ∈ C, c ∈ rootChart C (spanIn C J) ph s := fun c hc =>
    ⟨isIntegral_algebraMap (x := (⟨c, Algebra.subset_adjoin (Or.inl hc)⟩ :
      Algebra.adjoin k ((C : Set E) ∪ (fun f => f / ph) '' spanIn C J))),
     IntermediateField.subset_adjoin k _ (Or.inl hc)⟩
  refine ⟨r5, g, rCR g hgC, hgP', ?_⟩
  have hBN : B ≤ rootChart B J ph s := fun b hb => r6 b (Algebra.subset_adjoin (Or.inl hb))
  have hCgD : awayE C g ≤ awayE (rootChart C (spanIn C J) ph s) g :=
    Algebra.adjoin_mono (Set.union_subset_union_left _ rCR)
  have hND : rootChart B J ph s ≤ awayE (rootChart C (spanIn C J) ph s) g := r5.trans (le_subalgebraAway _ g)
  refine ⟨hND, isEtaleInclusion_of_integral_compositum B (rootChart B J ph s) (awayE C g) (awayE (rootChart C (spanIn C J) ph s) g)
    (IntermediateField.adjoin k ((B : Set E) ∪ {s})) hBN hBCg hEtBCg (fun x hx => hx.2) ?_ hND hCgD ?_ ?_⟩
  ·
    intro x hx hi
    exact ⟨isIntegral_trans_of_subalgebra (R := Algebra.adjoin k ((B : Set E) ∪ (fun f => f / ph) '' J)) (rootChart B J ph s)
      (fun t ht => ht.1) hi, hx⟩
  ·
    intro T hNT hCgT x hx
    have hC0T : Algebra.adjoin k ((C : Set E) ∪ (fun f => f / ph) '' spanIn C J) ≤ T := by
      rw [Algebra.adjoin_le_iff]
      rintro y (hy | ⟨f, hf, rfl⟩)
      · exact hCgT (le_subalgebraAway C g hy)
      · show f / ph ∈ T
        induction hf using Submodule.span_induction with
        | mem x hx => exact hNT (r6 _ (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)))
        | zero => simpa using T.zero_mem
        | add x y _ _ hx hy => rw [add_div]; exact T.add_mem hx hy
        | smul a x _ hx =>
          rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
          exact T.mul_mem (hCgT (le_subalgebraAway C g a.2)) hx
    have hD : awayE (rootChart C (spanIn C J) ph s) g ≤ (integralClosure T E).restrictScalars k := by
      unfold awayE; rw [Algebra.adjoin_le_iff]
      rintro y (hy | hy)
      · exact isIntegral_trans_of_subalgebra (R := T) _ (fun t ht => isIntegral_algebraMap (x := (⟨t, hC0T ht⟩ : T))) hy.1
      · rw [Set.mem_singleton_iff] at hy; rw [hy]
        exact isIntegral_algebraMap (x := (⟨g⁻¹, hCgT (inv_mem_subalgebraAway C g)⟩ : T))
    exact hD hx
  ·
    intro x hx
    have hD : awayE (rootChart C (spanIn C J) ph s) g ≤
        (IntermediateField.adjoin k ((IntermediateField.adjoin k ((B : Set E) ∪ {s}) : Set E) ∪
          (awayE C g : Set E))).toSubalgebra := by
      have hLC : IntermediateField.adjoin k ((C : Set E) ∪ {s}) ≤
          IntermediateField.adjoin k ((IntermediateField.adjoin k ((B : Set E) ∪ {s}) : Set E) ∪
            (awayE C g : Set E)) := by
        rw [IntermediateField.adjoin_le_iff]
        rintro y (hy | hy)
        · exact IntermediateField.subset_adjoin k _ (Or.inr (le_subalgebraAway C g hy))
        · exact IntermediateField.subset_adjoin k _ (Or.inl (IntermediateField.subset_adjoin k _ (Or.inr hy)))
      unfold awayE; rw [Algebra.adjoin_le_iff]
      rintro y (hy | hy)
      · exact hLC hy.2
      · rw [Set.mem_singleton_iff] at hy; rw [hy]
        exact IntermediateField.subset_adjoin k _ (Or.inr (inv_mem_subalgebraAway C g))
    exact hD hx

end Foliation.AllRanks.Global.Stages.EtaleBaseChange

import Foliation.AllRanks.Global.Stages.IdealDescentAutomorphisms
import Foliation.AllRanks.Global.Stages.NormalizationInside

noncomputable section

namespace Foliation.AllRanks.Global.Stages

namespace IdealDescent

open Desingularization.LogRegularModels Compat.Torification

universe u

section Lemmas

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

theorem idealSet_comap_inclusion {A B : Subalgebra k E} (h : A ≤ B) (Q : Ideal B) :
    idealSet (Q.comap (Subalgebra.inclusion h)) = idealSet Q ∩ (A : Set E) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨Subalgebra.inclusion h y, hy, rfl⟩, y.2⟩
  · rintro ⟨⟨y, hy, rfl⟩, hx⟩
    refine ⟨⟨y, hx⟩, ?_, rfl⟩
    show Subalgebra.inclusion h ⟨y, hx⟩ ∈ Q
    have : Subalgebra.inclusion h ⟨(y : E), hx⟩ = y := Subtype.ext rfl
    rw [this]; exact hy

theorem locE_comap_le {C D : Subalgebra k E} (h : C ≤ D) (P : Ideal D) :
    locE C (P.comap (Subalgebra.inclusion h)) ≤ locE D P := by
  show Algebra.adjoin k _ ≤ _
  rw [Algebra.adjoin_le_iff]
  rintro z (hz | ⟨b, hb, rfl⟩)
  · exact le_locE D P (h hz)
  · exact inv_mem_locE D P (Subalgebra.inclusion h b) hb

theorem spanIn_subset_spanIn_of_le {R L : Subalgebra k E} (h : R ≤ L) (S : Set E) : spanIn R S ⊆ spanIn L S := by
  intro x hx
  unfold spanIn at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have e : r • x = (⟨(r : E), h r.2⟩ : L) • x := rfl
    rw [e]; exact Submodule.smul_mem _ _ hx

theorem subset_spanIn (R : Subalgebra k E) (S : Set E) : S ⊆ spanIn R S := fun _ hx => Submodule.subset_span hx

theorem mem_or_mem_idealSet_of_mul_mem {B : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime) {x y : E} (hx : x ∈ B) (hy : y ∈ B)
    (hxy : x * y ∈ idealSet Q) : x ∈ idealSet Q ∨ y ∈ idealSet Q := by
  obtain ⟨z, hz, hze⟩ := hxy
  have : z = ⟨x, hx⟩ * ⟨y, hy⟩ := Subtype.ext hze
  rw [this] at hz
  rcases hQ.mem_or_mem hz with h | h
  · exact Or.inl ⟨_, h, rfl⟩
  · exact Or.inr ⟨_, h, rfl⟩

theorem not_mem_idealSet_of_not_mem_inter {B C : Subalgebra k E} {Q : Ideal B} {P : Set E} (h : idealSet Q ∩ (C : Set E) = P)
    {g : E} (hgC : g ∈ C) (hg : g ∉ P) : g ∉ idealSet Q := fun hq => hg (h ▸ ⟨hq, hgC⟩)

theorem isEtaleOverAt_cancel {A C D : Subalgebra k E} {P : Set E} {Q'' : Ideal D} (hQ'' : Q''.IsPrime)
    (hAC : IsEtaleOverAt A C P) (hAD : IsEtaleOverAt A D (idealSet Q'')) (hCD : C ≤ D) (hP : idealSet Q'' ∩ (C : Set E) = P) :
    IsEtaleOverAt C D (idealSet Q'') := by
  obtain ⟨_, g1, hg1C, hg1P, het1⟩ := hAC
  obtain ⟨_, g3, hg3, hg3Q, het3⟩ := hAD
  have hg1Q : g1 ∉ idealSet Q'' := not_mem_idealSet_of_not_mem_inter hP hg1C hg1P
  have hg10 : g1 ≠ 0 := ne_zero_of_not_mem_idealSet_ideal hg1Q
  have hg30 : g3 ≠ 0 := ne_zero_of_not_mem_idealSet_ideal hg3Q
  have hg1D : g1 ∈ D := hCD hg1C
  have e : awayE D (g3 * g1) = awayE (awayE D g3) g1 := awayE_mul D hg3 hg1D hg30 hg10
  have h1 : IsEtaleOver (awayE D g3) (awayE (awayE D g3) g1) :=
    isEtaleOver_awayE (awayE D g3) g1 (le_awayE D g3 hg1D) hg10
  have h2 : IsEtaleOver A (awayE D (g3 * g1)) := by rw [e]; exact isEtaleOver_trans het3 h1
  have hle : awayE C g1 ≤ awayE D (g3 * g1) := by
    rw [e]
    refine IdealDescent.awayE_le_of_inv_mem ((hCD.trans (le_awayE D g3)).trans (le_awayE _ g1)) ?_
    exact Algebra.subset_adjoin (Or.inr rfl)
  have h3 : IsEtaleOver (awayE C g1) (awayE D (g3 * g1)) := IdealDescent.isEtaleOver_cancel het1 h2 hle
  have h4 : IsEtaleOver C (awayE D (g3 * g1)) := isEtaleOver_trans (isEtaleOver_awayE C g1 hg1C hg10) h3
  refine ⟨hCD, g3 * g1, D.mul_mem hg3 hg1D, ?_, h4⟩
  intro hm
  rcases mem_or_mem_idealSet_of_mul_mem hQ'' hg3 hg1D hm with h | h
  · exact hg3Q h
  · exact hg1Q h

variable {K}

theorem jD_subset (CS : ChartFamily k E) (jA : CS.ι → Set E) (B : Subalgebra k E) : Foliation.AllRanks.Global.Stages.IdealDescent.jD K CS jA B ⊆ B := fun _ hx => hx.1

theorem zero_mem_jD (CS : ChartFamily k E) (jA : CS.ι → Set E) (B : Subalgebra k E) : (0 : E) ∈ Foliation.AllRanks.Global.Stages.IdealDescent.jD K CS jA B :=
  ⟨B.zero_mem, fun _ _ _ _ _ _ _ => Submodule.zero_mem _⟩

theorem add_mem_jD (CS : ChartFamily k E) (jA : CS.ι → Set E) (B : Subalgebra k E) {x y : E} (hx : x ∈ Foliation.AllRanks.Global.Stages.IdealDescent.jD K CS jA B)
    (hy : y ∈ Foliation.AllRanks.Global.Stages.IdealDescent.jD K CS jA B) : x + y ∈ Foliation.AllRanks.Global.Stages.IdealDescent.jD K CS jA B :=
  ⟨B.add_mem hx.1 hy.1, fun Q hQ c σ B'' Q'' w => Submodule.add_mem _ (hx.2 Q hQ c σ B'' Q'' w) (hy.2 Q hQ c σ B'' Q'' w)⟩

theorem mul_mem_jD (CS : ChartFamily k E) (jA : CS.ι → Set E) (B : Subalgebra k E) {a x : E} (ha : a ∈ B)
    (hx : x ∈ Foliation.AllRanks.Global.Stages.IdealDescent.jD K CS jA B) : a * x ∈ Foliation.AllRanks.Global.Stages.IdealDescent.jD K CS jA B := by
  refine ⟨B.mul_mem ha hx.1, fun Q hQ c σ B'' Q'' w => ?_⟩
  have haL : a ∈ locE B'' Q'' := le_locE B'' Q'' (w.2.1 ha)
  have e : a * x = (⟨a, haL⟩ : locE B'' Q'') • x := rfl
  rw [e]
  exact Submodule.smul_mem _ _ (hx.2 Q hQ c σ B'' Q'' w)

theorem exists_ideal_eq_jD (CS : ChartFamily k E) (jA : CS.ι → Set E) (B : Subalgebra k E) :
    ∃ I : Ideal B, Foliation.AllRanks.Global.Stages.IdealDescent.jD K CS jA B = idealSet I := by
  let I : Ideal B :=
    { carrier := {y | (y : E) ∈ Foliation.AllRanks.Global.Stages.IdealDescent.jD K CS jA B}
      add_mem' := fun hx hy => add_mem_jD CS jA B hx hy
      zero_mem' := zero_mem_jD CS jA B
      smul_mem' := fun c x hx => mul_mem_jD CS jA B c.2 hx }
  refine ⟨I, ?_⟩
  ext x
  constructor
  · intro hx
    exact ⟨⟨x, hx.1⟩, hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact hy

theorem isWit_of_isEtaleOver (CS : ChartFamily k E) {B B' : Subalgebra k E} (hBB' : IsEtaleOver B B') {Q' : Ideal B'}
    {c : CS.ι} {σ : E ≃ₐ[K] E} {B'' : Subalgebra k E} {Q'' : Ideal B''} (w : Foliation.AllRanks.Global.Stages.IdealDescent.IsWit K CS B' Q' c σ B'' Q'') :
    Foliation.AllRanks.Global.Stages.IdealDescent.IsWit K CS B (Q'.comap (Subalgebra.inclusion hBB'.1)) c σ B'' Q'' := by
  obtain ⟨hp, hB, hc, hn, hQ, he1, he2⟩ := w
  refine ⟨hp, hBB'.1.trans hB, hc, hn, ?_, ?_, he2⟩
  · rw [IdealDescent.idealSet_comap_inclusion, ← hQ, Set.inter_assoc]
    congr 1
    exact (Set.inter_eq_right.mpr hBB'.1).symm
  · obtain ⟨_, g, hg, hgQ, het⟩ := he1
    exact ⟨hBB'.1.trans hB, g, hg, hgQ, isEtaleOver_trans hBB' het⟩

theorem jD_subset_of_isEtaleOver (CS : ChartFamily k E) (jA : CS.ι → Set E) {B B' : Subalgebra k E} (hBB' : IsEtaleOver B B') :
    Foliation.AllRanks.Global.Stages.IdealDescent.jD K CS jA B ⊆ Foliation.AllRanks.Global.Stages.IdealDescent.jD K CS jA B' := by
  intro x hx
  refine ⟨hBB'.1 hx.1, fun Q' hQ' c σ B'' Q'' w => ?_⟩
  exact hx.2 _ (Ideal.comap_isPrime _ _) c σ B'' Q'' (isWit_of_isEtaleOver CS hBB' w)

theorem spanIn_jD_subset_of_isEtaleOver (CS : ChartFamily k E) (jA : CS.ι → Set E) {B B' : Subalgebra k E} (hBB' : IsEtaleOver B B') :
    spanIn B' (Foliation.AllRanks.Global.Stages.IdealDescent.jD K CS jA B) ⊆ Foliation.AllRanks.Global.Stages.IdealDescent.jD K CS jA B' := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact jD_subset_of_isEtaleOver CS jA hBB' hx
  | zero => exact zero_mem_jD CS jA B'
  | add x y _ _ hx hy => exact add_mem_jD CS jA B' hx hy
  | smul r x _ hx => exact mul_mem_jD CS jA B' r.2 hx

end Lemmas

def DescentHypotheses {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E) (CS : ChartFamily k E)
    (jA : CS.ι → Set E) : Prop :=
  (∀ a, (∃ I : Ideal (CS.chart a), jA a = idealSet I) ∧ ∃ f ∈ jA a, f ≠ 0) ∧
  (∀ a a' (σ : E ≃ₐ[K] E) (P'' : Ideal (fibreProductNormalization K (CS.chart a) (CS.chart a') σ)), P''.IsPrime →
      IsEtaleOverAt (CS.chart a) (fibreProductNormalization K (CS.chart a) (CS.chart a') σ) (idealSet P'') ∧
      IsEtaleOverAt (autImage K σ (CS.chart a')) (fibreProductNormalization K (CS.chart a) (CS.chart a') σ) (idealSet P'')) ∧
  (∀ a a' (σ : E ≃ₐ[K] E) (P'' : Ideal (fibreProductNormalization K (CS.chart a) (CS.chart a') σ)), P''.IsPrime →
      ∃ B'' : Subalgebra k E, ∃ Q'' : Ideal B'', Q''.IsPrime ∧
        fibreProductNormalization K (CS.chart a) (CS.chart a') σ ≤ B'' ∧ IsNormalDomE B'' ∧
        idealSet Q'' ∩ (fibreProductNormalization K (CS.chart a) (CS.chart a') σ : Set E) = idealSet P'' ∧
        IsEtaleOverAt (CS.chart a) B'' (idealSet Q'') ∧ IsEtaleOverAt (autImage K σ (CS.chart a')) B'' (idealSet Q'') ∧
        spanIn (locE B'' Q'') (jA a) = spanIn (locE B'' Q'') (σ '' jA a'))

section Chart

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

theorem jD_eq_of_chartFamily (CS : ChartFamily k E) (jA : CS.ι → Set E) (H : DescentHypotheses K CS jA) (a : CS.ι) :
    Foliation.AllRanks.Global.Stages.IdealDescent.jD K CS jA (CS.chart a) = jA a := by
  obtain ⟨h1, h2, h3⟩ := H
  obtain ⟨⟨I, hI⟩, _⟩ := h1 a
  have hAa : jA a ⊆ (CS.chart a : Set E) := by rw [hI]; exact idealSet_subset I
  apply Set.Subset.antisymm
  ·
    intro x hx
    rw [hI]
    refine mem_idealSet_of_forall_prime_mem_spanIn_locE I hx.1 (fun Q hQ => ?_)
    let C := fibreProductNormalization K (CS.chart a) (CS.chart a) 1
    have hadj : Algebra.adjoin k ((CS.chart a : Set E) ∪ autImage K 1 (CS.chart a)) ≤ CS.chart a := by
      rw [Algebra.adjoin_le_iff, autImage_one_subalgebra, Set.union_self]
    have hBC : CS.chart a ≤ C := fun z hz => self_le_normE _ (Algebra.subset_adjoin (Or.inl hz))
    letI : Algebra (CS.chart a) C := (Subalgebra.inclusion hBC).toRingHom.toAlgebra
    have hint : Algebra.IsIntegral (CS.chart a) C := by
      refine ⟨fun y => ?_⟩
      have hy := ((mem_normE_iff _ (y : E)).mp y.2).1
      letI : Algebra (Algebra.adjoin k ((CS.chart a : Set E) ∪ autImage K 1 (CS.chart a))) (CS.chart a) :=
        (Subalgebra.inclusion hadj).toRingHom.toAlgebra
      have : IsScalarTower (Algebra.adjoin k ((CS.chart a : Set E) ∪ autImage K 1 (CS.chart a))) (CS.chart a) E :=
        IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      have hy' : IsIntegral (CS.chart a) (y : E) := hy.tower_top
      have : IsScalarTower (CS.chart a) C E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
      exact isIntegral_algHom_iff (IsScalarTower.toAlgHom (CS.chart a) C E) Subtype.val_injective |>.mp hy'
    have hker : RingHom.ker (algebraMap (CS.chart a) C) ≤ Q := by
      have hinj : Function.Injective (algebraMap (CS.chart a) C) := Subalgebra.inclusion_injective hBC
      rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
      exact bot_le
    obtain ⟨P'', hP'', hP''Q⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain Q hker
    obtain ⟨B3, Q3, hQ3p, hCB3, hn3, hQ3, e1, e2, _⟩ := h3 a a 1 P'' hP''
    have hpsetQ : idealSet Q = idealSet Q3 ∩ (CS.chart a : Set E) := by
      have h' : idealSet (P''.comap (Subalgebra.inclusion hBC)) = idealSet P'' ∩ (CS.chart a : Set E) := IdealDescent.idealSet_comap_inclusion hBC P''
      have hc : P''.comap (Subalgebra.inclusion hBC) = Q := hP''Q
      rw [hc] at h'
      rw [h', ← hQ3, Set.inter_assoc, Set.inter_eq_right.mpr hBC]
    have w : Foliation.AllRanks.Global.Stages.IdealDescent.IsWit K CS (CS.chart a) Q a 1 B3 Q3 := by
      refine ⟨hQ3p, hBC.trans hCB3, ?_, hn3, hpsetQ.symm, e1, e2⟩
      rw [autImage_one_subalgebra]; exact hBC.trans hCB3
    have hxS := hx.2 Q hQ a 1 B3 Q3 w
    have e : ((1 : E ≃ₐ[K] E) '' jA a) = jA a := by
      ext z; simp
    rw [e] at hxS
    have := mem_spanIn_locE_of_isEtaleOverAt_contraction hQ3p e1 hQ hpsetQ hAa (le_locE _ Q hx.1) hxS
    rwa [hI] at this
  ·
    intro x hx
    refine ⟨hAa hx, fun Q hQ c σ B'' Q'' w => ?_⟩
    obtain ⟨hp, hB, hc, hn, hQ'', he1, he2⟩ := w
    let C := fibreProductNormalization K (CS.chart a) (CS.chart c) σ
    have hCB'' : C ≤ B'' := normE_le_of_isNormalDomE (Algebra.adjoin_le (Set.union_subset hB hc)) hn
    have hBaC : CS.chart a ≤ C := fun z hz => self_le_normE _ (Algebra.subset_adjoin (Or.inl hz))
    have hσC : autImage K σ (CS.chart c) ≤ C := fun z hz => self_le_normE _ (Algebra.subset_adjoin (Set.subset_union_right hz))
    let P'' : Ideal C := Q''.comap (Subalgebra.inclusion hCB'')
    have hP'' : P''.IsPrime := Ideal.comap_isPrime _ _
    have hpP'' : idealSet P'' = idealSet Q'' ∩ (C : Set E) := IdealDescent.idealSet_comap_inclusion hCB'' Q''
    obtain ⟨B3, Q3, hQ3p, hCB3, _, hQ3, e1, _, hspan⟩ := h3 a c σ P'' hP''
    obtain ⟨f1, _⟩ := h2 a c σ P'' hP''
    have hCB3e : IsEtaleOverAt C B3 (idealSet Q3) := isEtaleOverAt_cancel hQ3p f1 e1 hCB3 hQ3
    have hSc : σ '' jA c ⊆ (C : Set E) := by
      obtain ⟨⟨Ic, hIc⟩, _⟩ := h1 c
      rintro _ ⟨z, hz, rfl⟩
      rw [hIc] at hz
      exact hσC (apply_mem_autImage_of_mem K σ (idealSet_subset Ic hz))
    have hxC : x ∈ locE C P'' := le_locE C P'' (hBaC (hAa hx))
    have hx3 : x ∈ spanIn (locE B3 Q3) (σ '' jA c) := by
      rw [← hspan]; exact subset_spanIn _ _ hx
    have h4 := mem_spanIn_locE_of_isEtaleOverAt_contraction hQ3p hCB3e hP'' hQ3.symm hSc hxC hx3
    exact spanIn_subset_spanIn_of_le (locE_comap_le hCB'' Q'') _ h4

end Chart

end IdealDescent

end Foliation.AllRanks.Global.Stages

end

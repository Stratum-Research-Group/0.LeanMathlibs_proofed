import Foliation.AllRanks.Global.Stages.LocalRingsAndSpansInField
import Foliation.AllRanks.Global.Stages.FibreEtaleLocalization

noncomputable section

namespace Foliation.AllRanks.Global.Stages

namespace IdealDescent

open Desingularization.LogRegularModels Foliation.Compat.Torification

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E] (K : IntermediateField k E)

def IsWit (CS : Foliation.AllRanks.Global.Stages.ChartFamily k E) (B : Subalgebra k E) (Q : Ideal B) (c : CS.ι) (σ : E ≃ₐ[K] E)
    (B'' : Subalgebra k E) (Q'' : Ideal B'') : Prop :=
  Q''.IsPrime ∧ B ≤ B'' ∧ Foliation.AllRanks.Global.Stages.autImage K σ (CS.chart c) ≤ B'' ∧ Foliation.AllRanks.Global.Stages.IsNormalDomE B'' ∧
    Foliation.AllRanks.Global.Stages.idealSet Q'' ∩ (B : Set E) = Foliation.AllRanks.Global.Stages.idealSet Q ∧ Foliation.AllRanks.Global.Stages.IsEtaleOverAt B B'' (Foliation.AllRanks.Global.Stages.idealSet Q'') ∧ Foliation.AllRanks.Global.Stages.IsEtaleOverAt (Foliation.AllRanks.Global.Stages.autImage K σ (CS.chart c)) B'' (Foliation.AllRanks.Global.Stages.idealSet Q'')

def jD (CS : Foliation.AllRanks.Global.Stages.ChartFamily k E) (jA : CS.ι → Set E) (B : Subalgebra k E) : Set E :=
  {b | b ∈ B ∧ ∀ Q : Ideal B, Q.IsPrime → ∀ (c : CS.ι) (σ : E ≃ₐ[K] E) (B'' : Subalgebra k E) (Q'' : Ideal B''),
    Foliation.AllRanks.Global.Stages.IdealDescent.IsWit K CS B Q c σ B'' Q'' → b ∈ spanIn (Foliation.AllRanks.Global.Stages.locE B'' Q'') (σ '' jA c)}

section Transport

variable {K}

theorem mem_autImage_iff (σ : E ≃ₐ[K] E) (B : Subalgebra k E) (x : E) : x ∈ Foliation.AllRanks.Global.Stages.autImage K σ B ↔ σ.symm x ∈ B := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    show σ.symm (σ y) ∈ B
    rw [σ.symm_apply_apply]; exact hy
  · intro h
    exact ⟨σ.symm x, h, σ.apply_symm_apply x⟩

theorem coe_autImage (σ : E ≃ₐ[K] E) (B : Subalgebra k E) : (Foliation.AllRanks.Global.Stages.autImage K σ B : Set E) = σ '' (B : Set E) := by
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y, hy, rfl⟩

theorem autImage_mul (σ τ : E ≃ₐ[K] E) (B : Subalgebra k E) : Foliation.AllRanks.Global.Stages.autImage K (σ * τ) B = Foliation.AllRanks.Global.Stages.autImage K σ (Foliation.AllRanks.Global.Stages.autImage K τ B) := by
  ext x
  rw [Foliation.AllRanks.Global.Stages.IdealDescent.mem_autImage_iff, Foliation.AllRanks.Global.Stages.IdealDescent.mem_autImage_iff, Foliation.AllRanks.Global.Stages.IdealDescent.mem_autImage_iff]
  rfl

theorem autImage_symm_autImage (σ : E ≃ₐ[K] E) (B : Subalgebra k E) : Foliation.AllRanks.Global.Stages.autImage K σ.symm (Foliation.AllRanks.Global.Stages.autImage K σ B) = B := by
  ext x
  rw [Foliation.AllRanks.Global.Stages.IdealDescent.mem_autImage_iff, Foliation.AllRanks.Global.Stages.IdealDescent.mem_autImage_iff]
  simp

theorem autImage_mono (σ : E ≃ₐ[K] E) {A C : Subalgebra k E} (h : A ≤ C) : Foliation.AllRanks.Global.Stages.autImage K σ A ≤ Foliation.AllRanks.Global.Stages.autImage K σ C :=
  Subalgebra.map_mono h

def autImageSymmHom (σ : E ≃ₐ[K] E) (B : Subalgebra k E) : Foliation.AllRanks.Global.Stages.autImage K σ B →ₐ[k] B :=
  ((σ.symm.toAlgHom.restrictScalars k).comp (Foliation.AllRanks.Global.Stages.autImage K σ B).val).codRestrict B
    (fun y => (Foliation.AllRanks.Global.Stages.IdealDescent.mem_autImage_iff σ B y).mp y.2)

def autImageIdeal (σ : E ≃ₐ[K] E) {B : Subalgebra k E} (Q : Ideal B) : Ideal (Foliation.AllRanks.Global.Stages.autImage K σ B) := Q.comap (Foliation.AllRanks.Global.Stages.IdealDescent.autImageSymmHom σ B)

theorem autImageIdeal_isPrime (σ : E ≃ₐ[K] E) {B : Subalgebra k E} {Q : Ideal B} (hQ : Q.IsPrime) : (Foliation.AllRanks.Global.Stages.IdealDescent.autImageIdeal σ Q).IsPrime :=
  Ideal.comap_isPrime _ _

theorem idealSet_autImageIdeal (σ : E ≃ₐ[K] E) {B : Subalgebra k E} (Q : Ideal B) : Foliation.AllRanks.Global.Stages.idealSet (Foliation.AllRanks.Global.Stages.IdealDescent.autImageIdeal σ Q) = σ '' Foliation.AllRanks.Global.Stages.idealSet Q := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨σ.symm y, ⟨Foliation.AllRanks.Global.Stages.IdealDescent.autImageSymmHom σ B y, hy, rfl⟩, σ.apply_symm_apply _⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨⟨σ z, Foliation.AllRanks.Global.Stages.apply_mem_autImage_of_mem K σ z.2⟩, ?_, rfl⟩
    show Foliation.AllRanks.Global.Stages.IdealDescent.autImageSymmHom σ B ⟨σ z, _⟩ ∈ Q
    have : Foliation.AllRanks.Global.Stages.IdealDescent.autImageSymmHom σ B ⟨σ z, Foliation.AllRanks.Global.Stages.apply_mem_autImage_of_mem K σ z.2⟩ = z := by
      apply Subtype.ext
      show σ.symm (σ z) = z
      exact σ.symm_apply_apply _
    rw [this]; exact hz

theorem locE_autImage_autImageIdeal (σ : E ≃ₐ[K] E) (B : Subalgebra k E) (Q : Ideal B) :
    Foliation.AllRanks.Global.Stages.locE (Foliation.AllRanks.Global.Stages.autImage K σ B) (Foliation.AllRanks.Global.Stages.IdealDescent.autImageIdeal σ Q) = Foliation.AllRanks.Global.Stages.autImage K σ (Foliation.AllRanks.Global.Stages.locE B Q) := by
  apply le_antisymm
  · show Algebra.adjoin k _ ≤ _
    rw [Algebra.adjoin_le_iff]
    rintro z (hz | ⟨y, hy, rfl⟩)
    · exact Foliation.AllRanks.Global.Stages.IdealDescent.autImage_mono σ (Foliation.AllRanks.Global.Stages.IdealDescent.le_locE B Q) hz
    · have hy' : Foliation.AllRanks.Global.Stages.IdealDescent.autImageSymmHom σ B y ∉ Q := hy
      have h1 := Foliation.AllRanks.Global.Stages.IdealDescent.inv_mem_locE B Q (Foliation.AllRanks.Global.Stages.IdealDescent.autImageSymmHom σ B y) hy'
      refine ⟨_, h1, ?_⟩
      show σ ((σ.symm (y : E))⁻¹) = (y : E)⁻¹
      rw [map_inv₀, σ.apply_symm_apply]
  · rintro _ ⟨z, hz, rfl⟩
    have hz' : z ∈ Algebra.adjoin k _ := hz
    clear hz
    induction hz' using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact Foliation.AllRanks.Global.Stages.IdealDescent.le_locE _ _ (Foliation.AllRanks.Global.Stages.apply_mem_autImage_of_mem K σ hx)
      · have hb' : (⟨σ b, Foliation.AllRanks.Global.Stages.apply_mem_autImage_of_mem K σ b.2⟩ : Foliation.AllRanks.Global.Stages.autImage K σ B) ∉ Foliation.AllRanks.Global.Stages.IdealDescent.autImageIdeal σ Q := by
          intro h
          apply hb
          have : Foliation.AllRanks.Global.Stages.IdealDescent.autImageSymmHom σ B ⟨σ b, Foliation.AllRanks.Global.Stages.apply_mem_autImage_of_mem K σ b.2⟩ = b := by
            apply Subtype.ext
            show σ.symm (σ b) = b
            exact σ.symm_apply_apply _
          have h' : Foliation.AllRanks.Global.Stages.IdealDescent.autImageSymmHom σ B ⟨σ b, Foliation.AllRanks.Global.Stages.apply_mem_autImage_of_mem K σ b.2⟩ ∈ Q := h
          rwa [this] at h'
        have := Foliation.AllRanks.Global.Stages.IdealDescent.inv_mem_locE (Foliation.AllRanks.Global.Stages.autImage K σ B) (Foliation.AllRanks.Global.Stages.IdealDescent.autImageIdeal σ Q) _ hb'
        show σ ((b : E)⁻¹) ∈ _
        rw [map_inv₀]
        exact this
    | algebraMap r =>
      show σ (algebraMap k E r) ∈ _
      have : σ (algebraMap k E r) = algebraMap k E r := by
        have h := (σ.toAlgHom.restrictScalars k).commutes r
        exact h
      rw [this]
      exact Subalgebra.algebraMap_mem _ r
    | add x y _ _ hx hy =>
      show σ (x + y) ∈ _
      rw [map_add]; exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy =>
      show σ (x * y) ∈ _
      rw [map_mul]; exact Subalgebra.mul_mem _ hx hy

theorem image_spanIn_subset (σ : E ≃ₐ[K] E) (R : Subalgebra k E) (S : Set E) :
    σ '' spanIn R S ⊆ spanIn (Foliation.AllRanks.Global.Stages.autImage K σ R) (σ '' S) := by
  rintro _ ⟨x, hx, rfl⟩
  unfold spanIn at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    have e : σ (r • x) = (⟨σ (r : E), Foliation.AllRanks.Global.Stages.apply_mem_autImage_of_mem K σ r.2⟩ : Foliation.AllRanks.Global.Stages.autImage K σ R) • σ x := by
      show σ ((r : E) * x) = σ (r : E) * σ x
      exact map_mul σ _ _
    rw [e]
    exact Submodule.smul_mem _ _ hx

theorem image_spanIn (σ : E ≃ₐ[K] E) (R : Subalgebra k E) (S : Set E) :
    σ '' spanIn R S = spanIn (Foliation.AllRanks.Global.Stages.autImage K σ R) (σ '' S) := by
  apply le_antisymm (Foliation.AllRanks.Global.Stages.IdealDescent.image_spanIn_subset σ R S)
  intro y hy
  have h := Foliation.AllRanks.Global.Stages.IdealDescent.image_spanIn_subset σ.symm (Foliation.AllRanks.Global.Stages.autImage K σ R) (σ '' S) ⟨y, hy, rfl⟩
  rw [Foliation.AllRanks.Global.Stages.IdealDescent.autImage_symm_autImage, Set.image_image] at h
  simp only [AlgEquiv.symm_apply_apply, Set.image_id'] at h
  exact ⟨σ.symm y, h, σ.apply_symm_apply y⟩

theorem isEtaleOver_autImage (σ : E ≃ₐ[K] E) {A C : Subalgebra k E} (h : Foliation.AllRanks.Global.Stages.IsEtaleOver A C) :
    Foliation.AllRanks.Global.Stages.IsEtaleOver (Foliation.AllRanks.Global.Stages.autImage K σ A) (Foliation.AllRanks.Global.Stages.autImage K σ C) := by
  obtain ⟨hAC, he⟩ := h
  refine ⟨Foliation.AllRanks.Global.Stages.IdealDescent.autImage_mono σ hAC, ?_⟩
  let σk : E →ₐ[k] E := σ.toAlgHom.restrictScalars k
  have hinj : Function.Injective σk := σ.injective
  let eA : A ≃ₐ[k] Foliation.AllRanks.Global.Stages.autImage K σ A := Subalgebra.equivMapOfInjective A σk hinj
  let eC : C ≃ₐ[k] Foliation.AllRanks.Global.Stages.autImage K σ C := Subalgebra.equivMapOfInjective C σk hinj
  have h0 : RingHom.Etale (Subalgebra.inclusion hAC).toRingHom := by
    letI := (Subalgebra.inclusion hAC).toRingHom.toAlgebra
    exact (RingHom.etale_algebraMap).mpr he
  have h1 : RingHom.Etale ((eC.toRingEquiv.toRingHom.comp (Subalgebra.inclusion hAC).toRingHom).comp
      eA.symm.toRingEquiv.toRingHom) :=
    RingHom.Etale.respectsIso.2 _ _ (RingHom.Etale.respectsIso.1 _ _ h0)
  have h2 : (eC.toRingEquiv.toRingHom.comp (Subalgebra.inclusion hAC).toRingHom).comp
      eA.symm.toRingEquiv.toRingHom = (Subalgebra.inclusion (Foliation.AllRanks.Global.Stages.IdealDescent.autImage_mono σ hAC)).toRingHom := by
    apply RingHom.ext
    intro y
    apply Subtype.ext
    show σk (((eA.symm y : A)) : E) = (y : E)
    have := congrArg Subtype.val (eA.apply_symm_apply y)
    rw [← this]
    rfl
  rw [h2] at h1
  letI := (Subalgebra.inclusion (Foliation.AllRanks.Global.Stages.IdealDescent.autImage_mono σ hAC)).toRingHom.toAlgebra
  exact (RingHom.etale_algebraMap).mp h1

theorem isEtaleOverAt_autImage (σ : E ≃ₐ[K] E) {A C : Subalgebra k E} {P : Set E} (h : Foliation.AllRanks.Global.Stages.IsEtaleOverAt A C P) :
    Foliation.AllRanks.Global.Stages.IsEtaleOverAt (Foliation.AllRanks.Global.Stages.autImage K σ A) (Foliation.AllRanks.Global.Stages.autImage K σ C) (σ '' P) := by
  obtain ⟨hAC, g, hg, hgP, he⟩ := h
  refine ⟨Foliation.AllRanks.Global.Stages.IdealDescent.autImage_mono σ hAC, σ g, Foliation.AllRanks.Global.Stages.apply_mem_autImage_of_mem K σ hg, ?_, ?_⟩
  · rintro ⟨y, hy, hyg⟩
    have : y = g := σ.injective hyg
    exact hgP (this ▸ hy)
  · have := Foliation.AllRanks.Global.Stages.IdealDescent.isEtaleOver_autImage σ he
    rwa [Foliation.AllRanks.Global.Stages.autImage_awayE_eq] at this

theorem isWit_autImage (CS : Foliation.AllRanks.Global.Stages.ChartFamily k E) (σ : E ≃ₐ[K] E) {B : Subalgebra k E} {Q : Ideal B} {c : CS.ι}
    {τ : E ≃ₐ[K] E} {B'' : Subalgebra k E} {Q'' : Ideal B''} (w : Foliation.AllRanks.Global.Stages.IdealDescent.IsWit K CS B Q c τ B'' Q'') :
    Foliation.AllRanks.Global.Stages.IdealDescent.IsWit K CS (Foliation.AllRanks.Global.Stages.autImage K σ B) (Foliation.AllRanks.Global.Stages.IdealDescent.autImageIdeal σ Q) c (σ * τ) (Foliation.AllRanks.Global.Stages.autImage K σ B'') (Foliation.AllRanks.Global.Stages.IdealDescent.autImageIdeal σ Q'') := by
  obtain ⟨hp, hB, hc, hn, hQ, he1, he2⟩ := w
  refine ⟨Foliation.AllRanks.Global.Stages.IdealDescent.autImageIdeal_isPrime σ hp, Foliation.AllRanks.Global.Stages.IdealDescent.autImage_mono σ hB, ?_, Foliation.AllRanks.Global.Stages.isNormalDomE_autImage K σ hn, ?_, ?_, ?_⟩
  · rw [Foliation.AllRanks.Global.Stages.IdealDescent.autImage_mul]; exact Foliation.AllRanks.Global.Stages.IdealDescent.autImage_mono σ hc
  · rw [Foliation.AllRanks.Global.Stages.IdealDescent.idealSet_autImageIdeal, Foliation.AllRanks.Global.Stages.IdealDescent.idealSet_autImageIdeal, Foliation.AllRanks.Global.Stages.IdealDescent.coe_autImage, ← Set.image_inter σ.injective, hQ]
  · rw [Foliation.AllRanks.Global.Stages.IdealDescent.idealSet_autImageIdeal]; exact Foliation.AllRanks.Global.Stages.IdealDescent.isEtaleOverAt_autImage σ he1
  · rw [Foliation.AllRanks.Global.Stages.IdealDescent.idealSet_autImageIdeal, Foliation.AllRanks.Global.Stages.IdealDescent.autImage_mul]; exact Foliation.AllRanks.Global.Stages.IdealDescent.isEtaleOverAt_autImage σ he2

theorem jD_autImage_subset (CS : Foliation.AllRanks.Global.Stages.ChartFamily k E) (jA : CS.ι → Set E) (σ : E ≃ₐ[K] E) (B : Subalgebra k E) :
    Foliation.AllRanks.Global.Stages.IdealDescent.jD K CS jA (Foliation.AllRanks.Global.Stages.autImage K σ B) ⊆ σ '' Foliation.AllRanks.Global.Stages.IdealDescent.jD K CS jA B := by
  rintro x ⟨hxB, hx⟩
  refine ⟨σ.symm x, ⟨(Foliation.AllRanks.Global.Stages.IdealDescent.mem_autImage_iff σ B x).mp hxB, ?_⟩, σ.apply_symm_apply x⟩
  intro Q hQ c τ B'' Q'' w
  have h := hx (Foliation.AllRanks.Global.Stages.IdealDescent.autImageIdeal σ Q) (Foliation.AllRanks.Global.Stages.IdealDescent.autImageIdeal_isPrime σ hQ) c (σ * τ) (Foliation.AllRanks.Global.Stages.autImage K σ B'') (Foliation.AllRanks.Global.Stages.IdealDescent.autImageIdeal σ Q'') (Foliation.AllRanks.Global.Stages.IdealDescent.isWit_autImage CS σ w)
  have e : ((σ * τ : E ≃ₐ[K] E) '' jA c) = σ '' (τ '' jA c) := by
    rw [Set.image_image]; rfl
  rw [e, Foliation.AllRanks.Global.Stages.IdealDescent.locE_autImage_autImageIdeal, ← Foliation.AllRanks.Global.Stages.IdealDescent.image_spanIn] at h
  obtain ⟨y, hy, hyx⟩ := h
  rw [← hyx, σ.symm_apply_apply]
  exact hy

theorem jD_autImage (CS : Foliation.AllRanks.Global.Stages.ChartFamily k E) (jA : CS.ι → Set E) (σ : E ≃ₐ[K] E) (B : Subalgebra k E) :
    Foliation.AllRanks.Global.Stages.IdealDescent.jD K CS jA (Foliation.AllRanks.Global.Stages.autImage K σ B) = σ '' Foliation.AllRanks.Global.Stages.IdealDescent.jD K CS jA B := by
  apply le_antisymm (Foliation.AllRanks.Global.Stages.IdealDescent.jD_autImage_subset CS jA σ B)
  rintro _ ⟨b, hb, rfl⟩
  have h := Foliation.AllRanks.Global.Stages.IdealDescent.jD_autImage_subset CS jA σ.symm (Foliation.AllRanks.Global.Stages.autImage K σ B)
  rw [Foliation.AllRanks.Global.Stages.IdealDescent.autImage_symm_autImage] at h
  obtain ⟨z, hz, hzb⟩ := h hb
  rw [← hzb, σ.apply_symm_apply]
  exact hz

end Transport

end IdealDescent

end Foliation.AllRanks.Global.Stages

end

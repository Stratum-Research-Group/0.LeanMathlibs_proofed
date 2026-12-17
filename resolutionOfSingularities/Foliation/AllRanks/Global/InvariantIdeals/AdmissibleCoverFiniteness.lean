import Foliation.AllRanks.Global.InvariantIdeals.IntegralClosureInFractionField

universe u

set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification

section Adm

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isIntegral_of_mem_normalizationIn {A : Subalgebra k E} {L : IntermediateField k E} {x : E} (hx : x ∈ normalizationIn A L) :
    IsIntegral A x :=
  (Algebra.mem_inf.1 hx).1

theorem mem_field_of_mem_normalizationIn {A : Subalgebra k E} {L : IntermediateField k E} {x : E} (hx : x ∈ normalizationIn A L) :
    x ∈ L :=
  (Algebra.mem_inf.1 hx).2

theorem isIntegral_trans_subalgebra (A C : Subalgebra k E) (hC : ∀ c ∈ C, IsIntegral A c) {x : E}
    (hx : IsIntegral C x) : IsIntegral A x := by
  let ι : C →+* integralClosure A E :=
    { toFun := fun c => ⟨c, hC c c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨p, hpm, hp⟩ := hx
  have hx' : IsIntegral (integralClosure A E) x := by
    refine ⟨p.map ι, hpm.map ι, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hp
  exact isIntegral_trans x hx'

theorem fractionFieldIn_normalizationIn_le (A : Subalgebra k E) (L : IntermediateField k E) : fractionFieldIn (normalizationIn A L) ≤ L :=
  IntermediateField.adjoin_le_iff.2 (fun _ hy => mem_field_of_mem_normalizationIn hy)

theorem normalizationIn_integrallyClosed (A : Subalgebra k E) (L : IntermediateField k E) :
    ∀ x ∈ fractionFieldIn (normalizationIn A L), IsIntegral (normalizationIn A L) x → x ∈ normalizationIn A L := by
  intro x hx hint
  refine Algebra.mem_inf.2 ⟨?_, fractionFieldIn_normalizationIn_le A L hx⟩
  show x ∈ integralClosure A E
  exact isIntegral_trans_subalgebra A _ (fun c hc => isIntegral_of_mem_normalizationIn hc) hint

theorem le_normalizationIn (A : Subalgebra k E) (L : IntermediateField k E) (h : fractionFieldIn A ≤ L) : A ≤ normalizationIn A L := by
  intro a ha
  refine Algebra.mem_inf.2 ⟨?_, h (mem_fractionFieldIn_of_mem A ha)⟩
  show a ∈ integralClosure A E
  exact (integralClosure A E).algebraMap_mem ⟨a, ha⟩

@[reducible] noncomputable def algebraOfLe (K : IntermediateField k E) (A : Subalgebra k E) (hAK : ∀ a ∈ A, a ∈ K) :
    Algebra A K :=
  RingHom.toAlgebra
    { toFun := fun a => ⟨a, hAK a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

theorem algebraOfLe_isFractionRing (K : IntermediateField k E) (A : Subalgebra k E) (hAK : ∀ a ∈ A, a ∈ K)
    (hfrac : ∀ x ∈ K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) :
    letI := algebraOfLe K A hAK; IsFractionRing A K := by
  letI := algebraOfLe K A hAK
  have hinj : Function.Injective (algebraMap A K) := fun a b h => Subtype.ext (congrArg Subtype.val h :)
  refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
  · intro ⟨d, hd⟩
    refine IsUnit.mk0 _ ?_
    intro h0
    exact (mem_nonZeroDivisors_iff_ne_zero.1 hd) (hinj (by rw [h0, map_zero]))
  · intro z
    obtain ⟨a, ha, b, hb, hb0, hz⟩ := hfrac z z.2
    refine ⟨(⟨a, ha⟩, ⟨⟨b, hb⟩, mem_nonZeroDivisors_of_ne_zero ?_⟩), ?_⟩
    · intro h; exact hb0 (congrArg Subtype.val h)
    · apply Subtype.ext
      show (z : E) * b = a
      rw [hz, div_mul_cancel₀ _ hb0]
  · intro x y h
    exact ⟨1, by rw [hinj h]⟩

theorem exists_div_ne_zero_of_mem_fractionFieldIn {A : Subalgebra k E} : ∀ x ∈ fractionFieldIn A, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b := by
  intro x hx
  obtain ⟨r, hr, s, hs, hxe⟩ := exists_div_of_mem_fractionFieldIn hx
  by_cases h0 : s = 0
  · exact ⟨0, A.zero_mem, 1, A.one_mem, one_ne_zero, by rw [hxe, h0, div_zero, zero_div]⟩
  · exact ⟨r, hr, s, hs, h0, hxe⟩

set_option maxHeartbeats 1000000 in

theorem normalizationIn_fg_of_fraction [CharZero k] (K : IntermediateField k E) (A : Subalgebra k E) (hAK : ∀ a ∈ A, a ∈ K)
    (hfrac : ∀ x ∈ K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) (hA : A.FG) (hAn : IsIntegrallyClosed A)
    (L : IntermediateField k E) (h : K ≤ L) (hfin : FiniteDimensional K (IntermediateField.extendScalars h)) :
    (normalizationIn A L).FG := by
  classical
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : FiniteDimensional K (IntermediateField.extendScalars h) := hfin
  haveI : Algebra.IsAlgebraic K (IntermediateField.extendScalars h) := Algebra.IsAlgebraic.of_finite _ _
  haveI : Algebra.IsSeparable K (IntermediateField.extendScalars h) := inferInstance
  letI := algebraOfLe K A hAK
  haveI : IsScalarTower A K E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI := algebraOfLe_isFractionRing K A hAK hfrac
  haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hA
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  set L' := IntermediateField.extendScalars h with hL'
  set C := normalizationIn A L with hC
  letI iAL : Algebra A L' := ((algebraMap K L').comp (algebraMap A K)).toAlgebra
  haveI : IsScalarTower A K L' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hCL : ∀ c ∈ C, c ∈ L' := fun c hc =>
    (IntermediateField.mem_extendScalars h).2 (mem_field_of_mem_normalizationIn (A := A) (L := L) hc)
  letI iCL : Algebra C L' := RingHom.toAlgebra
    { toFun := fun c => ⟨c, hCL c c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hAC : A ≤ C := by
    intro a ha
    refine Algebra.mem_inf.2 ⟨?_, h (hAK a ha)⟩
    show a ∈ integralClosure A E
    exact (integralClosure A E).algebraMap_mem ⟨a, ha⟩
  letI iAC : Algebra A C := (Subalgebra.inclusion hAC).toRingHom.toAlgebra
  haveI : IsScalarTower A C L' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower A C E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let vL : L' →ₐ[A] E :=
    { toRingHom := L'.val.toRingHom
      commutes' := fun _ => rfl }
  have hvL : Function.Injective vL := Subtype.val_injective
  haveI : IsIntegralClosure C A L' :=
    { algebraMap_injective := fun a b hab => Subtype.ext (congrArg Subtype.val hab :)
      isIntegral_iff := by
        intro x
        rw [← isIntegral_algHom_iff vL hvL]
        constructor
        · intro hx
          exact ⟨⟨(x : E), Algebra.mem_inf.2 ⟨hx, (IntermediateField.mem_extendScalars h).1 x.2⟩⟩, rfl⟩
        · rintro ⟨y, rfl⟩
          exact isIntegral_of_mem_normalizationIn y.2 }
  haveI : Module.Finite A C := IsIntegralClosure.finite A K L' C
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := C)
  obtain ⟨tA, htA⟩ := hA
  refine ⟨tA ∪ s.image Subtype.val, le_antisymm ?_ ?_⟩
  · rw [Algebra.adjoin_le_iff]
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · have : x ∈ A := by rw [← htA]; exact Algebra.subset_adjoin hx
      exact hAC this
    · rw [Finset.mem_image] at hx
      obtain ⟨y, -, rfl⟩ := hx
      exact y.2
  · intro x hx
    have hAle : A ≤ Algebra.adjoin k ((tA ∪ s.image Subtype.val : Finset E) : Set E) := by
      rw [← htA]
      apply Algebra.adjoin_mono
      intro z hz
      exact Finset.mem_union_left _ hz
    let f : C →ₗ[A] E := (IsScalarTower.toAlgHom A C E).toLinearMap
    have h1 : (⟨x, hx⟩ : C) ∈ Submodule.span A (s : Set C) := by rw [hs]; trivial
    have h2 := Submodule.mem_map_of_mem (f := f) h1
    rw [Submodule.map_span] at h2
    have h3 : f ⟨x, hx⟩ = x := rfl
    rw [h3] at h2
    clear h3 h1 hx
    induction h2 using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y, hy, rfl⟩ := hz
      apply Algebra.subset_adjoin
      exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨y, hy, rfl⟩)
    | zero => exact Subalgebra.zero_mem _
    | add a b _ _ ha hb => exact Subalgebra.add_mem _ ha hb
    | smul a z _ hz =>
      rw [Algebra.smul_def]
      exact Subalgebra.mul_mem _ (hAle a.2) hz

theorem normalizationIn_fg [CharZero k] (A : Subalgebra k E) (hA : A.FG) (hAn : IsIntegrallyClosed A)
    (L : IntermediateField k E) (h : fractionFieldIn A ≤ L)
    (hfin : FiniteDimensional (fractionFieldIn A) (IntermediateField.extendScalars h)) : (normalizationIn A L).FG :=
  normalizationIn_fg_of_fraction (fractionFieldIn A) A (fun a ha => mem_fractionFieldIn_of_mem A ha) exists_div_ne_zero_of_mem_fractionFieldIn hA hAn L h hfin

theorem admissibleCover_fg_integrallyClosed [CharZero k] {A A₁ : Subalgebra k E} {P : Set E} (hA : A.FG)
    (hadm : IsAdmissibleCover A A₁ P) :
    A₁.FG ∧ ∀ x ∈ fractionFieldIn A₁, IsIntegral A₁ x → x ∈ A₁ := by
  obtain ⟨hAn, L, h, hfin, rfl, -⟩ := hadm
  exact ⟨normalizationIn_fg A hA hAn L h hfin, normalizationIn_integrallyClosed A L⟩

end Adm

section Stab

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isIntegralClosureStable_of_isIdealSpanStable [CharZero k] [IsAlgClosed k] (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) (C : Subalgebra k E) (P I : Set E) (hfg : C.FG)
    (hnorm : ∀ x ∈ fractionFieldIn C, IsIntegral C x → x ∈ C) (hIC : I ⊆ C) (hS : IsIdealSpanStable K F C P I) :
    IsIntegralClosureStable K F C P I := by
  intro θ hθ x hxC hx
  have hθC := ((mem_foliationLogDerivationExtensions_iff K F C P θ).1 hθ).2.1
  exact icl_derivation_stable C hfg hnorm θ hθC hIC (fun y hy => hS θ hθ y hy) hxC hx

theorem idealPowSet_sub (C : Subalgebra k E) {I : Set E} (hI : I ⊆ C) (n : ℕ) : idealPowSet C I n ⊆ C :=
  fun z hz => mem_of_mem_span_pow C hI n z hz

theorem isIdealSpanStable_idealPowSet (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (C : Subalgebra k E)
    (P I : Set E) (hS : IsIdealSpanStable K F C P I) (n : ℕ) : IsIdealSpanStable K F C P (idealPowSet C I n) := by
  intro θ hθ x hx
  have hθC := ((mem_foliationLogDerivationExtensions_iff K F C P θ).1 hθ).2.1
  have hsp : spanIn C (idealPowSet C I n) = idealPowSet C I n := by
    unfold spanIn idealPowSet
    rw [Submodule.span_eq]
  rw [hsp] at hx ⊢
  exact Curves.GlobalStep.GluingBlowupData.derivation_mem_pow_of_mem_pow θ hθC (Submodule.span C I) (fun y hy => hS θ hθ y hy) n x hx

theorem isIntegralClosureStable_idealPowSet [CharZero k] [IsAlgClosed k] (K : IntermediateField k E)
    (F : Submodule K (Derivation k K K)) (C : Subalgebra k E) (P I : Set E) (hfg : C.FG)
    (hnorm : ∀ x ∈ fractionFieldIn C, IsIntegral C x → x ∈ C) (hIC : I ⊆ C) (hS : IsIdealSpanStable K F C P I) (n : ℕ) :
    IsIntegralClosureStable K F C P (idealPowSet C I n) :=
  isIntegralClosureStable_of_isIdealSpanStable K F C P _ hfg hnorm (idealPowSet_sub C hIC n) (isIdealSpanStable_idealPowSet K F C P I hS n)

end Stab

end Foliation.AllRanks.Global.InvariantIdeals

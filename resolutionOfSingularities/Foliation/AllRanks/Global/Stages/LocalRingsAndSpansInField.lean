import Foliation.AllRanks.Global.Stages.IdealDescent
import Foliation.AllRanks.Global.Stages.DominationOfLocalRings

noncomputable section

namespace Foliation.AllRanks.Global.Stages

namespace IdealDescent

open Desingularization.LogRegularModels Compat.Torification

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem le_locE (B : Subalgebra k E) (Q : Ideal B) : B ≤ locE B Q :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_locE (B : Subalgebra k E) (Q : Ideal B) (b : B) (hb : b ∉ Q) : ((b : E))⁻¹ ∈ locE B Q :=
  Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)

theorem coe_ne_zero_of_not_mem_ideal {B : Subalgebra k E} {Q : Ideal B} {b : B} (hb : b ∉ Q) : (b : E) ≠ 0 := by
  intro h
  apply hb
  have : b = 0 := Subtype.ext h
  rw [this]
  exact Q.zero_mem

theorem le_awayE (C : Subalgebra k E) (g : E) : C ≤ awayE C g :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem isEtaleOver_cancel {A B C : Subalgebra k E} (hAB : IsEtaleOver A B) (hAC : IsEtaleOver A C) (hBC : B ≤ C) :
    IsEtaleOver B C := by
  obtain ⟨h1, e1⟩ := hAB
  obtain ⟨h2, e2⟩ := hAC
  refine ⟨hBC, ?_⟩
  letI : Algebra A B := (Subalgebra.inclusion h1).toRingHom.toAlgebra
  letI : Algebra B C := (Subalgebra.inclusion hBC).toRingHom.toAlgebra
  letI : Algebra A C := (Subalgebra.inclusion h2).toRingHom.toAlgebra
  haveI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI := e1
  haveI := e2
  exact Algebra.Etale.of_restrictScalars A B C

theorem awayE_le_of_inv_mem {A T : Subalgebra k E} {f : E} (hA : A ≤ T) (hf : f⁻¹ ∈ T) : awayE A f ≤ T := by
  show Algebra.adjoin k _ ≤ _
  rw [Algebra.adjoin_le_iff]
  rintro z (hz | hz)
  · exact hA hz
  · rw [Set.mem_singleton_iff] at hz
    rw [hz]; exact hf

theorem idealSet_subset {B : Subalgebra k E} (I : Ideal B) : idealSet I ⊆ (B : Set E) := by
  rintro _ ⟨y, _, rfl⟩
  exact y.2

theorem locE_isLocalization (B : Subalgebra k E) (Q : Ideal B) (hQ : Q.IsPrime) :
    letI := (Subalgebra.inclusion (le_locE B Q)).toRingHom.toAlgebra
    IsLocalization.AtPrime (locE B Q) Q := by
  letI := (Subalgebra.inclusion (le_locE B Q)).toRingHom.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨b, hb⟩
    have hb' : b ∉ Q := hb
    have h1 : (algebraMap B (locE B Q) b) * ⟨(b : E)⁻¹, inv_mem_locE B Q b hb'⟩ = 1 := by
      apply Subtype.ext
      show (b : E) * (b : E)⁻¹ = 1
      exact mul_inv_cancel₀ (coe_ne_zero_of_not_mem_ideal hb')
    exact ⟨⟨_, _, h1, (mul_comm _ _).trans h1⟩, rfl⟩
  · rintro ⟨z, hz⟩
    obtain ⟨a, b, hb, rfl⟩ := exists_eq_div_of_mem_locE B Q hQ hz
    refine ⟨(a, ⟨b, hb⟩), ?_⟩
    apply Subtype.ext
    show (a : E) / (b : E) * (b : E) = (a : E)
    exact div_mul_cancel₀ _ (coe_ne_zero_of_not_mem_ideal hb)
  · intro x y h
    refine ⟨1, ?_⟩
    have : x = y := Subalgebra.inclusion_injective _ h
    rw [this]

theorem mem_spanIn_iff_mem_ideal_span {R : Subalgebra k E} {T : Set E} (hT : T ⊆ R) {x : E} (hx : x ∈ R) :
    x ∈ spanIn R T ↔ (⟨x, hx⟩ : R) ∈ Ideal.span {y : R | (y : E) ∈ T} := by
  have key : (Submodule.span R T : Submodule R E) =
      Submodule.map (Algebra.linearMap R E) (Submodule.span R {y : R | (y : E) ∈ T}) := by
    rw [Submodule.map_span]
    congr 1
    ext z
    constructor
    · intro hz
      exact ⟨⟨z, hT hz⟩, hz, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
  show x ∈ (Submodule.span R T : Submodule R E) ↔ _
  rw [key, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have : y = ⟨x, hx⟩ := Subtype.ext hyx
    rw [← this]
    exact hy
  · intro h
    exact ⟨_, h, rfl⟩

theorem span_idealSet_eq_map {B L : Subalgebra k E} (hBL : B ≤ L) (I : Ideal B) :
    Ideal.span {y : L | (y : E) ∈ idealSet I} = I.map (Subalgebra.inclusion hBL).toRingHom := by
  show _ = Ideal.span _
  congr 1
  ext y
  constructor
  · rintro ⟨a, ha, hay⟩
    exact ⟨a, ha, Subtype.ext hay⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, rfl⟩

theorem mem_idealSet_of_forall_prime_mem_spanIn_locE {B : Subalgebra k E} (I : Ideal B) {x : E} (hx : x ∈ B)
    (h : ∀ Q : Ideal B, Q.IsPrime → x ∈ spanIn (locE B Q) (idealSet I)) : x ∈ idealSet I := by
  by_contra hxI
  have hbI : (⟨x, hx⟩ : B) ∉ I := fun h' => hxI ⟨_, h', rfl⟩
  let J : Ideal B := Submodule.comap (LinearMap.mulRight B (⟨x, hx⟩ : B)) I
  have hJ : J ≠ ⊤ := by
    intro hJ
    have h1 : (1 : B) ∈ J := hJ ▸ Submodule.mem_top
    apply hbI
    have h2 : (1 : B) * ⟨x, hx⟩ ∈ I := h1
    rwa [one_mul] at h2
  obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hJ
  have hx' := h M hM.isPrime
  have hsub : idealSet I ⊆ (locE B M : Set E) := fun y hy => le_locE B M (idealSet_subset I hy)
  have hx'' := (mem_spanIn_iff_mem_ideal_span hsub (le_locE B M hx)).mp hx'
  letI := (Subalgebra.inclusion (le_locE B M)).toRingHom.toAlgebra
  have := IdealDescent.locE_isLocalization B M hM.isPrime
  rw [span_idealSet_eq_map (le_locE B M) I] at hx''
  obtain ⟨⟨a, s⟩, has⟩ := (IsLocalization.mem_map_algebraMap_iff M.primeCompl (locE B M)).mp hx''
  have hE : x * ((s : B) : E) = ((a : B) : E) := congrArg Subtype.val has
  have hsJ : (s : B) ∈ J := by
    show (s : B) * ⟨x, hx⟩ ∈ I
    have : (s : B) * ⟨x, hx⟩ = (a : B) := by
      apply Subtype.ext
      show ((s : B) : E) * x = ((a : B) : E)
      rw [mul_comm]
      exact hE
    rw [this]
    exact a.2
  exact s.2 (hJM hsJ)

theorem mem_spanIn_locE_of_isEtaleOverAt_contraction {A C : Subalgebra k E} {Q'' : Ideal C} (hQ'' : Q''.IsPrime)
    (hAC : IsEtaleOverAt A C (idealSet Q'')) {Q : Ideal A} (hQp : Q.IsPrime)
    (hQ : idealSet Q = idealSet Q'' ∩ (A : Set E)) {S : Set E} (hS : S ⊆ A) {x : E}
    (hx : x ∈ locE A Q) (hxS : x ∈ spanIn (locE C Q'') S) : x ∈ spanIn (locE A Q) S := by
  obtain ⟨hAC', g, hgC, hgQ, hle, hEt⟩ := hAC
  have hAR : A ≤ locE A Q := le_locE A Q
  have hCL : C ≤ locE C Q'' := le_locE C Q''
  have hnot : ∀ b : A, b ∉ Q → (⟨(b : E), hAC' b.2⟩ : C) ∉ Q'' := by
    intro b hb hb''
    apply hb
    have hbQ : (b : E) ∈ idealSet Q := by rw [hQ]; exact ⟨⟨_, hb'', rfl⟩, b.2⟩
    obtain ⟨b', hb', he⟩ := hbQ
    have : b' = b := Subtype.ext he
    rwa [← this]
  have hRL : locE A Q ≤ locE C Q'' := by
    show Algebra.adjoin k _ ≤ _
    rw [Algebra.adjoin_le_iff]
    rintro z (hz | ⟨b, hb, rfl⟩)
    · exact hCL (hAC' hz)
    · exact inv_mem_locE C Q'' _ (hnot b hb)
  have hgQ' : (⟨g, hgC⟩ : C) ∉ Q'' := fun h => hgQ ⟨_, h, rfl⟩
  have hC'L : awayE C g ≤ locE C Q'' := by
    show Algebra.adjoin k _ ≤ _
    rw [Algebra.adjoin_le_iff]
    rintro z (hz | hz)
    · exact hCL hz
    · rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact inv_mem_locE C Q'' _ hgQ'
  letI iAR : Algebra A (locE A Q) := (Subalgebra.inclusion hAR).toRingHom.toAlgebra
  letI iRL : Algebra (locE A Q) (locE C Q'') := (Subalgebra.inclusion hRL).toRingHom.toAlgebra
  letI iAL : Algebra A (locE C Q'') := (Subalgebra.inclusion (hAR.trans hRL)).toRingHom.toAlgebra
  letI iAC' : Algebra A (awayE C g) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  letI iC'L : Algebra (awayE C g) (locE C Q'') := (Subalgebra.inclusion hC'L).toRingHom.toAlgebra
  letI iCL : Algebra C (locE C Q'') := (Subalgebra.inclusion (le_locE C Q'')).toRingHom.toAlgebra
  have : IsScalarTower A (locE A Q) (locE C Q'') := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower A (awayE C g) (locE C Q'') := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.Etale A (awayE C g) := hEt
  have : Module.Flat A (awayE C g) := inferInstance
  have hlocC : IsLocalization.AtPrime (locE C Q'') Q'' := IdealDescent.locE_isLocalization C Q'' hQ''
  have hlocA : IsLocalization.AtPrime (locE A Q) Q := IdealDescent.locE_isLocalization A Q hQp
  have : IsLocalRing (locE C Q'') := IsLocalization.AtPrime.isLocalRing (locE C Q'') Q''
  have : IsLocalRing (locE A Q) := IsLocalization.AtPrime.isLocalRing (locE A Q) Q

  let P' : Ideal (awayE C g) := (IsLocalRing.maximalIdeal (locE C Q'')).comap (algebraMap (awayE C g) (locE C Q''))
  have hunit : ∀ b : C, b ∉ Q'' → IsUnit (algebraMap C (locE C Q'') b) := by
    intro b hb
    have h1 : (algebraMap C (locE C Q'') b) * ⟨(b : E)⁻¹, inv_mem_locE C Q'' b hb⟩ = 1 := by
      apply Subtype.ext
      show (b : E) * (b : E)⁻¹ = 1
      exact mul_inv_cancel₀ (coe_ne_zero_of_not_mem_ideal hb)
    exact IsUnit.of_mul_eq_one _ h1
  have hlocC' : IsLocalization P'.primeCompl (locE C Q'') := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, hy⟩
      by_contra hu
      exact hy ((IsLocalRing.mem_maximalIdeal _).mpr hu)
    · rintro ⟨z, hz⟩
      obtain ⟨a, b, hb, rfl⟩ := exists_eq_div_of_mem_locE C Q'' hQ'' hz
      have hbu : IsUnit (algebraMap C (locE C Q'') b) := hunit b hb
      refine ⟨(⟨(a : E), le_awayE C g a.2⟩, ⟨⟨(b : E), le_awayE C g b.2⟩, ?_⟩), ?_⟩
      · intro hmem
        have hm : algebraMap (awayE C g) (locE C Q'') ⟨(b : E), le_awayE C g b.2⟩ ∈
            IsLocalRing.maximalIdeal (locE C Q'') := hmem
        have heq : algebraMap (awayE C g) (locE C Q'') ⟨(b : E), le_awayE C g b.2⟩ =
            algebraMap C (locE C Q'') b := rfl
        rw [heq] at hm
        exact (IsLocalRing.mem_maximalIdeal _).mp hm hbu
      · apply Subtype.ext
        show (a : E) / (b : E) * (b : E) = (a : E)
        exact div_mul_cancel₀ _ (coe_ne_zero_of_not_mem_ideal hb)
    · intro x y h
      refine ⟨1, ?_⟩
      have : x = y := Subalgebra.inclusion_injective _ h
      rw [this]
  have : Module.Flat (awayE C g) (locE C Q'') := IsLocalization.flat _ P'.primeCompl
  have : Module.Flat A (locE C Q'') := Module.Flat.trans A (awayE C g) (locE C Q'')
  have : Module.Flat (locE A Q) (locE C Q'') :=
    (Module.flat_iff_of_isLocalization (locE A Q) Q.primeCompl (locE C Q'')).mpr inferInstance
  have : IsLocalHom (algebraMap (locE A Q) (locE C Q'')) := by
    refine ⟨fun r hr => ?_⟩
    obtain ⟨a, b, hb, hrab⟩ := exists_eq_div_of_mem_locE A Q hQp r.2
    have hb0 : (b : E) ≠ 0 := coe_ne_zero_of_not_mem_ideal hb
    by_cases ha : a ∈ Q
    · exfalso
      have haQ'' : (⟨(a : E), hAC' a.2⟩ : C) ∈ Q'' := by
        have haQ : (a : E) ∈ idealSet Q := ⟨a, ha, rfl⟩
        rw [hQ] at haQ
        obtain ⟨⟨a', ha', he⟩, _⟩ := haQ
        have : a' = ⟨(a : E), hAC' a.2⟩ := Subtype.ext he
        rwa [← this]
      have hm : algebraMap C (locE C Q'') ⟨(a : E), hAC' a.2⟩ ∈ IsLocalRing.maximalIdeal (locE C Q'') :=
        (IsLocalization.AtPrime.to_map_mem_maximal_iff (locE C Q'') Q'' _).mpr haQ''
      have hfr : algebraMap (locE A Q) (locE C Q'') r =
          algebraMap C (locE C Q'') ⟨(a : E), hAC' a.2⟩ *
            ⟨(b : E)⁻¹, hRL (inv_mem_locE A Q b hb)⟩ := by
        apply Subtype.ext
        show (r : E) = (a : E) * (b : E)⁻¹
        rw [hrab, div_eq_mul_inv]
      have : algebraMap (locE A Q) (locE C Q'') r ∈ IsLocalRing.maximalIdeal (locE C Q'') := by
        rw [hfr]
        exact Ideal.mul_mem_right _ _ hm
      exact (IsLocalRing.mem_maximalIdeal _).mp this hr
    · have ha0 : (a : E) ≠ 0 := coe_ne_zero_of_not_mem_ideal ha
      have hinv : (b : E) * (a : E)⁻¹ ∈ locE A Q :=
        (locE A Q).mul_mem (hAR b.2) (inv_mem_locE A Q a ha)
      refine IsUnit.of_mul_eq_one ⟨_, hinv⟩ ?_
      apply Subtype.ext
      show (r : E) * ((b : E) * (a : E)⁻¹) = 1
      rw [hrab]
      field_simp
  have : Module.FaithfullyFlat (locE A Q) (locE C Q'') := Module.FaithfullyFlat.of_flat_of_isLocalHom
  let I : Ideal (locE A Q) := Ideal.span {y : locE A Q | (y : E) ∈ S}
  have hmap : I.map (algebraMap (locE A Q) (locE C Q'')) = Ideal.span {z : locE C Q'' | (z : E) ∈ S} := by
    rw [Ideal.map_span]
    congr 1
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hz
      refine ⟨⟨(z : E), hAR (hS hz)⟩, hz, ?_⟩
      apply Subtype.ext
      rfl
  have hSL : S ⊆ (locE C Q'' : Set E) := fun y hy => hRL (hAR (hS hy))
  have h1 : (⟨x, hRL hx⟩ : locE C Q'') ∈ I.map (algebraMap (locE A Q) (locE C Q'')) := by
    rw [hmap]
    exact (mem_spanIn_iff_mem_ideal_span hSL (hRL hx)).mp hxS
  have h2 := Ideal.comap_map_eq_self_of_faithfullyFlat (B := locE C Q'') I
  have h3 : (⟨x, hx⟩ : locE A Q) ∈ I := by
    rw [← h2]
    exact h1
  exact (mem_spanIn_iff_mem_ideal_span (fun y hy => hAR (hS hy)) hx).mpr h3

end IdealDescent

end Foliation.AllRanks.Global.Stages

end

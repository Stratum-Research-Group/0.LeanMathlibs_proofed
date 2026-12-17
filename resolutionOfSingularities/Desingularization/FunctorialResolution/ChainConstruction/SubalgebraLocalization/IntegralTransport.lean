import Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization.AdjoinInverse
import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization

open Desingularization.FunctorialResolution.ChainConstruction

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

theorem adjoin_inverse_integrallyClosed (B : Subalgebra A K) (hB : ∀ z : K, IsIntegral B z → z ∈ B) {t : K} (ht : t ∈ B) (hu : IsUnit t) :
    ∀ z : K, IsIntegral (Algebra.adjoin A ((B : Set K) ∪ {Ring.inverse t})) z →
      z ∈ Algebra.adjoin A ((B : Set K) ∪ {Ring.inverse t}) := by
  intro z hz
  have hz' : z ∈ (integralClosure (Algebra.adjoin A ((B : Set K) ∪ {Ring.inverse t})) K).restrictScalars A := hz
  rw [← adjoin_inverse_integralClosure B ht hu] at hz'
  refine (Algebra.adjoin_mono ?_) hz'
  rintro y (hy | hy)
  · exact Or.inl (hB y hy)
  · exact Or.inr hy

theorem isIntegral_in_subalgebra {D L' : Subalgebra A K} (h : D ≤ L') {w : K} (hw : w ∈ L') (hi : IsIntegral D w) :
    letI : Algebra D L' := (Subalgebra.inclusion h).toAlgebra
    IsIntegral D (⟨w, hw⟩ : L') := by
  letI : Algebra D L' := (Subalgebra.inclusion h).toAlgebra
  obtain ⟨p, hp, hpw⟩ := hi
  refine ⟨p, hp, ?_⟩
  apply Subtype.val_injective
  have e := Polynomial.hom_eval₂ p (algebraMap D L') L'.val.toRingHom (⟨w, hw⟩ : L')
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val] at e
  change ((Polynomial.eval₂ (algebraMap D L') (⟨w, hw⟩ : L') p : L') : K) = ((0 : L') : K)
  rw [e]
  exact hpw

theorem exists_normalizedChart_transport {N : Type u} [CommRing N] (B : Subalgebra A K) (hB : ∀ z : K, IsIntegral B z → z ∈ B)
    (φ : N ≃+* B) (I : Ideal N) (j : N) (hju : IsUnit ((φ j : B) : K)) :
    ∃ ψ : Desingularization.FunctorialResolution.normalizedBlowupChart I j ≃+*
        _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) (B : Set K) ((fun y => ((φ y : B) : K)) '' (I : Set N)) ((φ j : B) : K),
      ∀ z, (ψ z : K) = IsLocalization.Away.lift (S := Localization.Away j) j
        (g := B.val.toRingHom.comp φ.toRingHom) hju (z : Localization.Away j) := by
  classical
  set Λ : Localization.Away j →+* K := IsLocalization.Away.lift (S := Localization.Away j) j
    (g := B.val.toRingHom.comp φ.toRingHom) hju with hΛdef
  have hΛ : ∀ y : N, Λ (algebraMap N _ y) = ((φ y : B) : K) := fun y => IsLocalization.lift_eq _ _
  have hu : IsUnit ((φ j : B) : K) := hju
  have hΛinv : Λ (IsLocalization.Away.invSelf j) = Ring.inverse ((φ j : B) : K) := by
    have h1 : ((φ j : B) : K) * Λ (IsLocalization.Away.invSelf j) = 1 := by
      rw [← hΛ, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    calc Λ (IsLocalization.Away.invSelf j)
        = (Ring.inverse ((φ j : B) : K) * ((φ j : B) : K)) * Λ (IsLocalization.Away.invSelf j) := by
          rw [Ring.inverse_mul_cancel _ hu, one_mul]
      _ = Ring.inverse ((φ j : B) : K) := by rw [mul_assoc, h1, mul_one]
  have hΛinj : Function.Injective Λ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨y, m⟩, hm⟩ := IsLocalization.surj (Submonoid.powers j) z
    have e := congrArg Λ hm
    rw [map_mul, hz, zero_mul, hΛ] at e
    have hy : y = 0 := φ.injective (Subtype.ext (by rw [map_zero]; exact e.symm))
    rw [hy, map_zero] at hm
    exact (IsLocalization.map_units (Localization.Away j) m).mul_left_eq_zero.1 hm
  set GI : Set K := (fun y => ((φ y : B) : K)) '' (I : Set N) with hGI
  set C := Desingularization.FunctorialResolution.FormalTubes.blowupChart I j with hC
  set D := Algebra.adjoin A ((B : Set K) ∪ (fun n => n * Ring.inverse ((φ j : B) : K)) '' GI) with hD
  have hCD : ∀ z ∈ C, Λ z ∈ D := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      rw [map_mul, hΛ, hΛinv]
      exact Algebra.subset_adjoin (Or.inr ⟨_, ⟨a, ha, rfl⟩, rfl⟩)
    | algebraMap r => rw [hΛ]; exact Algebra.subset_adjoin (Or.inl (φ r).2)
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  have hDC : ∀ w ∈ D, ∃ z ∈ C, Λ z = w := by
    intro w hw
    induction hw using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      · refine ⟨algebraMap N _ (φ.symm ⟨x, hx⟩), Subalgebra.algebraMap_mem _ _, ?_⟩
        rw [hΛ, RingEquiv.apply_symm_apply]
      · refine ⟨algebraMap N _ a * IsLocalization.Away.invSelf j, Algebra.subset_adjoin ⟨a, ha, rfl⟩, ?_⟩
        rw [map_mul, hΛ, hΛinv]
    | algebraMap r =>
      refine ⟨algebraMap N _ (φ.symm ⟨_, B.algebraMap_mem r⟩), Subalgebra.algebraMap_mem _ _, ?_⟩
      rw [hΛ, RingEquiv.apply_symm_apply]
    | add x y _ _ hx hy =>
      obtain ⟨z₁, hz₁, rfl⟩ := hx
      obtain ⟨z₂, hz₂, rfl⟩ := hy
      exact ⟨z₁ + z₂, add_mem hz₁ hz₂, map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨z₁, hz₁, rfl⟩ := hx
      obtain ⟨z₂, hz₂, rfl⟩ := hy
      exact ⟨z₁ * z₂, mul_mem hz₁ hz₂, map_mul _ _ _⟩
  have fwd : ∀ z : Localization.Away j, IsIntegral C z → IsIntegral D (Λ z) := by
    intro z hz
    let f : C →+* D := (Λ.comp C.val.toRingHom).codRestrict D (fun x => hCD x x.2)
    exact IsIntegral.map_of_comp_eq f Λ (RingHom.ext fun _ => rfl) hz
  set L' := Algebra.adjoin A ((B : Set K) ∪ {Ring.inverse ((φ j : B) : K)}) with hL'
  have hinvL' : Ring.inverse ((φ j : B) : K) ∈ L' := Algebra.subset_adjoin (Or.inr rfl)
  have hDL' : D ≤ L' := by
    rw [hD, Algebra.adjoin_le_iff]
    rintro x (hx | ⟨_, ⟨a, _, rfl⟩, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · exact mul_mem (Algebra.subset_adjoin (Or.inl (φ a).2)) hinvL'
  have ΛL' : ∀ z, Λ z ∈ L' := by
    intro z
    obtain ⟨⟨y, ⟨m, n, hn⟩⟩, hm⟩ := IsLocalization.surj (Submonoid.powers j) z
    have e := congrArg Λ hm
    rw [map_mul, hΛ, hΛ] at e
    simp only at e hn
    rw [← hn, map_pow, Subalgebra.coe_pow] at e
    have hz : Λ z = ((φ y : B) : K) * Ring.inverse ((φ j : B) : K) ^ n := by
      rw [← e, mul_assoc, pow_mul_inverse_pow hu n, mul_one]
    rw [hz]
    exact mul_mem (Algebra.subset_adjoin (Or.inl (φ y).2)) (pow_mem hinvL' n)
  have hsurjL' : ∀ w ∈ L', ∃ z, Λ z = w := by
    intro w hw
    obtain ⟨b, hb, n, rfl⟩ := exists_eq_mul_inverse_pow B (φ j).2 hu hw
    refine ⟨algebraMap N _ (φ.symm ⟨b, hb⟩) * IsLocalization.Away.invSelf j ^ n, ?_⟩
    rw [map_mul, map_pow, hΛ, hΛinv, RingEquiv.apply_symm_apply]
  letI : Algebra D L' := (Subalgebra.inclusion hDL').toAlgebra
  haveI : IsScalarTower D L' K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have bwd : ∀ w : K, IsIntegral D w → ∃ z, IsIntegral C z ∧ Λ z = w := by
    intro w hw
    have hwL' : w ∈ L' := adjoin_inverse_integrallyClosed B hB (φ j).2 hu w (IsIntegral.tower_top (A := L') hw)
    let e : Localization.Away j ≃+* L' := RingEquiv.ofBijective (Λ.codRestrict L' ΛL')
      ⟨fun x y h => hΛinj (congrArg Subtype.val h), fun ⟨w, hw⟩ => by
        obtain ⟨z, hz⟩ := hsurjL' w hw; exact ⟨z, Subtype.ext hz⟩⟩
    have he : ∀ z, ((e z : L') : K) = Λ z := fun _ => rfl
    let eC : C ≃+* D := RingEquiv.ofBijective ((Λ.comp C.val.toRingHom).codRestrict D (fun x => hCD x x.2))
      ⟨fun x y h => Subtype.ext (hΛinj (congrArg Subtype.val h)), fun ⟨w, hw⟩ => by
        obtain ⟨z, hz, hzw⟩ := hDC w hw; exact ⟨⟨z, hz⟩, Subtype.ext hzw⟩⟩
    have heC : ∀ x, ((eC x : D) : K) = Λ x := fun _ => rfl
    have hcomp : (algebraMap C (Localization.Away j)).comp eC.symm.toRingHom =
        e.symm.toRingHom.comp (algebraMap D L') := by
      refine RingHom.ext fun d => e.injective (Subtype.ext ?_)
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
      rw [he]
      change Λ ((eC.symm d : C) : Localization.Away j) = (d : K)
      rw [← heC, RingEquiv.apply_symm_apply]
    have hint := IsIntegral.map_of_comp_eq eC.symm.toRingHom e.symm.toRingHom hcomp
      (isIntegral_in_subalgebra hDL' hwL' hw)
    refine ⟨e.symm ⟨w, hwL'⟩, hint, ?_⟩
    rw [← he, RingEquiv.apply_symm_apply]
  let F : Desingularization.FunctorialResolution.normalizedBlowupChart I j →+* _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) (B : Set K) GI ((φ j : B) : K) :=
    (Λ.comp (Desingularization.FunctorialResolution.normalizedBlowupChart I j).val.toRingHom).codRestrict _ (fun z => (fwd z z.2 : Λ z ∈ _))
  refine ⟨RingEquiv.ofBijective F ⟨fun x y h => Subtype.ext (hΛinj (congrArg Subtype.val h)), fun w => ?_⟩,
    fun _ => rfl⟩
  obtain ⟨z, hz, hzw⟩ := bwd w w.2
  exact ⟨⟨z, hz⟩, Subtype.ext hzw⟩

theorem isIntegral_transport {R₁ R₂ L₀ L₁ : Type u} [CommRing R₁] [CommRing R₂] [CommRing L₀] [CommRing L₁]
    [Algebra R₁ L₀] [Algebra R₂ L₁] (C : Subalgebra R₁ L₀) (D : Subalgebra R₂ L₁) (E : L₀ ≃+* L₁)
    (hCD : ∀ z ∈ C, E z ∈ D) (hDC : ∀ w ∈ D, ∃ z ∈ C, E z = w) (z : L₀) :
    IsIntegral C z ↔ IsIntegral D (E z) := by
  let eC : C ≃+* D := RingEquiv.ofBijective ((E.toRingHom.comp C.val.toRingHom).codRestrict D (fun x => hCD x x.2))
    ⟨fun x y h => Subtype.ext (E.injective (congrArg Subtype.val h)), fun ⟨w, hw⟩ => by
      obtain ⟨z, hz, hzw⟩ := hDC w hw; exact ⟨⟨z, hz⟩, Subtype.ext hzw⟩⟩
  have heC : ∀ x, ((eC x : D) : L₁) = E x := fun _ => rfl
  constructor
  · intro h
    exact IsIntegral.map_of_comp_eq eC.toRingHom E.toRingHom (RingHom.ext fun _ => rfl) h
  · intro h
    have hc : (algebraMap C L₀).comp eC.symm.toRingHom = E.symm.toRingHom.comp (algebraMap D L₁) := by
      refine RingHom.ext fun d => E.injective ?_
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
      change E ((eC.symm d : C) : L₀) = (d : L₁)
      rw [← heC, RingEquiv.apply_symm_apply]
    have := IsIntegral.map_of_comp_eq eC.symm.toRingHom E.symm.toRingHom hc h
    rwa [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply] at this

theorem normalizedBlowup_integrallyClosed (X G : Set K) (g : K) : ∀ z : K, IsIntegral (_root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) X G g) z → z ∈ _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) X G g := by
  intro z hz
  have h1 : IsIntegral (integralClosure (Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G)) K) z := hz
  have h2 : z ∈ integralClosure (integralClosure (Algebra.adjoin A (X ∪ (fun n => n * Ring.inverse g) '' G)) K) K := h1
  rw [integralClosure_idem] at h2
  obtain ⟨w, rfl⟩ := Algebra.mem_bot.1 h2
  exact w.2

end Desingularization.FunctorialResolution.ChainConstruction.SubalgebraLocalization

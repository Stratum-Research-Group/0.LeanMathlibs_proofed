import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.FiniteTypeLogResolutionDefs
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupExistence
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

namespace IrreducibleSupportSeparation

theorem exists_mul_mem_span_of_sup_mul_eq_span {R : Type*} [CommRing R] (D : R → Prop) (hD1 : D 1)
    (hDadd : ∀ x y, D (x + y) → D x ∨ D y) {A B K : Ideal R} {f : R}
    (hf : f ∈ nonZeroDivisors R) (h : (A ⊔ B) * K = Ideal.span {f}) :
    (∃ x ∈ A, ∃ s, D s ∧ ∀ b ∈ B, s * b ∈ Ideal.span {x}) ∨
      (∃ x ∈ B, ∃ s, D s ∧ ∀ a ∈ A, s * a ∈ Ideal.span {x}) := by
  by_contra hne
  rw [not_or] at hne
  obtain ⟨h1, h2⟩ := hne
  have hcancel : ∀ x y : R, f * x = f * y → x = y := fun x y hxy => by
    have : f * (x - y) = 0 := by rw [mul_sub, hxy, sub_self]
    exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hf).1 _ this)
  have mem : ∀ y ∈ A ⊔ B, ∀ n ∈ K, ∃ t, y * n = f * t := fun y hy n hn => by
    have : y * n ∈ Ideal.span {f} := by rw [← h]; exact Ideal.mul_mem_mul hy hn
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp this
    exact ⟨t, by rw [← ht, mul_comm]⟩
  have key : ∀ z ∈ (A ⊔ B) * K, ∃ u, ¬ D u ∧ z = f * u := by
    intro z hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro m hm n hn
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hm
      obtain ⟨u, hu⟩ := mem a (Ideal.mem_sup_left ha) n hn
      obtain ⟨v, hv⟩ := mem b (Ideal.mem_sup_right hb) n hn
      have hu' : ¬ D u := fun hDu => h1 ⟨a, ha, u, hDu, fun b' hb' => by
        obtain ⟨t, ht⟩ := mem b' (Ideal.mem_sup_right hb') n hn
        have : u * b' = a * t := hcancel _ _ (by
          calc f * (u * b') = (f * u) * b' := by ring
            _ = a * n * b' := by rw [hu]
            _ = a * (b' * n) := by ring
            _ = a * (f * t) := by rw [ht]
            _ = f * (a * t) := by ring)
        rw [this]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self a)⟩
      have hv' : ¬ D v := fun hDv => h2 ⟨b, hb, v, hDv, fun a' ha' => by
        obtain ⟨t, ht⟩ := mem a' (Ideal.mem_sup_left ha') n hn
        have : v * a' = b * t := hcancel _ _ (by
          calc f * (v * a') = (f * v) * a' := by ring
            _ = b * n * a' := by rw [hv]
            _ = b * (a' * n) := by ring
            _ = b * (f * t) := by rw [ht]
            _ = f * (b * t) := by ring)
        rw [this]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self b)⟩
      exact ⟨u + v, fun hD => (hDadd u v hD).elim hu' hv', by rw [add_mul, hu, hv, mul_add]⟩
    · rintro x y ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
      exact ⟨u + v, fun hD => (hDadd u v hD).elim hu hv, by rw [mul_add]⟩
  obtain ⟨u, hu, hfu⟩ := key f (by rw [h]; exact Ideal.mem_span_singleton_self f)
  have : (1 : R) = u := hcancel _ _ (by rw [mul_one]; exact hfu)
  exact hu (this ▸ hD1)

theorem false_of_specializes_of_isLocallyGenerated_sup_mul {W : Scheme.{u}} (A B K : W.IdealSheafData)
    (hc : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((A ⊔ B) * K)) (w η₁ η₂ : W) (h₁ : η₁ ⤳ w) (h₂ : η₂ ⤳ w)
    (hA₁ : η₁ ∈ A.support) (hB₁ : η₁ ∉ B.support) (hB₂ : η₂ ∈ B.support) (hA₂ : η₂ ∉ A.support) :
    False := by
  obtain ⟨U, f, hwU, hf, hU⟩ := hc w
  have hU' : (A.ideal U ⊔ B.ideal U) * K.ideal U = Ideal.span {f} := hU
  have hD1 : w ∈ W.basicOpen (1 : Γ(W, U.1)) := by rw [Scheme.basicOpen_one]; exact hwU
  have hDadd : ∀ x y : Γ(W, U.1), w ∈ W.basicOpen (x + y) → w ∈ W.basicOpen x ∨ w ∈ W.basicOpen y := by
    intro x y hxy
    rw [Scheme.mem_basicOpen (x := w) (hx := hwU), map_add] at hxy
    rw [Scheme.mem_basicOpen (x := w) (hx := hwU), Scheme.mem_basicOpen (x := w) (hx := hwU)]
    exact IsLocalRing.isUnit_or_isUnit_of_isUnit_add hxy
  have side : ∀ (P Q : W.IdealSheafData) (η : W), η ⤳ w → η ∈ P.support → η ∉ Q.support →
      ∀ x ∈ P.ideal U, ∀ s : Γ(W, U.1), w ∈ W.basicOpen s → (∀ b ∈ Q.ideal U, s * b ∈ Ideal.span {x}) → False := by
    intro P Q η hη hP hQ x hx s hs hsb
    have hηs : η ∈ W.basicOpen s := hη.mem_open (W.basicOpen s).isOpen hs
    have hηU : η ∈ U.1 := W.basicOpen_le s hηs
    have hηx : η ∉ W.basicOpen x :=
      (Scheme.mem_zeroLocus_iff W _ _).mp ((Scheme.IdealSheafData.mem_support_iff_of_mem hηU).mp hP) x hx
    apply hQ
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem hηU, Scheme.mem_zeroLocus_iff]
    intro b hb hηb
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (hsb b hb)
    have hsb' : η ∈ W.basicOpen (s * b) := by rw [Scheme.basicOpen_mul]; exact ⟨hηs, hηb⟩
    rw [← ht, Scheme.basicOpen_mul] at hsb'
    exact hηx hsb'.2
  rcases exists_mul_mem_span_of_sup_mul_eq_span (fun s : Γ(W, U.1) => w ∈ W.basicOpen s) hD1 hDadd hf hU' with
    ⟨x, hx, s, hs, hsb⟩ | ⟨x, hx, s, hs, hsa⟩
  · exact side A B η₁ h₁ hA₁ hB₁ x hx s hs hsb
  · exact side B A η₂ h₂ hB₂ hA₂ x hx s hs hsa

theorem exists_lift_specializes_of_not_mem_support {Y W : Scheme.{u}} (ρ : W ⟶ Y) (a : Y.IdealSheafData) (hb : Desingularization.Blowup.IsBlowupAlongIdealSheaf ρ a)
    (ξ : Y) (hξ : ξ ∉ a.support) :
    ∃ ξ' : W, ρ.base ξ' = ξ ∧ ∀ η : W, ρ.base η ∉ a.support → ξ ⤳ ρ.base η → ξ' ⤳ η := by
  have : IsIso (ρ ∣_ a.support.compl) := Desingularization.Blowup.blowupIsIsoOffCenter _ _ ρ a hb
  let e := asIso (ρ ∣_ a.support.compl)
  let ξ₀ : ((a.support.compl : Y.Opens) : Scheme.{u}) := (⟨ξ, hξ⟩ : (a.support.compl : Y.Opens))
  have he : ∀ x, (e.hom.base x).1 = ρ.base x.1 := fun x => morphismRestrict_base_coe ρ _ x
  refine ⟨(e.inv.base ξ₀).1, ?_, ?_⟩
  · rw [← he, Scheme.inv_hom_apply]
  · intro η hη hs
    let η₀ : ((ρ ⁻¹ᵁ a.support.compl : W.Opens) : Scheme.{u}) := (⟨η, hη⟩ : (ρ ⁻¹ᵁ a.support.compl : W.Opens))
    have h0 : e.hom.base η₀ = (⟨ρ.base η, hη⟩ : (a.support.compl : Y.Opens)) := Subtype.ext (he η₀)
    have hs0 : ξ₀ ⤳ e.hom.base η₀ := by
      rw [h0]; exact Topology.IsInducing.subtypeVal.specializes_iff.mp hs
    have hs1 := hs0.map e.inv.continuous
    rw [Scheme.hom_inv_apply] at hs1
    exact hs1.map continuous_subtype_val

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.isLocallyIrreducibleAtOfBlowup : IsLocallyIrreducibleAtOfBlowup.{u} := by
  intro Y W ρ a hb Z C haZ w hs η₁ η₂ hm₁ hm₂ hs₁ hs₂
  obtain ⟨η, hη, hη₁, hη₂⟩ := hs (ρ.base η₁) (ρ.base η₂) hm₁ hm₂ (hs₁.map ρ.continuous) (hs₂.map ρ.continuous)
  have hna : ∀ y, y ∉ Z → y ∉ a.support := fun y hy hya => hy (haZ hya)
  obtain ⟨ξ, hξ, hl⟩ := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.IrreducibleSupportSeparation.exists_lift_specializes_of_not_mem_support ρ a hb η (hna η hη.2)
  refine ⟨ξ, ?_, hl η₁ (hna _ hm₁.2) hη₁, hl η₂ (hna _ hm₂.2) hη₂⟩
  show ρ.base ξ ∈ C \ Z
  rw [hξ]; exact hη

theorem exists_finset_isIrreducible_maximal_cover {X : Type*} [TopologicalSpace X] [NoetherianSpace X] (T : Closeds X) :
    ∃ K : Finset (Closeds X), (∀ H ∈ K, IsIrreducible (H : Set X)) ∧ (∀ H ∈ K, (H : Set X) ⊆ T) ∧
      (∀ y ∈ (T : Set X), ∃ H ∈ K, y ∈ H) ∧ ∀ H ∈ K, ∀ H' ∈ K, H ≤ H' → H = H' := by
  classical
  obtain ⟨S, hSi, hST⟩ := NoetherianSpace.exists_finset_irreducible T
  have hmem : ∀ y, y ∈ (T : Set X) ↔ ∃ H ∈ S, y ∈ H := by
    intro y
    rw [hST]
    induction S using Finset.induction_on with
    | empty => simp
    | insert b S hb ih => simp [Finset.sup_insert]
  refine ⟨S.filter fun H => ∀ H' ∈ S, H ≤ H' → H = H', fun H hH => ?_, fun H hH y hy => ?_, fun y hy => ?_,
    fun H hH H' hH' hle => ?_⟩
  · exact hSi ⟨H, (Finset.mem_filter.mp hH).1⟩
  · exact (hmem y).2 ⟨H, (Finset.mem_filter.mp hH).1, hy⟩
  · obtain ⟨H, hH, hyH⟩ := (hmem y).1 hy
    obtain ⟨H', hle, hmax⟩ := Finset.exists_le_maximal S hH
    refine ⟨H', Finset.mem_filter.mpr ⟨hmax.1, fun H'' hH'' hle' => le_antisymm hle' (hmax.2 hH'' hle')⟩, hle hyH⟩
  · exact (Finset.mem_filter.mp hH).2 H' (Finset.mem_filter.mp hH').1 hle

theorem isGenericPoint_mem_diff_of_closure_diff {Y : Scheme.{u}} (Z : Set Y) (hZ : IsClosed Z) (C : Closeds Y) (K : Finset (Closeds Y))
    (hK2 : ∀ H ∈ K, (H : Set Y) ⊆ closure ((C : Set Y) \ Z))
    (hKCoversClosure : ∀ y ∈ closure ((C : Set Y) \ Z), ∃ H ∈ K, y ∈ H) (hKAntichain : ∀ H ∈ K, ∀ H' ∈ K, H ≤ H' → H = H')
    (hK1 : ∀ H ∈ K, IsIrreducible (H : Set Y))
    (H : Closeds Y) (hH : H ∈ K) (ξ : Y) (hξ : IsGenericPoint ξ (H : Set Y)) : ξ ∈ (C : Set Y) \ Z := by
  classical
  refine ⟨closure_minimal Set.sdiff_subset C.isClosed (hK2 H hH hξ.mem), fun hξZ => ?_⟩
  have hHZ : (H : Set Y) ⊆ Z := by
    rw [← isGenericPoint_def.mp hξ]; exact closure_minimal (Set.singleton_subset_iff.mpr hξZ) hZ
  have hsub : closure ((C : Set Y) \ Z) ⊆ ⋃ H' ∈ K.erase H, (H' : Set Y) := by
    refine closure_minimal (fun y hy => ?_) (isClosed_biUnion_finset fun H' _ => H'.isClosed)
    obtain ⟨H', hH', hyH'⟩ := hKCoversClosure y (subset_closure hy)
    have hne : H' ≠ H := fun h => hy.2 (hHZ (h ▸ hyH'))
    exact Set.mem_iUnion₂.mpr ⟨H', Finset.mem_erase.mpr ⟨hne, hH'⟩, hyH'⟩
  obtain ⟨z, hz, hHz⟩ := isIrreducible_iff_sUnion_isClosed.mp (hK1 H hH)
    ((K.erase H).image fun H' : Closeds Y => (H' : Set Y))
    (fun z hz => by obtain ⟨H', -, rfl⟩ := Finset.mem_image.mp hz; exact H'.isClosed)
    (fun y hy => by
      obtain ⟨H', hH', hyH'⟩ := Set.mem_iUnion₂.mp (hsub (hK2 H hH hy))
      exact Set.mem_sUnion.mpr ⟨_, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hH'), hyH'⟩)
  obtain ⟨H', hH', rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨hne, hH'K⟩ := Finset.mem_erase.mp hH'
  exact hne (hKAntichain H hH H' hH'K fun x hx => hHz hx).symm

theorem eq_of_isLocallyIrreducibleAt {Y : Scheme.{u}} (Z : Set Y) (C : Closeds Y) (K : Finset (Closeds Y))
    (hKCoversClosure : ∀ y ∈ closure ((C : Set Y) \ Z), ∃ H ∈ K, y ∈ H) (hKAntichain : ∀ H ∈ K, ∀ H' ∈ K, H ≤ H' → H = H')
    (hK1 : ∀ H ∈ K, IsIrreducible (H : Set Y))
    (hgen : ∀ H ∈ K, ∀ ξ : Y, IsGenericPoint ξ (H : Set Y) → ξ ∈ (C : Set Y) \ Z)
    (y : Y) (hy : IsLocallyIrreducibleAt Y Z (C : Set Y) y) (H : Closeds Y) (hH : H ∈ K) (H' : Closeds Y) (hH' : H' ∈ K)
    (h1 : y ∈ H) (h2 : y ∈ H') : H = H' := by
  have g1 := (hK1 H hH).isGenericPoint_genericPoint H.isClosed
  have g2 := (hK1 H' hH').isGenericPoint_genericPoint H'.isClosed
  obtain ⟨η, hη, hη1, hη2⟩ := hy _ _ (hgen H hH _ g1) (hgen H' hH' _ g2) (g1.specializes h1) (g2.specializes h2)
  obtain ⟨H'', hH'', hηH''⟩ := hKCoversClosure η (subset_closure hη)
  have hcl : closure {η} ⊆ (H'' : Set Y) := closure_minimal (Set.singleton_subset_iff.mpr hηH'') H''.isClosed
  have e1 : H = H'' := hKAntichain H hH H'' hH'' fun x hx =>
    hcl ((specializes_iff_closure_subset.mp hη1) (by rw [isGenericPoint_def.mp g1]; exact hx))
  have e2 : H' = H'' := hKAntichain H' hH' H'' hH'' fun x hx =>
    hcl ((specializes_iff_closure_subset.mp hη2) (by rw [isGenericPoint_def.mp g2]; exact hx))
  rw [e1, e2]

theorem mem_support_prod_iff {Y : Scheme.{u}} {ι : Type*} (P : Finset ι) (F : ι → Y.IdealSheafData) (y : Y) :
    y ∈ (∏ q ∈ P, F q).support ↔ ∃ q ∈ P, y ∈ (F q).support := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    show y ∈ (⊤ : Y.IdealSheafData).support ↔ _
    rw [Scheme.IdealSheafData.support_top, ← SetLike.mem_coe, TopologicalSpace.Closeds.coe_bot]
    simp
  | insert b P hb ih =>
    rw [Finset.prod_insert hb, Scheme.IdealSheafData.support_mul, ← SetLike.mem_coe,
      TopologicalSpace.Closeds.coe_sup, Set.mem_union, SetLike.mem_coe, SetLike.mem_coe, ih]
    simp

theorem mem_support_vanishingIdeal_sup_iff {Y : Scheme.{u}} (H H' : Closeds Y) (y : Y) :
    y ∈ (Scheme.IdealSheafData.vanishingIdeal H ⊔ Scheme.IdealSheafData.vanishingIdeal H').support ↔
      y ∈ H ∧ y ∈ H' := by
  rw [Scheme.IdealSheafData.support_sup]
  simp [← SetLike.mem_coe]

theorem mem_support_comap_vanishingIdeal_iff {Y W : Scheme.{u}} (ρ : W ⟶ Y) (H : Closeds Y) (η : W) :
    η ∈ ((Scheme.IdealSheafData.vanishingIdeal H).comap ρ).support ↔ ρ.base η ∈ H := by
  rw [Scheme.IdealSheafData.support_comap]
  simp [← SetLike.mem_coe]

end IrreducibleSupportSeparation

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.IrreducibleSupportSeparation in
theorem existsBlowupIsLocallyIrreducibleAt : ExistsBlowupIsLocallyIrreducibleAt.{u} := by
  classical
  intro Y _ Z hZ c C hC
  have hex := fun j : Fin c => exists_finset_isIrreducible_maximal_cover (⟨closure ((C j : Set Y) \ Z), isClosed_closure⟩ : Closeds Y)
  choose K hK1 hK2 hKCoversClosure hKAntichain using hex
  have hgen : ∀ j, ∀ H ∈ K j, ∀ ξ : Y, IsGenericPoint ξ (H : Set Y) → ξ ∈ (C j : Set Y) \ Z :=
    fun j => isGenericPoint_mem_diff_of_closure_diff Z hZ (C j) (K j) (hK2 j) (hKCoversClosure j) (hKAntichain j) (hK1 j)
  have huniq : ∀ j y, IsLocallyIrreducibleAt Y Z (C j) y → ∀ H ∈ K j, ∀ H' ∈ K j, y ∈ H → y ∈ H' → H = H' :=
    fun j => eq_of_isLocallyIrreducibleAt Z (C j) (K j) (hKCoversClosure j) (hKAntichain j) (hK1 j) (hgen j)
  let P : Finset (Closeds Y × Closeds Y) :=
    Finset.univ.biUnion fun j => (K j ×ˢ K j).filter fun q => q.1 ≠ q.2
  have hP : ∀ q, q ∈ P ↔ ∃ j, q.1 ∈ K j ∧ q.2 ∈ K j ∧ q.1 ≠ q.2 := by
    intro q; simp [P, and_assoc]
  let F : Closeds Y × Closeds Y → Y.IdealSheafData := fun q =>
    Scheme.IdealSheafData.vanishingIdeal q.1 ⊔ Scheme.IdealSheafData.vanishingIdeal q.2
  let a : Y.IdealSheafData := ∏ q ∈ P, F q
  have hbad : ∀ y, y ∈ a.support → ∃ j, ¬ IsLocallyIrreducibleAt Y Z (C j) y := by
    intro y hy
    obtain ⟨q, hq, hyq⟩ := (mem_support_prod_iff P F y).1 hy
    obtain ⟨h1, h2⟩ := (mem_support_vanishingIdeal_sup_iff q.1 q.2 y).1 hyq
    obtain ⟨j, hq1, hq2, hne⟩ := (hP q).1 hq
    exact ⟨j, fun hs => hne (huniq j y hs _ hq1 _ hq2 h1 h2)⟩
  have haZ : (a.support : Set Y) ⊆ Z := fun y hy => by
    by_contra hyZ
    obtain ⟨j, hj⟩ := hbad y hy
    exact hj (hC j y hyZ)
  have hna : ∀ y, y ∉ Z → y ∉ a.support := fun y hy hya => hy (haZ hya)
  obtain ⟨W, ρ, hρ⟩ := Desingularization.Blowup.exists_isBlowupAlongIdealSheaf Y a
  refine ⟨a, W, ρ, hρ, haZ, fun y hy ha => ?_, fun j w => ?_⟩
  · obtain ⟨j, hj⟩ := hbad y ha
    exact hj (hy j)
  intro η₁ η₂ hm₁ hm₂ hs₁ hs₂
  obtain ⟨H₁, hH₁, hy₁⟩ := hKCoversClosure j _ (subset_closure hm₁)
  obtain ⟨H₂, hH₂, hy₂⟩ := hKCoversClosure j _ (subset_closure hm₂)
  by_cases hH : H₁ = H₂
  · subst hH
    have hξ := (hK1 j H₁ hH₁).isGenericPoint_genericPoint H₁.isClosed
    have hξm := hgen j H₁ hH₁ _ hξ
    obtain ⟨ξ', hξ', hl⟩ := exists_lift_specializes_of_not_mem_support ρ a hρ _ (hna _ hξm.2)
    refine ⟨ξ', ?_, hl η₁ (hna _ hm₁.2) (hξ.specializes hy₁), hl η₂ (hna _ hm₂.2) (hξ.specializes hy₂)⟩
    show ρ.base ξ' ∈ (C j : Set Y) \ Z
    rw [hξ']; exact hξm
  · exfalso
    have hq : (H₁, H₂) ∈ P := (hP _).2 ⟨j, hH₁, hH₂, hH⟩
    have hfac : a = F (H₁, H₂) * ∏ q ∈ P.erase (H₁, H₂), F q := (Finset.mul_prod_erase P F hq).symm
    have hsup : (F (H₁, H₂)).comap ρ = (Scheme.IdealSheafData.vanishingIdeal H₁).comap ρ ⊔
        (Scheme.IdealSheafData.vanishingIdeal H₂).comap ρ := (Scheme.IdealSheafData.map_gc ρ).l_sup
    have hcomap : a.comap ρ = ((Scheme.IdealSheafData.vanishingIdeal H₁).comap ρ ⊔
        (Scheme.IdealSheafData.vanishingIdeal H₂).comap ρ) * (∏ q ∈ P.erase (H₁, H₂), F q).comap ρ := by
      rw [hfac, Scheme.IdealSheafData.comap_mul, hsup]
    have hcart := hρ.1
    rw [hcomap] at hcart
    have n12 : ρ.base η₁ ∉ H₂ := fun h => hH (huniq j _ (hC j _ hm₁.2) _ hH₁ _ hH₂ hy₁ h)
    have n21 : ρ.base η₂ ∉ H₁ := fun h => hH (huniq j _ (hC j _ hm₂.2) _ hH₁ _ hH₂ h hy₂)
    exact false_of_specializes_of_isLocallyGenerated_sup_mul _ _ _ hcart w η₁ η₂ hs₁ hs₂ ((mem_support_comap_vanishingIdeal_iff ρ H₁ η₁).2 hy₁)
      (fun h => n12 ((mem_support_comap_vanishingIdeal_iff ρ H₂ η₁).1 h)) ((mem_support_comap_vanishingIdeal_iff ρ H₂ η₂).2 hy₂)
      (fun h => n21 ((mem_support_comap_vanishingIdeal_iff ρ H₁ η₂).1 h))

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

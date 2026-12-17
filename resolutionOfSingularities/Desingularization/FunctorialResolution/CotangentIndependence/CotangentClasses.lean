import Desingularization.FunctorialResolution.RegularityUnderFlatMaps.ClosedFiberCriterion
import Mathlib
namespace Desingularization.FunctorialResolution.CotangentIndependence.CotangentClasses
open IsLocalRing

universe u

section

noncomputable def _root_.Desingularization.FunctorialResolution.CotangentIndependence.cotangentClass {A : Type u} [CommRing A] [IsLocalRing A] (a : A) (ha : a ∈ maximalIdeal A) :
    CotangentSpace A :=
  (maximalIdeal A).toCotangent ⟨a, ha⟩

theorem _root_.Desingularization.FunctorialResolution.CotangentIndependence.cotangentClass_sum {A : Type u} [CommRing A] [IsLocalRing A] {N : Type} [Fintype N] (a : N → A)
    (ha : ∀ n, a n ∈ maximalIdeal A) (c : N → A) (hs : ∑ n, c n * a n ∈ maximalIdeal A) :
    _root_.Desingularization.FunctorialResolution.CotangentIndependence.cotangentClass (∑ n, c n * a n) hs = ∑ n, (IsLocalRing.residue A (c n)) • _root_.Desingularization.FunctorialResolution.CotangentIndependence.cotangentClass (a n) (ha n) := by
  have h1 : (⟨∑ n, c n * a n, hs⟩ : maximalIdeal A) = ∑ n, c n • (⟨a n, ha n⟩ : maximalIdeal A) := by
    apply Subtype.ext
    simp [smul_eq_mul]
  unfold _root_.Desingularization.FunctorialResolution.CotangentIndependence.cotangentClass
  rw [h1, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [LinearMap.map_smul]
  exact (algebraMap_smul (ResidueField A) (c n) _).symm

theorem _root_.Desingularization.FunctorialResolution.CotangentIndependence.coeff_mem_maximalIdeal_of_sum_mem_sq {B : Type u} [CommRing B] [IsRegularLocalRing B] {m : ℕ} (z : Fin m → B)
    (hz : Ideal.span (Set.range z) = maximalIdeal B) (hdim : ringKrullDim B = m) (c : Fin m → B)
    (hc : ∑ i, c i * z i ∈ maximalIdeal B ^ 2) : ∀ i, c i ∈ maximalIdeal B := by
  classical
  have hzm : ∀ i, z i ∈ maximalIdeal B := fun i => hz ▸ Ideal.subset_span ⟨i, rfl⟩
  let v : Fin m → CotangentSpace B := fun i => _root_.Desingularization.FunctorialResolution.CotangentIndependence.cotangentClass (z i) (hzm i)
  have hfin : Module.finrank (ResidueField B) (CotangentSpace B) = m := by
    have h1 := (IsRegularLocalRing.iff_finrank_cotangentSpace B).mp inferInstance
    rw [hdim] at h1
    exact_mod_cast h1
  have hspan : ⊤ ≤ Submodule.span (ResidueField B) (Set.range v) := by
    have hW := (_root_.Desingularization.FunctorialResolution.RegularityUnderFlatMaps.span_eq_maximalIdeal_iff_cotangent_span (Finset.univ.image z) (by simpa using hzm)).mp
      (by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact hz)
    rw [← hW]
    apply le_of_eq
    congr 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [Set.mem_setOf_eq, Finset.mem_image, Finset.mem_univ, true_and] at hx
      obtain ⟨i, hi⟩ := hx
      exact ⟨i, by simp only [v, _root_.Desingularization.FunctorialResolution.CotangentIndependence.cotangentClass]; congr 1; exact Subtype.ext hi⟩
    · rintro ⟨i, rfl⟩
      exact ⟨⟨z i, hzm i⟩, by simp, rfl⟩
  have hli : LinearIndependent (ResidueField B) v :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan (by simp [hfin])
  have hsm : ∑ i, c i * z i ∈ maximalIdeal B := by
    have : maximalIdeal B ^ 2 ≤ maximalIdeal B := Ideal.pow_le_self (by norm_num)
    exact this hc
  have h0 : ∑ i, (IsLocalRing.residue B (c i)) • v i = 0 := by
    rw [← _root_.Desingularization.FunctorialResolution.CotangentIndependence.cotangentClass_sum z hzm c hsm]
    exact (Ideal.toCotangent_eq_zero _ _).mpr hc
  intro i
  have := (Fintype.linearIndependent_iff.mp hli) _ h0 i
  exact (IsLocalRing.residue_eq_zero_iff _).mp this

theorem _root_.Desingularization.FunctorialResolution.CotangentIndependence.exists_regular_system_extending {A : Type u} [CommRing A] [IsRegularLocalRing A] {N : Type} [Finite N] (a : N → A)
    (ha : ∀ n, a n ∈ maximalIdeal A)
    (hind : ∀ c : N → A, ∀ (_ : Fintype N), ∑ n, c n * a n ∈ maximalIdeal A ^ 2 → ∀ n, c n ∈ maximalIdeal A) :
    ∃ (m : ℕ) (z : Fin m → A) (σ : N → Fin m), Ideal.span (Set.range z) = maximalIdeal A ∧
      ringKrullDim A = m ∧ Function.Injective σ ∧ ∀ n, z (σ n) = a n := by
  classical
  have _ : Fintype N := Fintype.ofFinite N
  let K := ResidueField A
  let v : N → CotangentSpace A := fun n => _root_.Desingularization.FunctorialResolution.CotangentIndependence.cotangentClass (a n) (ha n)
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg n
    choose c hc using fun n => IsLocalRing.residue_surjective (R := A) (g n)
    have hsm : ∑ n, c n * a n ∈ maximalIdeal A :=
      Ideal.sum_mem _ fun n _ => Ideal.mul_mem_left _ _ (ha n)
    have h2 : ∑ n, c n * a n ∈ maximalIdeal A ^ 2 := by
      have h3 := _root_.Desingularization.FunctorialResolution.CotangentIndependence.cotangentClass_sum a ha c hsm
      rw [show ∑ n, (IsLocalRing.residue A (c n)) • _root_.Desingularization.FunctorialResolution.CotangentIndependence.cotangentClass (a n) (ha n) = ∑ n, g n • v n by
        simp only [hc]; rfl, hg] at h3
      exact (Ideal.toCotangent_eq_zero _ _).mp h3
    have := hind c _ h2 n
    rw [← hc n]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr this
  have hvinj : Function.Injective v := hli.injective
  have hs : LinearIndepOn K id (Set.range v) := hli.linearIndepOn_id
  let bs := hs.extend (Set.subset_univ _)
  let b : Module.Basis bs K (CotangentSpace A) := Module.Basis.extend hs
  have _ : Finite bs := Module.Finite.finite_basis b
  have _ : Fintype bs := Fintype.ofFinite bs
  have hsub : Set.range v ⊆ bs := hs.subset_extend (Set.subset_univ _)
  have hsurj : ∀ y : CotangentSpace A, ∃ x : maximalIdeal A, (maximalIdeal A).toCotangent x = y :=
    fun y => Ideal.toCotangent_surjective _ y
  let L : bs → maximalIdeal A := fun y =>
    if h : ∃ n, v n = y.1 then ⟨a h.choose, ha _⟩ else (hsurj y.1).choose
  have hL : ∀ y, (maximalIdeal A).toCotangent (L y) = y.1 := by
    intro y
    simp only [L]
    split_ifs with h
    · exact h.choose_spec
    · exact (hsurj y.1).choose_spec
  have hLv : ∀ n, (L ⟨v n, hsub ⟨n, rfl⟩⟩).1 = a n := by
    intro n
    have h : ∃ n', v n' = v n := ⟨n, rfl⟩
    simp only [L, dif_pos h]
    exact congrArg a (hvinj h.choose_spec)
  let m := Fintype.card bs
  let e : bs ≃ Fin m := Fintype.equivFin bs
  refine ⟨m, fun i => (L (e.symm i)).1, fun n => e ⟨v n, hsub ⟨n, rfl⟩⟩, ?_, ?_, ?_, ?_⟩
  · have hspanL : Submodule.span A (Set.range L) = ⊤ := by
      rw [← IsLocalRing.CotangentSpace.span_image_eq_top_iff]
      have him : (maximalIdeal A).toCotangent '' Set.range L = Set.range b := by
        ext y
        constructor
        · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
          exact ⟨k, by rw [hL]; first | exact (congrFun (Module.Basis.coe_extend hs) k) | exact (congrFun (Module.Basis.coe_extend hs) k).symm⟩
        · rintro ⟨k, rfl⟩
          exact ⟨L k, ⟨k, rfl⟩, by rw [hL]; first | exact (congrFun (Module.Basis.coe_extend hs) k) | exact (congrFun (Module.Basis.coe_extend hs) k).symm⟩
      rw [him, b.span_eq]
    have h1 := congrArg (Submodule.map (maximalIdeal A).subtype) hspanL
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at h1
    refine Eq.trans ?_ h1
    show Submodule.span A _ = _
    congr 1
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨L (e.symm i), ⟨_, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨e k, by simp⟩
  · have h1 := (IsRegularLocalRing.iff_finrank_cotangentSpace A).mp inferInstance
    rw [← h1, Module.finrank_eq_card_basis b]
  · intro n n' h
    have := congrArg Subtype.val (e.injective h)
    exact hvinj this
  · intro n
    simp only [Equiv.symm_apply_apply]
    exact hLv n

end

end Desingularization.FunctorialResolution.CotangentIndependence.CotangentClasses

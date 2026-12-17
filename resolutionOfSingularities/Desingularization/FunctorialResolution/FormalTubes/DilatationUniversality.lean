import Mathlib
import Desingularization.FunctorialResolution.FormalTubes.Dilatation
import Desingularization.FunctorialResolution.FormalTubes.TaylorLifts
universe u

namespace Desingularization.FunctorialResolution.FormalTubes

lemma isAdicComplete_pow {R : Type u} [CommRing R] (I : Ideal R) [IsAdicComplete I R] {k : ℕ}
    (hk : 0 < k) : IsAdicComplete (I ^ k) R := by
  have hle : ∀ m : ℕ, (I ^ k) ^ m • (⊤ : Submodule R R) ≤ I ^ m • (⊤ : Submodule R R) := by
    intro m
    rw [← pow_mul]
    exact Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_mul_of_pos_left m hk))
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    exact IsHausdorff.haus' (I := I) x fun m => SModEq.mono (hle m) (hx m)
  · intro f hf
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) f fun {m n} h => SModEq.mono (hle m) (hf h)
    refine ⟨L, fun n => ?_⟩
    have h1 := hf (Nat.le_mul_of_pos_left n hk)
    have h2 := hL (k * n)
    rw [pow_mul] at h2
    exact h1.trans h2

theorem smoothLiftingAlongComplete : SmoothLiftingModPow.{u} := by
  intro R₀ S R _ _ _ _ _ t hS ht n hn f
  haveI : IsAdicComplete (Ideal.span {t}) R := ht.2
  haveI : IsAdicComplete (Ideal.span {t ^ n}) R := by
    rw [← Ideal.span_singleton_pow]
    exact isAdicComplete_pow _ hn
  exact Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f

private lemma away_map_invSelf {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (T : R) :
    IsLocalization.Away.map (Localization.Away T) (Localization.Away (f T)) f T
      (IsLocalization.Away.invSelf T) = IsLocalization.Away.invSelf (f T) := by
  have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (f T)) (f T)
  have h1 : algebraMap S (Localization.Away (f T)) (f T) =
      IsLocalization.Away.map (Localization.Away T) (Localization.Away (f T)) f T
        (algebraMap R (Localization.Away T) T) := by
    simp [IsLocalization.Away.map, IsLocalization.map_eq]
  apply hu.mul_left_cancel
  rw [IsLocalization.Away.mul_invSelf]
  conv_lhs => rw [h1]
  rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]

theorem dilatationUniversalProperty : DilatationUniversalProperty.{u} := by
  intro A Q _ _ T W n u hT
  have hgen : ∀ w ∈ W, algebraMap A (Localization.Away T) w * IsLocalization.Away.invSelf T ^ n ∈
      dilatation T W n := fun w hw => by
    unfold dilatation
    exact Algebra.subset_adjoin ⟨w, hw, rfl⟩
  have hTn : u T ^ n ∈ nonZeroDivisors Q := pow_mem hT n
  have hrel : ∀ w : A, algebraMap A (Localization.Away T) w * IsLocalization.Away.invSelf T ^ n *
      algebraMap A (Localization.Away T) T ^ n = algebraMap A (Localization.Away T) w := by
    intro w
    rw [mul_assoc, ← mul_pow, mul_comm (IsLocalization.Away.invSelf T), IsLocalization.Away.mul_invSelf,
      one_pow, mul_one]
  have key : ∀ v : dilatation T W n →+* Q, v.comp (algebraMap A (dilatation T W n)) = u →
      ∀ w (hw : w ∈ W), v ⟨_, hgen w hw⟩ * u T ^ n = u w := by
    intro v hv w hw
    have hvA : ∀ a, v (algebraMap A (dilatation T W n) a) = u a := fun a => by rw [← hv]; rfl
    have e : (⟨_, hgen w hw⟩ : dilatation T W n) * algebraMap A (dilatation T W n) T ^ n =
        algebraMap A (dilatation T W n) w := Subtype.ext (by simpa using hrel w)
    have := congrArg v e
    rwa [map_mul, map_pow, hvA, hvA] at this
  refine ⟨⟨fun ⟨v, hv⟩ w hw => ?_, fun h => ?_⟩, fun v v' hv hv' => ?_⟩
  · rw [Ideal.mem_span_singleton']
    exact ⟨_, key v hv w hw⟩
  · let L := Localization.Away (u T)
    let φ : Localization.Away T →+* L := IsLocalization.Away.map (Localization.Away T) L u T
    let ι : Q →+* L := algebraMap Q L
    have hι : Function.Injective ι :=
      IsLocalization.injective L (Submonoid.powers_le.mpr hT)
    have hφA : ∀ a, φ (algebraMap A _ a) = ι (u a) := fun a => by
      simp [φ, ι, IsLocalization.Away.map, IsLocalization.map_eq]
    have hφinv : φ (IsLocalization.Away.invSelf T) = IsLocalization.Away.invSelf (u T) :=
      away_map_invSelf u T
    have hmem : ∀ x (hx : x ∈ dilatation T W n), φ x ∈ ι.range := by
      intro x hx
      unfold dilatation at hx
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨w, hw, rfl⟩ := hx
        obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp (h w hw)
        refine ⟨q, ?_⟩
        rw [map_mul, map_pow, hφA, hφinv, ← hq, map_mul, map_pow, mul_assoc, ← mul_pow,
          IsLocalization.Away.mul_invSelf, one_pow, mul_one]
      | algebraMap a => exact ⟨u a, (hφA a).symm⟩
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
    let e : Q ≃+* ι.range := RingEquiv.ofBijective ι.rangeRestrict
      ⟨fun a b hab => hι (congrArg Subtype.val hab), ι.rangeRestrict_surjective⟩
    let c : dilatation T W n →+* ι.range :=
      RingHom.codRestrict (φ.comp (dilatation T W n).val.toRingHom) ι.range fun x => hmem x.1 x.2
    refine ⟨e.symm.toRingHom.comp c, ?_⟩
    ext a
    apply hι
    have he : ∀ y : ι.range, ι (e.symm y) = y.1 := fun y => by
      conv_rhs => rw [← e.apply_symm_apply y]
      rfl
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [he]
    exact hφA a
  · ext ⟨x, hx⟩
    have hx' := hx
    unfold dilatation at hx'
    revert hx
    induction hx' using Algebra.adjoin_induction with
    | mem x hx0 =>
      intro hx
      obtain ⟨w, hw, rfl⟩ := hx0
      have h1 := key v hv w hw
      have h2 := key v' hv' w hw
      exact (mul_cancel_right_mem_nonZeroDivisors hTn).mp (h1.trans h2.symm)
    | algebraMap a =>
      intro hx
      have hvA : v (algebraMap A (dilatation T W n) a) = u a := by rw [← hv]; rfl
      have hvA' : v' (algebraMap A (dilatation T W n) a) = u a := by rw [← hv']; rfl
      exact hvA.trans hvA'.symm
    | add x y hxa hya h1 h2 =>
      intro hx
      change v (⟨x, hxa⟩ + ⟨y, hya⟩) = v' (⟨x, hxa⟩ + ⟨y, hya⟩)
      rw [RingHom.map_add, RingHom.map_add, h1 hxa, h2 hya]
    | mul x y hxa hya h1 h2 =>
      intro hx
      change v (⟨x, hxa⟩ * ⟨y, hya⟩) = v' (⟨x, hxa⟩ * ⟨y, hya⟩)
      rw [map_mul, map_mul, h1 hxa, h2 hya]

section

open scoped TensorProduct

variable {A A' : Type u} [CommRing A] [CommRing A'] [Algebra A A'] (T : A)

private noncomputable abbrev awayBaseChangeMap :
    Localization.Away T →+* Localization.Away (algebraMap A A' T) :=
  IsLocalization.Away.map _ _ (algebraMap A A') T

private lemma awayBaseChangeMap_algebraMap (a : A) :
    awayBaseChangeMap (A' := A') T (algebraMap A _ a) = algebraMap A' _ (algebraMap A A' a) := by
  simp [awayBaseChangeMap, IsLocalization.Away.map, IsLocalization.map_eq]

private lemma awayBaseChangeMap_invSelf :
    awayBaseChangeMap (A' := A') T (IsLocalization.Away.invSelf T) =
      IsLocalization.Away.invSelf (algebraMap A A' T) := by
  exact away_map_invSelf (algebraMap A A') T

private lemma awayBaseChangeMap_mem_dilatation (W : Ideal A) (n : ℕ) {x : Localization.Away T}
    (hx : x ∈ dilatation T W n) :
    awayBaseChangeMap (A' := A') T x ∈ dilatation (algebraMap A A' T) (W.map (algebraMap A A')) n := by
  unfold dilatation at hx ⊢
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rw [map_mul, map_pow, awayBaseChangeMap_algebraMap, awayBaseChangeMap_invSelf]
    exact Algebra.subset_adjoin ⟨algebraMap A A' w, Ideal.mem_map_of_mem _ hw, rfl⟩
  | algebraMap a =>
    rw [awayBaseChangeMap_algebraMap]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

end

open scoped TensorProduct in
theorem dilatationFlatBaseChange : DilatationFlatBaseChange.{u} := by
  intro A A' _ _ _ T W n hflat
  let eqv : A' ⊗[A] Localization.Away T ≃ₐ[A'] Localization.Away (algebraMap A A' T) :=
    IsLocalization.Away.tensorEquiv (R := A) (S := A') (A := Localization.Away T) (r := T)
  let φ : A' ⊗[A] dilatation T W n →ₐ[A'] Localization.Away (algebraMap A A' T) :=
    eqv.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id A' A') (dilatation T W n).val)
  have hφ : ∀ (a : A') (d : dilatation T W n), φ (a ⊗ₜ d) = eqv (a ⊗ₜ (d : Localization.Away T)) :=
    fun a d => rfl
  have hone : ∀ y : Localization.Away T, eqv ((1 : A') ⊗ₜ y) = awayBaseChangeMap (A' := A') T y := by
    have : (eqv.toRingHom.comp (Algebra.TensorProduct.includeRight (R := A) (A := A')).toRingHom) =
        awayBaseChangeMap (A' := A') T := by
      apply IsLocalization.ringHom_ext (Submonoid.powers T)
      ext a
      simp only [RingHom.comp_apply, awayBaseChangeMap_algebraMap]
      change eqv ((1 : A') ⊗ₜ algebraMap A (Localization.Away T) a) = _
      rw [Algebra.algebraMap_eq_smul_one a, TensorProduct.tmul_smul, ← Algebra.TensorProduct.one_def,
        Algebra.smul_def, mul_one, IsScalarTower.algebraMap_apply A A' (A' ⊗[A] Localization.Away T),
        AlgEquiv.commutes]
    intro y
    exact congrArg (fun g => g y) this
  have hinj : Function.Injective φ := by
    apply eqv.injective.comp
    have : ⇑(Algebra.TensorProduct.map (AlgHom.id A' A') (dilatation T W n).val) =
        ⇑(LinearMap.lTensor A' (dilatation T W n).val.toLinearMap) := by
      funext x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a d => rfl
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    have hi := Module.Flat.lTensor_preserves_injective_linearMap (M := A')
      (dilatation T W n).val.toLinearMap Subtype.val_injective
    intro x y hxy
    apply hi
    rw [← congrFun this x, ← congrFun this y]
    exact hxy
  have hrange : φ.range = dilatation (algebraMap A A' T) (W.map (algebraMap A A')) n := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      change φ x ∈ _
      induction x using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact zero_mem _
      | tmul a d =>
        have e : a ⊗ₜ[A] d = a • ((1 : A') ⊗ₜ[A] d) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [e, map_smul, hφ, hone]
        exact Subalgebra.smul_mem _ (awayBaseChangeMap_mem_dilatation T W n d.2) a
      | add x y hx hy => rw [map_add]; exact add_mem hx hy
    · change Algebra.adjoin A' {x | ∃ w ∈ W.map (algebraMap A A'),
          x = algebraMap A' (Localization.Away (algebraMap A A' T)) w *
            IsLocalization.Away.invSelf (algebraMap A A' T) ^ n} ≤ φ.range
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨w', hw', rfl⟩
      induction hw' using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨w, hw, rfl⟩ := hx
        have hd : algebraMap A (Localization.Away T) w * IsLocalization.Away.invSelf T ^ n ∈
            dilatation T W n := by
          unfold dilatation
          exact Algebra.subset_adjoin ⟨w, hw, rfl⟩
        refine ⟨(1 : A') ⊗ₜ ⟨_, hd⟩, ?_⟩
        change φ _ = _
        rw [hφ, hone, map_mul, map_pow, awayBaseChangeMap_algebraMap, awayBaseChangeMap_invSelf]
      | zero => rw [map_zero, zero_mul]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add, add_mul]; exact add_mem hx hy
      | smul a x _ hx =>
        rw [smul_eq_mul, map_mul, mul_assoc]
        exact mul_mem (Subalgebra.algebraMap_mem _ a) hx
  exact ⟨(AlgEquiv.ofInjective φ hinj).trans (Subalgebra.equivOfEq _ _ hrange)⟩

end Desingularization.FunctorialResolution.FormalTubes

import LargeCharacteristic.Foundations.CoefficientFields

noncomputable section

namespace LargeCharacteristic

open IsLocalRing

theorem sepCore_finiteDimensional {A D K L : Type*} [CommRing A] [IsDomain A] [CommRing D]
    [IsDomain D] [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [Algebra D L]
    [IsFractionRing D L] (Φ : A →+* D) (hfin : Φ.Finite) (ρ : K →+* L)
    (hρ : ∀ a, ρ (algebraMap A K a) = algebraMap D L (Φ a)) :
    letI := ρ.toAlgebra
    FiniteDimensional K L := by
  classical
  letI := ρ.toAlgebra
  letI := Φ.toAlgebra
  have : Module.Finite A D := hfin
  obtain ⟨g, hg⟩ := this
  let W : Submodule K L := Submodule.span K (g.image (algebraMap D L))
  have hsmul : ∀ (c : K) (y : L), c • y = ρ c * y := fun _ _ => rfl

  have hD : ∀ d : D, algebraMap D L d ∈ W := by
    intro d
    have hd : d ∈ Submodule.span A (g : Set D) := hg ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun d _ => algebraMap D L d ∈ W) ?_ ?_ ?_ ?_ hd
    · intro x hx
      exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact W.add_mem hx hy
    · intro a x _ hx
      rw [Algebra.smul_def, map_mul, RingHom.algebraMap_toAlgebra, ← hρ, ← hsmul]
      exact W.smul_mem _ hx

  have hmul : ∀ d : D, ∀ w ∈ W, w * algebraMap D L d ∈ W := by
    intro d w hw
    refine Submodule.span_induction (p := fun w _ => w * algebraMap D L d ∈ W) ?_ ?_ ?_ ?_ hw
    · rintro _ hx
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      rw [← map_mul]
      exact hD _
    · simp
    · intro x y _ _ hx hy
      rw [add_mul]
      exact W.add_mem hx hy
    · intro c x _ hx
      rw [smul_mul_assoc]
      exact W.smul_mem _ hx
  have hfd : FiniteDimensional K W := FiniteDimensional.span_finset K _

  have hinv : ∀ d : D, d ≠ 0 → (algebraMap D L d)⁻¹ ∈ W := by
    intro d hd
    have hd' : algebraMap D L d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective D L)).2 hd
    let f : W →ₗ[K] W :=
      { toFun := fun w => ⟨w * algebraMap D L d, hmul d w w.2⟩
        map_add' := fun x y => Subtype.ext (add_mul _ _ _)
        map_smul' := fun c x => Subtype.ext (smul_mul_assoc _ _ _) }
    have hfi : Function.Injective f := fun x y h => by
      have := congrArg Subtype.val h
      exact Subtype.ext (mul_right_cancel₀ hd' this)
    obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective (f := f)).1 hfi ⟨1, by simpa using hD 1⟩
    have hw' : (w : L) * algebraMap D L d = 1 := congrArg Subtype.val hw
    rw [inv_eq_of_mul_eq_one_left hw']
    exact w.2
  have htop : W = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := D) x
    rw [div_eq_mul_inv, mul_comm]
    exact hmul a _ (hinv b (nonZeroDivisors.ne_zero hb))
  exact Module.Finite.of_surjective W.subtype (by
    intro x
    exact ⟨⟨x, htop ▸ Submodule.mem_top⟩, rfl⟩)

end LargeCharacteristic

import Desingularization.LogResolution.IsometricExtensions.InvariantSubalgebra
universe u
namespace Desingularization.LogResolution.FiberSystems.UnipotentInvariants

open Polynomial

section
variable {κ A : Type u} [Field κ] [CommRing A] [IsDomain A] [Algebra κ A] {γ : A →ₐ[κ] A[X]}

theorem finiteType_invariants [hft : Algebra.FiniteType κ A] (h0 : ∀ f, (γ f).coeff 0 = f)
    (hH : ∀ f l n, (γ ((γ f).coeff n)).coeff l = ((l + n).choose l : A) * (γ f).coeff (l + n))
    {S : A} {q : ℕ} (hq : 0 < q) (hS : (γ S).Monic) (hSd : (γ S).natDegree = q)
    (hdvd : ∀ f, q ∣ (γ f).natDegree) : Algebra.FiniteType κ (invariants γ) := by
  let φ : (invariants γ)[X] →ₐ[invariants γ] A := Polynomial.aeval S
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun P hP =>
    eq_zero_of_aeval_eq_zero_of_monic hS (by omega) P hP
  have hsurj : Function.Surjective φ := by
    intro f
    have := mem_of_invariants_subset_of_mem h0 hH hq hS hSd hdvd (φ.range.restrictScalars κ)
      (fun c hc => ⟨C ⟨c, hc⟩, by simp [φ]⟩) ⟨X, by simp [φ]⟩ f
    exact this
  let e := AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩
  let r : A →ₐ[κ] invariants γ := ((Polynomial.aeval (0 : invariants γ)).restrictScalars κ).comp
    ((e.symm : A →ₐ[invariants γ] (invariants γ)[X]).restrictScalars κ)
  have hr : Function.Surjective r := by
    intro c
    refine ⟨(c : A), ?_⟩
    have hc : e.symm (c : A) = C c := by
      rw [AlgEquiv.symm_apply_eq]
      show (c : A) = aeval S (C c)
      rw [aeval_C]; rfl
    simp [r, hc]
  exact Algebra.FiniteType.of_surjective r hr

variable (Γ' : Subgroup (A ≃ₐ[κ] A))

theorem apply_mem_invariants (hcomm : ∀ g ∈ Γ', ∀ f n, (γ (g f)).coeff n = g ((γ f).coeff n)) {g : A ≃ₐ[κ] A}
    (hg : g ∈ Γ') {x : A} (hx : x ∈ invariants γ) : g x ∈ invariants γ := by
  rw [mem_invariants_iff] at hx ⊢
  ext n
  rw [hcomm g hg, hx, coeff_C, coeff_C]
  split_ifs <;> simp

noncomputable def restrictInvariants (hcomm : ∀ g ∈ Γ', ∀ f n, (γ (g f)).coeff n = g ((γ f).coeff n)) (g : A ≃ₐ[κ] A)
    (hg : g ∈ Γ') : invariants γ ≃ₐ[κ] invariants γ :=
  AlgEquiv.ofAlgHom (((g : A →ₐ[κ] A).comp (invariants γ).val).codRestrict _ fun x => apply_mem_invariants Γ' hcomm hg x.2)
    ((((g⁻¹ : A ≃ₐ[κ] A) : A →ₐ[κ] A).comp (invariants γ).val).codRestrict _
      fun x => apply_mem_invariants Γ' hcomm (Γ'.inv_mem hg) x.2)
    (AlgHom.ext fun x => Subtype.ext (g.apply_symm_apply (x : A)))
    (AlgHom.ext fun x => Subtype.ext (g.symm_apply_apply (x : A)))

theorem coe_restrictInvariants_apply (hcomm : ∀ g ∈ Γ', ∀ f n, (γ (g f)).coeff n = g ((γ f).coeff n)) (g : A ≃ₐ[κ] A)
    (hg : g ∈ Γ') (x : invariants γ) : (restrictInvariants Γ' hcomm g hg x : A) = g x := rfl

def restrictedGroup (γ : A →ₐ[κ] A[X]) : Subgroup (invariants γ ≃ₐ[κ] invariants γ) where
  carrier := {e | ∃ g ∈ Γ', ∀ x : invariants γ, (e x : A) = g x}
  mul_mem' := by
    rintro e1 e2 ⟨g1, hg1, h1⟩ ⟨g2, hg2, h2⟩
    refine ⟨g1 * g2, Γ'.mul_mem hg1 hg2, fun x => ?_⟩
    rw [AlgEquiv.mul_apply, h1, h2, AlgEquiv.mul_apply]
  one_mem' := ⟨1, Γ'.one_mem, fun x => rfl⟩
  inv_mem' := by
    rintro e ⟨g, hg, h⟩
    refine ⟨g⁻¹, Γ'.inv_mem hg, fun x => ?_⟩
    apply g.injective
    rw [← h (e⁻¹ x), AlgEquiv.aut_inv, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply]

theorem isUnipotentFiltration_comap_invariants (hcomm : ∀ g ∈ Γ', ∀ f n, (γ (g f)).coeff n = g ((γ f).coeff n))
    {F : ℕ → Submodule κ A} (hF : IsUnipotentFiltration Γ' F) :
    IsUnipotentFiltration (restrictedGroup Γ' γ) fun w => (F w).comap (invariants γ).val.toLinearMap := by
  obtain ⟨h0, hmono, hfd, hexh, hlow⟩ := hF
  refine ⟨?_, fun a b h => Submodule.comap_mono (hmono h), fun w => ?_, fun x => ?_, ?_⟩
  · show (F 0).comap _ = ⊥
    rw [h0, Submodule.comap_bot]
    exact LinearMap.ker_eq_bot.2 Subtype.val_injective
  · let L : (F w).comap (invariants γ).val.toLinearMap →ₗ[κ] F w :=
      (invariants γ).val.toLinearMap.restrict fun x hx => hx
    have : FiniteDimensional κ (F w) := hfd w
    refine FiniteDimensional.of_injective L fun x y hxy => ?_
    apply Subtype.ext; apply Subtype.ext
    have hv := congrArg Subtype.val hxy
    exact hv
  · obtain ⟨w, hw⟩ := hexh (x : A); exact ⟨w, hw⟩
  · rintro e ⟨g, hg, he⟩ w x hx
    show ((e x - x : invariants γ) : A) ∈ F w
    rw [Subalgebra.coe_sub, he]
    exact hlow g hg w x hx

theorem hasDenseOrbit_restrictedGroup (hcomm : ∀ g ∈ Γ', ∀ f n, (γ (g f)).coeff n = g ((γ f).coeff n)) (o : A →ₐ[κ] κ)
    (hd : HasDenseOrbit Γ' o) : HasDenseOrbit (restrictedGroup Γ' γ) (o.comp (invariants γ).val) := by
  intro f hf
  have h : (f : A) = 0 := hd f fun g hg => by
    have := hf (restrictInvariants Γ' hcomm g hg) ⟨g, hg, fun x => rfl⟩
    simpa [coe_restrictInvariants_apply] using this
  exact Subtype.ext h

end

end Desingularization.LogResolution.FiberSystems.UnipotentInvariants

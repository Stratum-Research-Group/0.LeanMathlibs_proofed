import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.TranscendentalGenerator
universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.UnipotentGroups

open Polynomial

section
variable {κ A : Type u} [Field κ] [CommRing A] [IsDomain A] [Algebra κ A] {γ : A →ₐ[κ] A[X]}

theorem subalgebra_finiteType [hft : Algebra.FiniteType κ A] (h0 : ∀ f, (γ f).coeff 0 = f)
    (hH : ∀ f l n, (γ ((γ f).coeff n)).coeff l = ((l + n).choose l : A) * (γ f).coeff (l + n))
    {S : A} {q : ℕ} (hq : 0 < q) (hS : (γ S).Monic) (hSd : (γ S).natDegree = q)
    (hdvd : ∀ f, q ∣ (γ f).natDegree) : Algebra.FiniteType κ (baseAlgebra γ) := by
  let φ : (baseAlgebra γ)[X] →ₐ[baseAlgebra γ] A := Polynomial.aeval S
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun P hP =>
    transcendental_generator hS (by omega) P hP
  have hsurj : Function.Surjective φ := by
    intro f
    have := span_generators_eq h0 hH hq hS hSd hdvd (φ.range.restrictScalars κ) (fun c hc => ⟨C ⟨c, hc⟩, by simp [φ]⟩)
      ⟨X, by simp [φ]⟩ f
    exact this
  let e := AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩
  let r : A →ₐ[κ] baseAlgebra γ := ((Polynomial.aeval (0 : baseAlgebra γ)).restrictScalars κ).comp
    ((e.symm : A →ₐ[baseAlgebra γ] (baseAlgebra γ)[X]).restrictScalars κ)
  have hr : Function.Surjective r := by
    intro c
    refine ⟨(c : A), ?_⟩
    have : e.symm (c : A) = C c := by
      rw [AlgEquiv.symm_apply_eq]
      show (c : A) = aeval S (C c)
      rw [aeval_C]; rfl
    simp [r, this]
  exact Algebra.FiniteType.of_surjective r hr

variable (Γ' : Subgroup (A ≃ₐ[κ] A))

theorem mem_subalgebra_map (hcomm : ∀ g ∈ Γ', ∀ f n, (γ (g f)).coeff n = g ((γ f).coeff n)) {g : A ≃ₐ[κ] A}
    (hg : g ∈ Γ') {x : A} (hx : x ∈ baseAlgebra γ) : g x ∈ baseAlgebra γ := by
  rw [mem_subalgebra] at hx ⊢
  ext n
  rw [hcomm g hg, hx, coeff_C, coeff_C]
  split_ifs <;> simp

noncomputable def residueAlgebra (hcomm : ∀ g ∈ Γ', ∀ f n, (γ (g f)).coeff n = g ((γ f).coeff n)) (g : A ≃ₐ[κ] A)
    (hg : g ∈ Γ') : baseAlgebra γ ≃ₐ[κ] baseAlgebra γ :=
  AlgEquiv.ofAlgHom (((g : A →ₐ[κ] A).comp (baseAlgebra γ).val).codRestrict _ fun x => mem_subalgebra_map Γ' hcomm hg x.2)
    ((((g⁻¹ : A ≃ₐ[κ] A) : A →ₐ[κ] A).comp (baseAlgebra γ).val).codRestrict _
      fun x => mem_subalgebra_map Γ' hcomm (Γ'.inv_mem hg) x.2)
    (AlgHom.ext fun x => Subtype.ext (g.apply_symm_apply (x : A)))
    (AlgHom.ext fun x => Subtype.ext (g.symm_apply_apply (x : A)))

theorem restrict_apply (hcomm : ∀ g ∈ Γ', ∀ f n, (γ (g f)).coeff n = g ((γ f).coeff n)) (g : A ≃ₐ[κ] A)
    (hg : g ∈ Γ') (x : baseAlgebra γ) : (residueAlgebra Γ' hcomm g hg x : A) = g x := rfl

def congruenceSubgroup (γ : A →ₐ[κ] A[X]) : Subgroup (baseAlgebra γ ≃ₐ[κ] baseAlgebra γ) where
  carrier := {e | ∃ g ∈ Γ', ∀ x : baseAlgebra γ, (e x : A) = g x}
  mul_mem' := by
    rintro e1 e2 ⟨g1, hg1, h1⟩ ⟨g2, hg2, h2⟩
    refine ⟨g1 * g2, Γ'.mul_mem hg1 hg2, fun x => ?_⟩
    rw [AlgEquiv.mul_apply, h1, h2, AlgEquiv.mul_apply]
  one_mem' := ⟨1, Γ'.one_mem, fun x => rfl⟩
  inv_mem' := by
    rintro e ⟨g, hg, h⟩
    refine ⟨g⁻¹, Γ'.inv_mem hg, fun x => ?_⟩
    apply g.injective
    rw [← h (e⁻¹ x), AlgEquiv.aut_inv, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

theorem filtration_subalgebra (hcomm : ∀ g ∈ Γ', ∀ f n, (γ (g f)).coeff n = g ((γ f).coeff n))
    {F : ℕ → Submodule κ A} (hF : filtration Γ' F) :
    filtration (congruenceSubgroup Γ' γ) fun w => (F w).comap (baseAlgebra γ).val.toLinearMap := by
  obtain ⟨h0, hmono, hfd, hexh, hlow⟩ := hF
  refine ⟨?_, fun a b h => Submodule.comap_mono (hmono h), fun w => ?_, fun x => ?_, ?_⟩
  · show (F 0).comap _ = ⊥
    rw [h0, Submodule.comap_bot]
    exact LinearMap.ker_eq_bot.2 Subtype.val_injective
  · let L : (F w).comap (baseAlgebra γ).val.toLinearMap →ₗ[κ] F w :=
      (baseAlgebra γ).val.toLinearMap.restrict fun x hx => hx
    have : FiniteDimensional κ (F w) := hfd w
    refine FiniteDimensional.of_injective L fun x y hxy => ?_
    apply Subtype.ext; apply Subtype.ext
    have := congrArg Subtype.val hxy
    exact this
  · obtain ⟨w, hw⟩ := hexh (x : A); exact ⟨w, hw⟩
  · rintro e ⟨g, hg, he⟩ w x hx
    show ((e x - x : baseAlgebra γ) : A) ∈ F w
    rw [Subalgebra.coe_sub, he]
    exact hlow g hg w x hx

theorem dense_subalgebra (hcomm : ∀ g ∈ Γ', ∀ f n, (γ (g f)).coeff n = g ((γ f).coeff n)) (o : A →ₐ[κ] κ)
    (hd : IsZariskiDense Γ' o) : IsZariskiDense (congruenceSubgroup Γ' γ) (o.comp (baseAlgebra γ).val) := by
  intro f hf
  have : (f : A) = 0 := hd f fun g hg => by
    have := hf (residueAlgebra Γ' hcomm g hg) ⟨g, hg, fun x => rfl⟩
    simpa [restrict_apply] using this
  exact Subtype.ext this

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.UnipotentGroups

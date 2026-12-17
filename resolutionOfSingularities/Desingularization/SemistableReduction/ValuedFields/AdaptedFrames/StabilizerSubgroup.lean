import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ExtensionBound
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.UpperTriangularCanonicalForm
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AnalyticFrame Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ResidueReduction

variable {m : ℕ} {κ : Type u} [Field κ] {J : Set (MvPolynomial (Fin m) κ)}

theorem map_mem_span {R : Type u} [CommRing R] (ψ : κ →+* R) {P : MvPolynomial (Fin m) κ}
    (hP : P ∈ Submodule.span κ J) : map ψ P ∈ extension ψ J := by
  induction hP using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]; exact Submodule.smul_mem _ _ hx

theorem ExtensionBound.ext_le (E : ExtensionBound J) {R : Type u} [CommRing R] (ψ : κ →+* R) :
    extension ψ J ≤ Submodule.span R (Set.range fun i => map ψ (E.G i)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨P, hP, rfl⟩
  have hs := E.spn P hP
  clear hP
  induction hs using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact Submodule.subset_span ⟨i, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]; exact Submodule.smul_mem _ _ hx

theorem ExtensionBound.mem_carrier (E : ExtensionBound J) {R : Type u} [CommRing R] (ψ : κ →+* R)
    (H : MvPolynomial (Fin m) R) :
    H ∈ extension ψ J ↔ H = ∑ i, C (H.coeff (E.β i)) * map ψ (E.G i) := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp (E.ext_le ψ h)
    have hcj : ∀ j, H.coeff (E.β j) = c j := by
      intro j; rw [← hc, coeff_sum, Finset.sum_eq_single j]
      · simp [coeff_map, E.piv]
      · intro b _ hb; simp [coeff_map, E.piv, hb]
      · simp
    calc H = ∑ i, c i • map ψ (E.G i) := hc.symm
      _ = _ := by simp_rw [smul_eq_C_mul, hcj]
  · intro h; rw [h]
    exact Submodule.sum_mem _ fun i _ => by
      rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (map_mem_span ψ (E.mem i))

theorem ExtensionBound.ext_eq (E : ExtensionBound J) {R : Type u} [CommRing R] (ψ : κ →+* R) :
    extension ψ J = Submodule.span R (Set.range fun i => map ψ (E.G i)) :=
  le_antisymm (E.ext_le ψ) (Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩; exact map_mem_span ψ (E.mem i)))

theorem ExtensionBound.isLinearMap (E : ExtensionBound J) {R : Type u} [CommRing R] (ψ : κ →+* R) :
    LinearIndependent R (fun i => map ψ (E.G i)) := by
  rw [Fintype.linearIndependent_iff]; intro g hg j
  have hc := congrArg (coeff (E.β j)) hg
  rw [coeff_sum, Finset.sum_eq_single j] at hc
  · simpa [coeff_map, E.piv] using hc
  · intro b _ hb; simp [coeff_map, E.piv, hb]
  · simp

theorem extension_refl (E : ExtensionBound J) {R S : Type u} [CommRing R] [CommRing S] (ψ : κ →+* R)
    (f : R →+* S) (hf : Function.Injective f) (H : MvPolynomial (Fin m) R)
    (h : map f H ∈ extension (f.comp ψ) J) : H ∈ extension ψ J := by
  rw [E.mem_carrier] at h ⊢
  apply map_injective f hf
  rw [h]
  simp only [map_sum, map_mul, map_C, map_map, coeff_map]

theorem one_mem_stabilizer (E : ExtensionBound J) {R S : Type u} [CommRing R] [CommRing S] (ψ : κ →+* R)
    (f : R →+* S) (hf : Function.Injective f) (g : Matrix (Fin m) (Fin m) R)
    (h : Stabilizer (f.comp ψ) J (g.map f)) : Stabilizer ψ J g := by
  refine ⟨⟨fun a => hf (by have := h.1.1 a; simpa using this),
    fun a l hal => hf (by have := h.1.2 a l hal; simpa using this)⟩,
    substitution_generator _ _ J _ fun G hG => ?_⟩
  apply extension_refl E ψ f hf
  rw [map_substitution, map_map]
  exact h.2 _ (Submodule.subset_span ⟨G, hG, rfl⟩)

theorem substitution_cancel_left {R : Type u} [CommRing R] {g : Matrix (Fin m) (Fin m) R}
    (hg : IsUnit g.det) (x : MvPolynomial (Fin m) R) : substitution g⁻¹ (substitution g x) = x := by
  rw [← AlgHom.comp_apply, ← substitution_mul, Matrix.mul_nonsing_inv g hg, substitution_one]

theorem surjective (E : ExtensionBound J) {F : Type u} [Field F] (T₁ T₂ : κ →+* F) (A : Matrix (Fin m) (Fin m) F)
    (hA : IsUnit A.det) (h : ∀ H ∈ extension T₂ J, substitution A H ∈ extension T₁ J) :
    ∀ H ∈ extension T₁ J, substitution A⁻¹ H ∈ extension T₂ J := by
  have hd : ∀ T : κ →+* F, Module.finrank F (extension T J) = E.s := by
    intro T; rw [E.ext_eq, finrank_span_eq_card (E.isLinearMap T), Fintype.card_fin]
  have hfd : ∀ T : κ →+* F, FiniteDimensional F (extension T J) := by
    intro T; rw [E.ext_eq]; exact FiniteDimensional.span_of_finite F (Set.finite_range _)
  haveI := hfd T₁; haveI := hfd T₂
  let L : extension T₂ J →ₗ[F] extension T₁ J := (substitution A).toLinearMap.restrict h
  have hinj : Function.Injective L := by
    intro x y hxy
    apply Subtype.ext
    have h1 : substitution A x.1 = substitution A y.1 := congrArg Subtype.val hxy
    have h2 := congrArg (substitution A⁻¹) h1
    rwa [substitution_cancel_left hA, substitution_cancel_left hA] at h2
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [hd T₁, hd T₂])).mp hinj
  intro H hH
  obtain ⟨y, hy⟩ := hsurj ⟨H, hH⟩
  have hy' : substitution A y.1 = H := congrArg Subtype.val hy
  rw [← hy', substitution_cancel_left hA]; exact y.2

theorem inv_mem_stabilizer_of_field (E : ExtensionBound J) {F : Type u} [Field F] (ψ : κ →+* F)
    (g : Matrix (Fin m) (Fin m) F) (hg : Stabilizer ψ J g) : Stabilizer ψ J g⁻¹ := by
  have hu : IsUnit g.det := by rw [det_of_isUpperTriangular hg.1]; exact isUnit_one
  exact ⟨isUpperTriangular_inv hg.1, surjective E ψ ψ g hu hg.2⟩

theorem inv_mem_stabilizer (E : ExtensionBound J) {R : Type u} [CommRing R] [IsDomain R] (ψ : κ →+* R)
    (g : Matrix (Fin m) (Fin m) R) (hg : Stabilizer ψ J g) : Stabilizer ψ J g⁻¹ := by
  let f := algebraMap R (FractionRing R)
  have h1 := mem_stabilizer_map ψ f J g hg
  have h2 := inv_mem_stabilizer_of_field E (f.comp ψ) _ h1
  rw [← isUpperTriangular_map_inv f hg.1] at h2
  exact one_mem_stabilizer E ψ f (IsFractionRing.injective R (FractionRing R)) _ h2

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.UpperTriangularCanonicalForm

import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.AdditivePolynomials.ReducedEchelonBasis
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.LevelDegreeCurves
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames Desingularization.LogResolution.AnalyticFrames.CoefficientRetraction

variable {m : ℕ} {κ : Type u} [Field κ] {J : Set (MvPolynomial (Fin m) κ)}

theorem map_mem_spanMap_of_mem_span {R : Type u} [CommRing R] (ψ : κ →+* R) {P : MvPolynomial (Fin m) κ}
    (hP : P ∈ Submodule.span κ J) : map ψ P ∈ spanMap ψ J := by
  induction hP using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]; exact Submodule.smul_mem _ _ hx

theorem ReducedEchelonBasis.spanMap_le_span_map_polys (E : ReducedEchelonBasis J) {R : Type u} [CommRing R] (ψ : κ →+* R) :
    spanMap ψ J ≤ Submodule.span R (Set.range fun i => map ψ (E.G i)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨P, hP, rfl⟩
  have := E.spn P hP
  clear hP
  induction this using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact Submodule.subset_span ⟨i, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx =>
    rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]; exact Submodule.smul_mem _ _ hx

theorem ReducedEchelonBasis.mem_spanMap_iff_eq_sum_coeff_pivot (E : ReducedEchelonBasis J) {R : Type u} [CommRing R] (ψ : κ →+* R)
    (H : MvPolynomial (Fin m) R) :
    H ∈ spanMap ψ J ↔ H = ∑ i, C (H.coeff (E.β i)) * map ψ (E.G i) := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp (E.spanMap_le_span_map_polys ψ h)
    have hcj : ∀ j, H.coeff (E.β j) = c j := by
      intro j; rw [← hc, coeff_sum, Finset.sum_eq_single j]
      · simp [coeff_map, E.piv]
      · intro b _ hb; simp [coeff_map, E.piv, hb]
      · simp
    calc H = ∑ i, c i • map ψ (E.G i) := hc.symm
      _ = _ := by simp_rw [smul_eq_C_mul, hcj]
  · intro h; rw [h]
    exact Submodule.sum_mem _ fun i _ => by
      rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ (map_mem_spanMap_of_mem_span ψ (E.mem i))

theorem ReducedEchelonBasis.spanMap_eq_span_map_polys (E : ReducedEchelonBasis J) {R : Type u} [CommRing R] (ψ : κ →+* R) :
    spanMap ψ J = Submodule.span R (Set.range fun i => map ψ (E.G i)) :=
  le_antisymm (E.spanMap_le_span_map_polys ψ) (Submodule.span_le.mpr (by
    rintro _ ⟨i, rfl⟩; exact map_mem_spanMap_of_mem_span ψ (E.mem i)))

theorem ReducedEchelonBasis.linearIndependent_map_polys (E : ReducedEchelonBasis J) {R : Type u} [CommRing R] (ψ : κ →+* R) :
    LinearIndependent R (fun i => map ψ (E.G i)) := by
  rw [Fintype.linearIndependent_iff]; intro g hg j
  have := congrArg (coeff (E.β j)) hg
  rw [coeff_sum, Finset.sum_eq_single j] at this
  · simpa [coeff_map, E.piv] using this
  · intro b _ hb; simp [coeff_map, E.piv, hb]
  · simp

theorem mem_spanMap_of_map_mem_of_injective (E : ReducedEchelonBasis J) {R S : Type u} [CommRing R] [CommRing S] (ψ : κ →+* R)
    (f : R →+* S) (hf : Function.Injective f) (H : MvPolynomial (Fin m) R)
    (h : map f H ∈ spanMap (f.comp ψ) J) : H ∈ spanMap ψ J := by
  rw [E.mem_spanMap_iff_eq_sum_coeff_pivot] at h ⊢
  apply map_injective f hf
  rw [h]
  simp only [map_sum, map_mul, map_C, map_map, coeff_map]

theorem memUnitriangularStabilizer_of_map_of_injective (E : ReducedEchelonBasis J) {R S : Type u} [CommRing R] [CommRing S] (ψ : κ →+* R)
    (f : R →+* S) (hf : Function.Injective f) (g : Matrix (Fin m) (Fin m) R)
    (h : MemUnitriangularStabilizer (f.comp ψ) J (g.map f)) : MemUnitriangularStabilizer ψ J g := by
  refine ⟨⟨fun a => hf (by have := h.1.1 a; simpa using this),
    fun a l hal => hf (by have := h.1.2 a l hal; simpa using this)⟩, linearSubst_mem_spanMap_of_forall_mem _ _ J _ fun G hG => ?_⟩
  apply mem_spanMap_of_map_mem_of_injective E ψ f hf
  rw [map_linearSubst, map_map]
  exact h.2 _ (Submodule.subset_span ⟨G, hG, rfl⟩)

theorem linearSubst_inv_linearSubst {R : Type u} [CommRing R] {g : Matrix (Fin m) (Fin m) R}
    (hg : IsUnit g.det) (x : MvPolynomial (Fin m) R) : linearSubst g⁻¹ (linearSubst g x) = x := by
  rw [← AlgHom.comp_apply, ← linearSubst_mul, Matrix.mul_nonsing_inv g hg, linearSubst_one]

theorem linearSubst_inv_mem_spanMap_of_linearSubst_mem (E : ReducedEchelonBasis J) {F : Type u} [Field F] (T₁ T₂ : κ →+* F) (A : Matrix (Fin m) (Fin m) F)
    (hA : IsUnit A.det) (h : ∀ H ∈ spanMap T₂ J, linearSubst A H ∈ spanMap T₁ J) :
    ∀ H ∈ spanMap T₁ J, linearSubst A⁻¹ H ∈ spanMap T₂ J := by
  have hd : ∀ T : κ →+* F, Module.finrank F (spanMap T J) = E.s := by
    intro T; rw [E.spanMap_eq_span_map_polys, finrank_span_eq_card (E.linearIndependent_map_polys T), Fintype.card_fin]
  have hfd : ∀ T : κ →+* F, FiniteDimensional F (spanMap T J) := by
    intro T; rw [E.spanMap_eq_span_map_polys]; exact FiniteDimensional.span_of_finite F (Set.finite_range _)
  haveI := hfd T₁; haveI := hfd T₂
  let L : spanMap T₂ J →ₗ[F] spanMap T₁ J := (linearSubst A).toLinearMap.restrict h
  have hinj : Function.Injective L := by
    intro x y hxy
    apply Subtype.ext
    have h1 : linearSubst A x.1 = linearSubst A y.1 := congrArg Subtype.val hxy
    have h2 := congrArg (linearSubst A⁻¹) h1
    rwa [linearSubst_inv_linearSubst hA, linearSubst_inv_linearSubst hA] at h2
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [hd T₁, hd T₂])).mp hinj
  intro H hH
  obtain ⟨y, hy⟩ := hsurj ⟨H, hH⟩
  have : linearSubst A y.1 = H := congrArg Subtype.val hy
  rw [← this, linearSubst_inv_linearSubst hA]; exact y.2

theorem memUnitriangularStabilizer_inv_of_field (E : ReducedEchelonBasis J) {F : Type u} [Field F] (ψ : κ →+* F)
    (g : Matrix (Fin m) (Fin m) F) (hg : MemUnitriangularStabilizer ψ J g) : MemUnitriangularStabilizer ψ J g⁻¹ := by
  have hu : IsUnit g.det := by rw [det_eq_one_of_isLowerUnitriangular hg.1]; exact isUnit_one
  exact ⟨isLowerUnitriangular_inv hg.1, linearSubst_inv_mem_spanMap_of_linearSubst_mem E ψ ψ g hu hg.2⟩

theorem memUnitriangularStabilizer_inv_of_isDomain (E : ReducedEchelonBasis J) {R : Type u} [CommRing R] [IsDomain R] (ψ : κ →+* R)
    (g : Matrix (Fin m) (Fin m) R) (hg : MemUnitriangularStabilizer ψ J g) : MemUnitriangularStabilizer ψ J g⁻¹ := by
  let f := algebraMap R (FractionRing R)
  have h1 := memUnitriangularStabilizer_map ψ f J g hg
  have h2 := memUnitriangularStabilizer_inv_of_field E (f.comp ψ) _ h1
  rw [← map_inv_of_isLowerUnitriangular f hg.1] at h2
  exact memUnitriangularStabilizer_of_map_of_injective E ψ f (IsFractionRing.injective R (FractionRing R)) _ h2

end Desingularization.LogResolution.AnalyticFrames.LevelDegreeCurves

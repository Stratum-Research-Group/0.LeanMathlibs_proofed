import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.SubalgebraToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FaceProjection
import Mathlib.RingTheory.TensorProduct.Quotient
open scoped TensorProduct
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FaceRetraction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim

theorem flat_quotientMap_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (K : Ideal A) (h : φ.Flat) :
    (Ideal.quotientMap (K.map φ) φ Ideal.le_comap_map).Flat := by
  algebraize [φ]
  have e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor B K
  have h2 : Module.Flat (A ⧸ K) (B ⧸ K.map (algebraMap A B)) :=
    Module.Flat.of_linearEquiv e.toLinearEquiv
  rw [← RingHom.flat_algebraMap_iff] at h2
  exact h2

theorem formallyEtale_quotientMap_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (K : Ideal A) (h : φ.FormallyEtale) :
    (Ideal.quotientMap (K.map φ) φ Ideal.le_comap_map).FormallyEtale := by
  algebraize [φ]
  have e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor B K
  have h2 : Algebra.FormallyEtale (A ⧸ K) (B ⧸ K.map (algebraMap A B)) :=
    Algebra.FormallyEtale.of_equiv e.symm
  rw [← RingHom.formallyEtale_algebraMap] at h2
  exact h2

theorem formallyEtale_of_bijective {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (hf : Function.Bijective f) :
    f.FormallyEtale := by
  algebraize [f]
  exact Algebra.FormallyEtale.of_equiv (AlgEquiv.ofBijective (Algebra.ofId A B) hf)

theorem exists_ringHom_comp_flat_formallyEtale_of_ker_eq_map {A B A' B' : Type*} [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    (φ : A →+* B) (ρ : A →+* A') (hρ : Function.Surjective ρ) (ψ : B →+* B') (hψ : Function.Surjective ψ)
    (hker : RingHom.ker ψ = (RingHom.ker ρ).map φ) :
    ∃ φ' : A' →+* B', φ'.comp ρ = ψ.comp φ ∧ (φ.Flat → φ'.Flat) ∧ (φ.FormallyEtale → φ'.FormallyEtale) := by
  let eA : (A ⧸ RingHom.ker ρ) ≃+* A' := RingHom.quotientKerEquivOfSurjective hρ
  let eB : (B ⧸ (RingHom.ker ρ).map φ) ≃+* B' :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hψ)
  let φb := Ideal.quotientMap ((RingHom.ker ρ).map φ) φ Ideal.le_comap_map
  refine ⟨(eB.toRingHom.comp φb).comp eA.symm.toRingHom, ?_, fun h => ?_, fun h => ?_⟩
  · ext a
    have h1 : eA (Ideal.Quotient.mk _ a) = ρ a := rfl
    have h2 : eA.symm (ρ a) = Ideal.Quotient.mk _ a := by rw [← h1, RingEquiv.symm_apply_apply]
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, h2, φb,
      Ideal.quotientMap_mk, eB, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk]
    rfl
  · exact RingHom.Flat.comp (RingHom.Flat.of_bijective eA.symm.bijective)
      (RingHom.Flat.comp (flat_quotientMap_map φ _ h) (RingHom.Flat.of_bijective eB.bijective))
  · exact RingHom.FormallyEtale.comp (formallyEtale_of_bijective _ eA.symm.bijective)
      (RingHom.FormallyEtale.comp (formallyEtale_quotientMap_map φ _ h) (formallyEtale_of_bijective _ eB.bijective))

section
variable (k : Type*) [CommRing k] {r r' : ℕ} {Q F : AddSubmonoid (Fin r → ℤ)} {F' : AddSubmonoid (Fin r' → ℤ)}

noncomputable def faceRetractionChar (hF : IsFace Q F) (e : F ≃+ F') : Multiplicative Q →* AddMonoidAlgebra k F' := by
  classical
  exact { toFun := fun q => if h : ((Multiplicative.toAdd q : Q) : Fin r → ℤ) ∈ F then
            AddMonoidAlgebra.single (e ⟨_, h⟩) 1 else 0
          map_one' := by
            simp only [toAdd_one, ZeroMemClass.coe_zero, F.zero_mem, dite_true]
            rw [show (⟨0, F.zero_mem⟩ : F) = 0 from rfl, map_zero]
            rfl
          map_mul' := by
            intro a b
            simp only [toAdd_mul, AddSubmonoid.coe_add]
            by_cases ha : ((Multiplicative.toAdd a : Q) : Fin r → ℤ) ∈ F
            · by_cases hb : ((Multiplicative.toAdd b : Q) : Fin r → ℤ) ∈ F
              · rw [dif_pos (F.add_mem ha hb), dif_pos ha, dif_pos hb, AddMonoidAlgebra.single_mul_single,
                  one_mul, ← map_add]
                rfl
              · rw [dif_neg, dif_neg hb, mul_zero]
                exact fun h => hb (IsFace.right_mem_of_add_mem Q hF (Multiplicative.toAdd a).2 (Multiplicative.toAdd b).2 h)
            · rw [dif_neg, dif_neg ha, zero_mul]
              exact fun h => ha (hF.2 _ (Multiplicative.toAdd a).2 _ (Multiplicative.toAdd b).2 h) }

noncomputable def faceRetraction (hF : IsFace Q F) (e : F ≃+ F') : AddMonoidAlgebra k Q →+* AddMonoidAlgebra k F' :=
  (AddMonoidAlgebra.lift k (AddMonoidAlgebra k F') Q (faceRetractionChar k hF e)).toRingHom

open Classical in
theorem faceRetraction_single (hF : IsFace Q F) (e : F ≃+ F') (q : Q) (a : k) :
    faceRetraction k hF e (AddMonoidAlgebra.single q a) =
      if h : (q : Fin r → ℤ) ∈ F then AddMonoidAlgebra.single (e ⟨_, h⟩) a else 0 := by
  rw [faceRetraction, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AddMonoidAlgebra.lift_single]
  simp only [faceRetractionChar, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  split_ifs with h
  · rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  · rw [smul_zero]

theorem faceRetraction_coeff (hF : IsFace Q F) (e : F ≃+ F') (g : AddMonoidAlgebra k Q) (q : Q) (h : (q : Fin r → ℤ) ∈ F) :
    (faceRetraction k hF e g).coeff (e ⟨_, h⟩) = g.coeff q := by
  classical
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, AddMonoidAlgebra.coeff_add, hx, hy]
  | single q' a =>
    rw [faceRetraction_single]
    by_cases hq : q' = q
    · subst hq
      simp [h, AddMonoidAlgebra.coeff_single]
    · split_ifs with h'
      · have : e ⟨_, h'⟩ ≠ e ⟨_, h⟩ := fun h2 => hq (Subtype.ext (congrArg Subtype.val (e.injective h2) :))
        simp [AddMonoidAlgebra.coeff_single, hq, this]
      · simp [AddMonoidAlgebra.coeff_single, hq]

noncomputable def monoidAlgebraFaceComplementIdeal (Q F : AddSubmonoid (Fin r → ℤ)) : Ideal (AddMonoidAlgebra k Q) :=
  Ideal.span {g | ∃ q : Q, (q : Fin r → ℤ) ∉ F ∧ g = AddMonoidAlgebra.single q 1}

theorem ker_faceRetraction (hF : IsFace Q F) (e : F ≃+ F') : RingHom.ker (faceRetraction k hF e) = monoidAlgebraFaceComplementIdeal k Q F := by
  classical
  apply le_antisymm
  · intro g hg
    rw [RingHom.mem_ker] at hg
    rw [← AddMonoidAlgebra.sum_coeff_single g]
    refine Ideal.sum_mem _ fun q _ => ?_
    by_cases hq : (q : Fin r → ℤ) ∈ F
    · have h1 := faceRetraction_coeff k hF e g q hq
      rw [hg, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
      rw [← h1, AddMonoidAlgebra.single_zero]
      exact Ideal.zero_mem _
    · have : AddMonoidAlgebra.single q (g.coeff q) =
          AddMonoidAlgebra.single 0 (g.coeff q) * AddMonoidAlgebra.single q (1 : k) := by
        rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
      rw [this]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨q, hq, rfl⟩)
  · rw [monoidAlgebraFaceComplementIdeal, Ideal.span_le]
    rintro _ ⟨q, hq, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, faceRetraction_single, dif_neg hq]

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FaceRetraction

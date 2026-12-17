import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.UntiltResidueMap
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc MvPolynomial
universe u

section
variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field Kh] [Algebra Λ Kh]
variable (ι : K →ₐ[Λ] Kh) (zA : Subalgebra Λ K) (DR : Subalgebra Λ Kh) {σv : Type*}
  (hιD : ∀ a : zA, ι (a : K) ∈ DR) (vR : σv → DR)

noncomputable def polynomialEvalHom : MvPolynomial σv zA →+* DR :=
  eval₂Hom ((ι.toRingHom.comp zA.val.toRingHom).codRestrict DR hιD) vR

theorem coe_polynomialEvalHom (f : MvPolynomial σv zA) :
    ((polynomialEvalHom ι zA DR hιD vR f : DR) : Kh) = eval₂ (ι.toRingHom.comp zA.val.toRingHom) (fun s => (vR s : Kh)) f := by
  have h : (DR.val.toRingHom).comp (polynomialEvalHom ι zA DR hιD vR) =
      eval₂Hom (ι.toRingHom.comp zA.val.toRingHom) (fun s => (vR s : Kh)) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun s => ?_) <;> simp [polynomialEvalHom]
  exact congrArg (fun g : MvPolynomial σv zA →+* Kh => g f) h

theorem polynomialEvalHom_C (a : zA) : polynomialEvalHom ι zA DR hιD vR (C a) = ⟨ι (a : K), hιD a⟩ := by
  apply Subtype.ext; rw [coe_polynomialEvalHom, eval₂_C]; rfl

theorem polynomialEvalHom_X (s : σv) : polynomialEvalHom ι zA DR hιD vR (X s) = vR s := by
  apply Subtype.ext; rw [coe_polynomialEvalHom, eval₂_X]

theorem polynomialEvalHom_injective (hind : ∀ P : MvPolynomial σv K, eval₂ ι.toRingHom (fun s => (vR s : Kh)) P = 0 → P = 0) :
    Function.Injective (polynomialEvalHom ι zA DR hιD vR) := by
  intro f f' h
  have h1 := congrArg (fun z : DR => (z : Kh)) h
  simp only [coe_polynomialEvalHom] at h1
  have h2 : MvPolynomial.map zA.val.toRingHom (f - f') = 0 := hind _ (by
    rw [eval₂_map, eval₂_sub, sub_eq_zero]; exact h1)
  have h3 : f - f' = 0 := MvPolynomial.map_injective _ Subtype.val_injective (h2.trans (map_zero _).symm)
  exact sub_eq_zero.1 h3
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltFieldNormLaurent

import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.LaurentRegularLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.Coaction
open DirectSum
universe u

section
variable {k D : Type u} [CommRing k] [CommRing D] [Algebra k D] {n : ℕ}
  [DecidableEq (Lex (Fin n → ℤ))]
  (𝒜 : Lex (Fin n → ℤ) → Submodule k D) [GradedRing 𝒜]

noncomputable def coactionDirectSum : (⨁ l, 𝒜 l) →+* AddMonoidAlgebra D (Fin n → ℤ) :=
  DirectSum.toSemiring
    (fun l => (AddMonoidAlgebra.singleAddHom (ofLex l)).comp (𝒜 l).subtype.toAddMonoidHom)
    (by simp [AddMonoidAlgebra.one_def])
    (by intro i j a b; simp [AddMonoidAlgebra.single_mul_single])

noncomputable def coaction : D →+* AddMonoidAlgebra D (Fin n → ℤ) :=
  (coactionDirectSum 𝒜).comp (DirectSum.decomposeRingEquiv 𝒜).toRingHom

theorem coaction_of_mem {a : D} {l} (h : a ∈ 𝒜 l) : coaction 𝒜 a = AddMonoidAlgebra.single (ofLex l) a := by
  simp [coaction, coactionDirectSum, DirectSum.decomposeRingEquiv, DirectSum.decompose_of_mem 𝒜 h]

theorem coaction_coeff (a : D) (m : Fin n → ℤ) :
    (coaction 𝒜 a).coeff m = (decompose 𝒜 a (toLex m) : D) := by
  classical
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous i x =>
    rw [coaction_of_mem 𝒜 x.2, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : ofLex i = m
    · subst h; simp [DirectSum.decompose_of_mem_same 𝒜 x.2]
    · rw [if_neg h, DirectSum.decompose_of_mem_ne 𝒜 x.2 (fun h' => h (by rw [h']; rfl))]
  | add a b ha hb => simp [map_add, ha, hb]

end

section
variable {k D : Type u} [CommRing k] [CommRing D] [Algebra k D] {n : ℕ}
  [DecidableEq (Lex (Fin n → ℤ))]
  (𝒜 : Lex (Fin n → ℤ) → Submodule k D) [GradedRing 𝒜] (P : Ideal D)

noncomputable def quotientCoaction (hP : P.IsHomogeneous 𝒜) : D ⧸ P →+* AddMonoidAlgebra (D ⧸ P) (Fin n → ℤ) :=
  Ideal.Quotient.lift P ((AddMonoidAlgebra.mapRingHom _ (Ideal.Quotient.mk P)).comp (coaction 𝒜)) (by
    intro a ha
    apply AddMonoidAlgebra.coeff_injective
    ext m
    simp only [RingHom.coe_comp, Function.comp_apply, AddMonoidAlgebra.coeff_mapRingHom, coaction_coeff]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hP (toLex m) ha))

variable {𝒜 P}

theorem quotientCoaction_mk (hP : P.IsHomogeneous 𝒜) (a : D) :
    quotientCoaction 𝒜 P hP (Ideal.Quotient.mk P a) = AddMonoidAlgebra.mapRingHom _ (Ideal.Quotient.mk P) (coaction 𝒜 a) := by
  simp [quotientCoaction]

theorem quotientCoaction_mk_of_mem (hP : P.IsHomogeneous 𝒜) {a : D} {l} (h : a ∈ 𝒜 l) :
    quotientCoaction 𝒜 P hP (Ideal.Quotient.mk P a) = AddMonoidAlgebra.single (ofLex l) (Ideal.Quotient.mk P a) := by
  rw [quotientCoaction_mk, coaction_of_mem 𝒜 h, AddMonoidAlgebra.mapRingHom_single]

noncomputable def invertMonomials (P : Ideal D) : AddMonoidAlgebra (D ⧸ P) (Fin n → ℤ) →+* AddMonoidAlgebra (D ⧸ P) (Fin n → ℤ) :=
  (AddMonoidAlgebra.domCongr (D ⧸ P) (D ⧸ P) (AddEquiv.neg (Fin n → ℤ))).toRingEquiv.toRingHom

theorem invertMonomials_single (m : Fin n → ℤ) (x : D ⧸ P) :
    invertMonomials P (AddMonoidAlgebra.single m x) = AddMonoidAlgebra.single (-m) x := by
  simp [invertMonomials, AddMonoidAlgebra.domCongr_single]

noncomputable def twistByCoaction (hP : P.IsHomogeneous 𝒜) :
    AddMonoidAlgebra (D ⧸ P) (Fin n → ℤ) →+* AddMonoidAlgebra (D ⧸ P) (Fin n → ℤ) :=
  AddMonoidAlgebra.liftNCRingHom (quotientCoaction 𝒜 P hP) (AddMonoidAlgebra.of (D ⧸ P) (Fin n → ℤ))
    (fun _ _ => Commute.all _ _)

noncomputable def twistByInverseCoaction (hP : P.IsHomogeneous 𝒜) :
    AddMonoidAlgebra (D ⧸ P) (Fin n → ℤ) →+* AddMonoidAlgebra (D ⧸ P) (Fin n → ℤ) :=
  AddMonoidAlgebra.liftNCRingHom ((invertMonomials P).comp (quotientCoaction 𝒜 P hP)) (AddMonoidAlgebra.of (D ⧸ P) (Fin n → ℤ))
    (fun _ _ => Commute.all _ _)

theorem twistByCoaction_single (hP : P.IsHomogeneous 𝒜) (m : Fin n → ℤ) (x : D ⧸ P) :
    twistByCoaction hP (AddMonoidAlgebra.single m x) = quotientCoaction 𝒜 P hP x * AddMonoidAlgebra.single m 1 := by
  simp [twistByCoaction, AddMonoidAlgebra.liftNCRingHom, AddMonoidAlgebra.liftNC_single]

theorem twistByInverseCoaction_single (hP : P.IsHomogeneous 𝒜) (m : Fin n → ℤ) (x : D ⧸ P) :
    twistByInverseCoaction hP (AddMonoidAlgebra.single m x) = invertMonomials P (quotientCoaction 𝒜 P hP x) * AddMonoidAlgebra.single m 1 := by
  simp [twistByInverseCoaction, AddMonoidAlgebra.liftNCRingHom, AddMonoidAlgebra.liftNC_single]

end
end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.Coaction

import Desingularization.FunctorialResolution.GeneralLinearTorsor.Coaction
universe u

namespace Desingularization.FunctorialResolution.GeneralLinearTorsor

open MvPolynomial TensorProduct

noncomputable section

theorem flat_of_faithfullyFlat_comp {A B B' : Type u} [CommRing A] [CommRing B] [CommRing B']
    (φ : A →+* B) (ψ : B →+* B') (hψ : ψ.Flat) (hs : Function.Surjective (PrimeSpectrum.comap ψ))
    (h : (ψ.comp φ).Flat) : φ.Flat := by
  have hff : ψ.FaithfullyFlat := RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr ⟨hψ, hs⟩
  algebraize [φ, ψ, ψ.comp φ]
  have hB' : Module.FaithfullyFlat B B' := hff
  have hAB' : Module.Flat A B' := h
  show Module.Flat A B
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro N P _ _ _ _ g hg
  have h1 := Module.Flat.lTensor_preserves_injective_linearMap (M := B') g hg
  have key : Function.Injective
      (LinearMap.lTensor B' (TensorProduct.AlgebraTensorModule.lTensor B B g)) := by
    intro x y hxy
    have e := TensorProduct.AlgebraTensorModule.lTensor_comp_cancelBaseChange A B B' (M := B') g
    have ex := LinearMap.congr_fun e x
    have ey := LinearMap.congr_fun e y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at ex ey
    apply (TensorProduct.AlgebraTensorModule.cancelBaseChange A B B' B' N).injective
    apply h1
    change (TensorProduct.AlgebraTensorModule.lTensor B' B' g) _ =
      (TensorProduct.AlgebraTensorModule.lTensor B' B' g) _
    rw [ex, ey]
    exact congrArg _ hxy
  exact (Module.FaithfullyFlat.lTensor_injective_iff_injective B B' _).mp key

section

variable {k A B C : Type u} [Field k] [CommRing A] [CommRing B] [CommRing C] [Algebra k A] [Algebra k B]
  [Algebra k C]

lemma flat_comp_algHom {φ : A →ₐ[k] B} {ψ : B →ₐ[k] C} (h1 : φ.toRingHom.Flat) (h2 : ψ.toRingHom.Flat) :
    (ψ.comp φ).toRingHom.Flat := by
  exact RingHom.Flat.comp h1 h2

lemma flat_of_bijective_algHom {φ : A →ₐ[k] B} (h : Function.Bijective φ) : φ.toRingHom.Flat := by
  exact RingHom.Flat.of_bijective h

lemma flat_of_faithfullyFlat_comp_algHom (φ : A →ₐ[k] B) (ψ : B →ₐ[k] C) (hψ : ψ.toRingHom.Flat)
    (hs : Function.Surjective (PrimeSpectrum.comap ψ.toRingHom)) (h : (ψ.comp φ).toRingHom.Flat) :
    φ.toRingHom.Flat := by
  exact flat_of_faithfullyFlat_comp φ.toRingHom ψ.toRingHom hψ hs h

lemma flat_algHom_id : (AlgHom.id k A).toRingHom.Flat := by
  exact RingHom.Flat.of_bijective Function.bijective_id

end

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {r : ℕ} {f : R}

abbrev QuotientByPrime (q : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f)) := MvPolynomial (Option (Fin r × Fin r)) (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f ⧸ q)

abbrev ResidueFieldAtPrime (q : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f)) := FractionRing (QuotientByPrime q)

def residueMap (q : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f)) : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] ResidueFieldAtPrime q :=
  (IsScalarTower.toAlgHom k (QuotientByPrime q) (ResidueFieldAtPrime q)).comp
    ((IsScalarTower.toAlgHom k (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f ⧸ q) (QuotientByPrime q)).comp (Ideal.Quotient.mkₐ k q))

lemma ker_residueMap (q : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f)) [q.IsPrime] : RingHom.ker (residueMap (k := k) q).toRingHom = q := by
  ext x
  simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, residueMap,
    AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', Ideal.Quotient.mkₐ_eq_mk,
    IsFractionRing.to_map_eq_zero_iff, MvPolynomial.algebraMap_eq, MvPolynomial.C_eq_zero,
    Ideal.Quotient.eq_zero_iff_mem]

lemma det_genericMatrix_ne_zero (S : Type u) [CommRing S] [Nontrivial S] :
    (Matrix.of fun i j : Fin r => (X (some (i, j)) : MvPolynomial (Option (Fin r × Fin r)) S)).det ≠ 0 := by
  have hM : (Matrix.of fun i j : Fin r => (X (some (i, j)) : MvPolynomial (Option (Fin r × Fin r)) S)) =
      (rename (R := S) (Option.some : Fin r × Fin r → Option (Fin r × Fin r))).toRingHom.mapMatrix
        (Matrix.mvPolynomialX (Fin r) (Fin r) S) := by
    ext i j
    simp [Matrix.mvPolynomialX]
  rw [hM, ← RingHom.map_det]
  exact (map_ne_zero_iff _ (rename_injective _ (Option.some_injective _))).mpr
    (Matrix.det_mvPolynomialX_ne_zero (Fin r) S)

def twistedResidueMap (q : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f)) [q.IsPrime] : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] ResidueFieldAtPrime q :=
  liftTriple (pointBase (residueMap q)) (Matrix.of fun i j => algebraMap (QuotientByPrime q) (ResidueFieldAtPrime q) (X (some (i, j))))
    (algebraMap (QuotientByPrime q) (ResidueFieldAtPrime q) (X none)) (by
    rw [isUnit_iff_ne_zero]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (isUnit_pointBase_apply (residueMap q)).ne_zero
    · rw [Ne, ← map_zero (algebraMap (QuotientByPrime q) (ResidueFieldAtPrime q)), (IsFractionRing.injective (QuotientByPrime q) (ResidueFieldAtPrime q)).eq_iff]
      exact X_ne_zero _
    · have : (Matrix.of fun i j : Fin r => algebraMap (QuotientByPrime q) (ResidueFieldAtPrime q) (X (some (i, j)))) =
          (algebraMap (QuotientByPrime q) (ResidueFieldAtPrime q)).mapMatrix (Matrix.of fun i j : Fin r => (X (some (i, j)) : QuotientByPrime q)) := by
        ext i j; simp
      rw [this, ← RingHom.map_det, Ne, ← map_zero (algebraMap (QuotientByPrime q) (ResidueFieldAtPrime q)),
        (IsFractionRing.injective (QuotientByPrime q) (ResidueFieldAtPrime q)).eq_iff]
      exact det_genericMatrix_ne_zero _)

def groupPointAtPrime (q : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f)) [q.IsPrime] : GroupCoordinateRing k r →ₐ[k] ResidueFieldAtPrime q :=
  liftTriple (Algebra.ofId k _) (((pointGL (residueMap (k := k) q))⁻¹ * pointGL (twistedResidueMap (k := k) q) : GL (Fin r) (ResidueFieldAtPrime q)) : Matrix (Fin r) (Fin r) (ResidueFieldAtPrime q))
    ((pointScalarUnit (residueMap (k := k) q) * (pointScalarUnit (twistedResidueMap (k := k) q))⁻¹ : (ResidueFieldAtPrime q)ˣ) : ResidueFieldAtPrime q) (by
      rw [map_one, mul_one]
      exact (Units.isUnit _).mul (Matrix.isUnits_det_units _))

lemma glAction_twistedResidueMap_eq_residueMap (q : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f)) [q.IsPrime] :
    glAction (twistedResidueMap (k := k) q) (pointGL (groupPointAtPrime (k := k) q)) (pointScalarUnit (groupPointAtPrime (k := k) q)) = residueMap q := by
  have hg : pointGL (groupPointAtPrime (k := k) q) =
      (pointGL (residueMap (k := k) q))⁻¹ * pointGL (twistedResidueMap (k := k) q) := by
    apply Units.ext
    rw [coe_pointGL, groupPointAtPrime, pointMatrix_liftTriple]
  have hv : pointScalarUnit (groupPointAtPrime (k := k) q) =
      pointScalarUnit (residueMap (k := k) q) * (pointScalarUnit (twistedResidueMap (k := k) q))⁻¹ := by
    apply Units.ext
    rw [coe_pointScalarUnit, groupPointAtPrime, pointScalar_liftTriple]
  apply ext_point
  · rw [pointBase_glAction, twistedResidueMap, pointBase_liftTriple]
  · rw [← coe_pointGL, ← coe_pointGL, pointGL_glAction, hg]
    congr 1
    group
  · rw [pointScalar_glAction, hv, ← coe_pointScalarUnit (twistedResidueMap (k := k) q),
      ← coe_pointScalarUnit (residueMap (k := k) q), ← Units.val_mul]
    congr 1
    group

lemma flat_includeLeft_groupCoordinateRing (S : Type u) [CommRing S] [Algebra k S] :
    (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] GroupCoordinateRing k r).toRingHom.Flat := by
  have e : (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] GroupCoordinateRing k r).toRingHom =
      algebraMap S (S ⊗[k] GroupCoordinateRing k r) := rfl
  rw [e, RingHom.flat_algebraMap_iff]
  infer_instance

abbrev universalMatrix : GL (Fin r) (GroupCoordinateRing k r) := pointGL (AlgHom.id k (GroupCoordinateRing k r))

abbrev universalUnit : (GroupCoordinateRing k r)ˣ := pointScalarUnit (AlgHom.id k (GroupCoordinateRing k r))

lemma lift_coaction_comp_includeTorsor {D : Type u} [CommRing D] [Algebra k D] (y : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] D) (h : GroupCoordinateRing k r →ₐ[k] D) :
    (Algebra.TensorProduct.lift y h (fun _ _ => Commute.all _ _)).comp ((coaction universalMatrix universalUnit).comp (includeTorsor k R r f)) =
      glAction y (pointGL h) (pointScalarUnit h) := by
  rw [coaction_includeTorsor, comp_glAction]
  have hl : (Algebra.TensorProduct.lift y h (fun _ _ => Commute.all _ _)).comp (includeTorsor k R r f) = y := by
    exact AlgHom.ext fun x => by
      simp only [AlgHom.comp_apply, includeTorsor, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  have hr : (Algebra.TensorProduct.lift y h (fun _ _ => Commute.all _ _)).comp (includeGroup k R r f) = h := by
    exact AlgHom.ext fun x => by
      simp only [AlgHom.comp_apply, includeGroup, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rw [hl, genericGL, genericUnit, glMap_glMap, unitsMap_unitsMap, hr, ← pointGL_comp,
    ← pointScalarUnit_comp, AlgHom.comp_id]

lemma exists_prime_comap_eq_of_ker_comp {A B K : Type u} [CommRing A] [CommRing B] [Field K] [Algebra k A] [Algebra k B]
    [Algebra k K] (φ : A →ₐ[k] B) (Ψ : B →ₐ[k] K) (p : PrimeSpectrum A)
    (h : RingHom.ker (Ψ.comp φ).toRingHom = p.asIdeal) : ∃ Q : PrimeSpectrum B, PrimeSpectrum.comap φ.toRingHom Q = p := by
  refine ⟨⟨RingHom.ker Ψ.toRingHom, RingHom.ker_isPrime _⟩, ?_⟩
  ext1
  rw [PrimeSpectrum.comap_asIdeal, ← h, RingHom.comap_ker]
  rfl

theorem flat_kerLift_of_flat_factorization {L N : ℕ} {κ : Fin L → MvPolynomial (Fin r × Fin r) R}
    {ρ : Matrix (Fin L) (Fin L) (MvPolynomial (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.GeneralLinearVariables r) k)} {c : MvPolynomial (Fin L) k →ₐ[k] _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f}
    (H : EquivariantCoordinates c κ N ρ) {Cs : Type u} [CommRing Cs] [Algebra k Cs] (ls : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] Cs)
    (hls : ls.toRingHom.Flat) (hA : (ls.comp (invariantImageInclusion c)).toRingHom.Flat)
    (hfac : ∀ (q : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f)) [q.IsPrime], ∃ x' : Cs →ₐ[k] ResidueFieldAtPrime q, x'.comp ls = twistedResidueMap q) :
    (RingHom.kerLift c.toRingHom).Flat := by
  set α : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k] TorsorProductRing k R r f :=
    (coaction universalMatrix universalUnit).comp (includeTorsor k R r f) with hα
  set β : TorsorProductRing k R r f →ₐ[k] Cs ⊗[k] GroupCoordinateRing k r :=
    Algebra.TensorProduct.map ls (AlgHom.id k (GroupCoordinateRing k r)) with hβ
  rw [← invariantImageInclusion_toRingHom]
  apply flat_of_faithfullyFlat_comp_algHom (invariantImageInclusion c) (β.comp α)
  · exact flat_comp_algHom
      (flat_comp_algHom (flat_includeLeft_groupCoordinateRing _) (flat_of_bijective_algHom (coaction_bijective _ _)))
      (RingHom.Flat.tensorProductMap hls flat_algHom_id)
  · intro p
    obtain ⟨x', hx'⟩ := hfac p.asIdeal
    refine exists_prime_comap_eq_of_ker_comp (β.comp α)
      (Algebra.TensorProduct.lift x' (groupPointAtPrime (k := k) p.asIdeal) (fun _ _ => Commute.all _ _)) p ?_
    have e1 : (Algebra.TensorProduct.lift x' (groupPointAtPrime (k := k) p.asIdeal) (fun _ _ => Commute.all _ _)).comp β =
        Algebra.TensorProduct.lift (x'.comp ls) (groupPointAtPrime (k := k) p.asIdeal) (fun _ _ => Commute.all _ _) := by
      exact Algebra.TensorProduct.ext' fun a b => by
        simp only [hβ, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul,
          AlgHom.id_apply]
    have e2 : (Algebra.TensorProduct.lift x' (groupPointAtPrime (k := k) p.asIdeal) (fun _ _ => Commute.all _ _)).comp (β.comp α) =
        residueMap p.asIdeal := by
      rw [← AlgHom.comp_assoc, e1, hx', hα, lift_coaction_comp_includeTorsor,
        glAction_twistedResidueMap_eq_residueMap]
    rw [e2, ker_residueMap]
  · have e : α.comp (invariantImageInclusion c) =
        (tensorInclusion c).comp ((invariantCoaction H universalMatrix universalUnit).comp Algebra.TensorProduct.includeLeft) := by
      rw [← AlgHom.comp_assoc, tensorInclusion_comp_invariantCoaction]
      simp only [hα, AlgHom.comp_assoc, tensorInclusion_includeLeft]
    have e2 : β.comp (tensorInclusion c) =
        Algebra.TensorProduct.map (ls.comp (invariantImageInclusion c)) (AlgHom.id k (GroupCoordinateRing k r)) := by
      exact Algebra.TensorProduct.ext' fun a b => by simp [hβ, tensorInclusion]
    rw [AlgHom.comp_assoc, e, ← AlgHom.comp_assoc, e2]
    exact flat_comp_algHom
      (flat_comp_algHom (flat_includeLeft_groupCoordinateRing _)
        (flat_of_bijective_algHom (invariantCoaction_bijective H _ _)))
      (RingHom.Flat.tensorProductMap hA flat_algHom_id)

end

end Desingularization.FunctorialResolution.GeneralLinearTorsor

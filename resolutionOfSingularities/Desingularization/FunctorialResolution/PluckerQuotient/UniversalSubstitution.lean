import Desingularization.FunctorialResolution.PluckerQuotient.StableBaseIdeal
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Polynomial.Basic
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.PluckerQuotient

open Matrix

noncomputable section

lemma isRadical_map_algebraMap_of_isLocalization {B S : Type*} [CommRing B] [CommRing S] [Algebra B S] (M : Submonoid B)
    [IsLocalization M S] {J : Ideal B} (hJ : J.IsRadical) : (Ideal.map (algebraMap B S) J).IsRadical := by
  exact le_of_eq (by rw [← IsLocalization.map_radical M S J, hJ.radical])

lemma isRadical_map_C {A : Type*} [CommRing A] (σ : Type*) {J : Ideal A} (hJ : J.IsRadical) :
    (Ideal.map (MvPolynomial.C : A →+* MvPolynomial σ A) J).IsRadical := by
  have hker : Ideal.map (MvPolynomial.C : A →+* MvPolynomial σ A) J =
      RingHom.ker (MvPolynomial.map (Ideal.Quotient.mk J) : MvPolynomial σ A →+* MvPolynomial σ (A ⧸ J)) := by
    rw [MvPolynomial.ker_map, Ideal.mk_ker]
  haveI : IsReduced (A ⧸ J) := (Ideal.isRadical_iff_quotient_reduced J).mp hJ
  rw [hker]
  intro x hx
  obtain ⟨n, hn⟩ := hx
  rw [RingHom.mem_ker] at hn ⊢
  rw [map_pow] at hn
  exact IsReduced.eq_zero _ ⟨n, hn⟩

variable (k : Type u) [Field k] (r L : ℕ)

abbrev UniversalVariables : Type := (Fin r × Fin r) ⊕ Bool

abbrev UniversalPolynomialRing : Type u := MvPolynomial (UniversalVariables r) (MvPolynomial (Fin L) k)

abbrev universalPolynomialMatrix : Matrix (Fin r) (Fin r) (UniversalPolynomialRing k r L) := Matrix.of fun i j => MvPolynomial.X (Sum.inl (i, j))

abbrev universalDenominator : UniversalPolynomialRing k r L := (universalPolynomialMatrix k r L).det * MvPolynomial.X (Sum.inr false) * MvPolynomial.X (Sum.inr true)

abbrev UniversalRing : Type u := Localization.Away (universalDenominator k r L)

lemma isUnit_universalDenominator : IsUnit ((universalPolynomialMatrix k r L).map (algebraMap (UniversalPolynomialRing k r L) (UniversalRing k r L))).det ∧
    IsUnit (algebraMap (UniversalPolynomialRing k r L) (UniversalRing k r L) (MvPolynomial.X (Sum.inr false))) ∧
    IsUnit (algebraMap (UniversalPolynomialRing k r L) (UniversalRing k r L) (MvPolynomial.X (Sum.inr true))) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := UniversalRing k r L) (universalDenominator k r L)
  simp only [universalDenominator, map_mul] at h
  have hdet : ((universalPolynomialMatrix k r L).map (algebraMap (UniversalPolynomialRing k r L) (UniversalRing k r L))).det =
      algebraMap (UniversalPolynomialRing k r L) (UniversalRing k r L) (universalPolynomialMatrix k r L).det :=
    (RingHom.map_det _ _).symm
  rw [hdet]
  exact ⟨isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h),
    isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h), isUnit_of_mul_isUnit_right h⟩

def universalGL : GL (Fin r) (UniversalRing k r L) := ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_universalDenominator k r L).1).unit

def universalFirstUnit : (UniversalRing k r L)ˣ := (isUnit_universalDenominator k r L).2.1.unit

def universalSecondUnit : (UniversalRing k r L)ˣ := (isUnit_universalDenominator k r L).2.2.unit

lemma coe_universalGL (i j : Fin r) : ((universalGL k r L : GL (Fin r) (UniversalRing k r L)) : Matrix (Fin r) (Fin r) (UniversalRing k r L)) i j =
    algebraMap (UniversalPolynomialRing k r L) (UniversalRing k r L) (MvPolynomial.X (Sum.inl (i, j))) := by
  rfl

lemma coe_universalFirstUnit : ((universalFirstUnit k r L : (UniversalRing k r L)ˣ) : UniversalRing k r L) =
    algebraMap (UniversalPolynomialRing k r L) (UniversalRing k r L) (MvPolynomial.X (Sum.inr false)) := by
  rfl

lemma coe_universalSecondUnit : ((universalSecondUnit k r L : (UniversalRing k r L)ˣ) : UniversalRing k r L) =
    algebraMap (UniversalPolynomialRing k r L) (UniversalRing k r L) (MvPolynomial.X (Sum.inr true)) := by
  rfl

abbrev universalCoordinate (j : Fin L) : UniversalRing k r L := algebraMap (MvPolynomial (Fin L) k) (UniversalRing k r L) (MvPolynomial.X j)

variable {k r L}

def universalSubstitution (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.GeneralLinearVariables r) k)) : MvPolynomial (Fin L) k →ₐ[k] UniversalRing k r L :=
  MvPolynomial.aeval fun i => ∑ j, _root_.Desingularization.FunctorialResolution.GroupoidQuotient.representationEval ρ (universalGL k r L) (universalFirstUnit k r L) (universalSecondUnit k r L) i j * universalCoordinate k r L j

lemma map_universalSubstitution (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.GeneralLinearVariables r) k)) {E : Type u} [CommRing E] [Algebra k E]
    (ψ : UniversalRing k r L →ₐ[k] E) (h : MvPolynomial (Fin L) k) :
    ψ (universalSubstitution ρ h) = MvPolynomial.aeval ((_root_.Desingularization.FunctorialResolution.GroupoidQuotient.representationEval ρ (GeneralLinearGroup.map ψ.toRingHom (universalGL k r L))
      (Units.map ψ.toRingHom.toMonoidHom (universalFirstUnit k r L)) (Units.map ψ.toRingHom.toMonoidHom (universalSecondUnit k r L))).mulVec
        fun j => ψ (universalCoordinate k r L j)) h := by
  have key : ∀ i j, ψ (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.representationEval ρ (universalGL k r L)
      (universalFirstUnit k r L) (universalSecondUnit k r L) i j) =
      _root_.Desingularization.FunctorialResolution.GroupoidQuotient.representationEval ρ (GeneralLinearGroup.map ψ.toRingHom (universalGL k r L))
      (Units.map ψ.toRingHom.toMonoidHom (universalFirstUnit k r L)) (Units.map ψ.toRingHom.toMonoidHom (universalSecondUnit k r L)) i j := by
    intro i j
    exact (congrFun (congrFun (representationEval_map ρ ψ (universalGL k r L) (universalFirstUnit k r L)
      (universalSecondUnit k r L)) i) j).symm
  rw [universalSubstitution, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  refine congrArg (fun f => MvPolynomial.aeval f h) ?_
  funext i
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, key]

variable {D : Type u} [CommRing D] [Algebra k D] (g₀ : GL (Fin r) D) (u v : Dˣ)

def polynomialSpecialization : UniversalPolynomialRing k r L →+* MvPolynomial (Fin L) D :=
  MvPolynomial.eval₂Hom (MvPolynomial.map (algebraMap k D))
    (Sum.elim (fun ij => MvPolynomial.C ((g₀ : Matrix (Fin r) (Fin r) D) ij.1 ij.2))
      (fun b => cond b (MvPolynomial.C (v : D)) (MvPolynomial.C (u : D))))

lemma isUnit_polynomialSpecialization : IsUnit (polynomialSpecialization (k := k) (L := L) g₀ u v (universalDenominator k r L)) := by
  have hmat : (polynomialSpecialization (k := k) (L := L) g₀ u v).mapMatrix (universalPolynomialMatrix k r L) =
      (MvPolynomial.C : D →+* MvPolynomial (Fin L) D).mapMatrix (g₀ : Matrix (Fin r) (Fin r) D) := by
    ext i j
    simp [polynomialSpecialization, universalPolynomialMatrix]
  have hdet : IsUnit (polynomialSpecialization (k := k) (L := L) g₀ u v (universalPolynomialMatrix k r L).det) := by
    rw [RingHom.map_det, hmat, ← RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp g₀.isUnit).map _
  have hu : IsUnit (polynomialSpecialization (k := k) (L := L) g₀ u v (MvPolynomial.X (Sum.inr false))) := by
    simp only [polynomialSpecialization, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Sum.elim_inr, cond_false]
    exact u.isUnit.map _
  have hv : IsUnit (polynomialSpecialization (k := k) (L := L) g₀ u v (MvPolynomial.X (Sum.inr true))) := by
    simp only [polynomialSpecialization, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Sum.elim_inr, cond_true]
    exact v.isUnit.map _
  simp only [universalDenominator, map_mul]
  exact (hdet.mul hu).mul hv

def universalSpecialization : UniversalRing k r L →ₐ[k] MvPolynomial (Fin L) D :=
  { IsLocalization.Away.lift (universalDenominator k r L) (g := polynomialSpecialization (k := k) (L := L) g₀ u v) (isUnit_polynomialSpecialization g₀ u v) with
    commutes' := fun c => by
      show IsLocalization.Away.lift _ _ (algebraMap k (UniversalRing k r L) c) = _
      rw [IsScalarTower.algebraMap_apply k (UniversalPolynomialRing k r L) (UniversalRing k r L), IsLocalization.Away.lift_eq]
      simp [polynomialSpecialization, MvPolynomial.algebraMap_apply] }

lemma universalSpecialization_algebraMap (p : UniversalPolynomialRing k r L) : universalSpecialization g₀ u v (algebraMap (UniversalPolynomialRing k r L) (UniversalRing k r L) p) = polynomialSpecialization g₀ u v p := by
  exact IsLocalization.Away.lift_eq _ (isUnit_polynomialSpecialization g₀ u v) p

lemma universalSpecialization_comp : (universalSpecialization (k := k) (L := L) g₀ u v).toRingHom.comp (algebraMap (MvPolynomial (Fin L) k) (UniversalRing k r L)) =
    MvPolynomial.map (algebraMap k D) := by
  refine RingHom.ext fun p => ?_
  show universalSpecialization g₀ u v (algebraMap (MvPolynomial (Fin L) k) (UniversalRing k r L) p) = _
  rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin L) k) (UniversalPolynomialRing k r L) (UniversalRing k r L),
    universalSpecialization_algebraMap, MvPolynomial.algebraMap_eq]
  simp [polynomialSpecialization]

lemma universalSpecialization_universalSubstitution (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.GeneralLinearVariables r) k)) (h : MvPolynomial (Fin L) k) :
    universalSpecialization g₀ u v (universalSubstitution ρ h) = substituteRepresentation ρ g₀ u v h := by
  let Φ : D →ₐ[k] MvPolynomial (Fin L) D := IsScalarTower.toAlgHom k D (MvPolynomial (Fin L) D)
  have hΦ : ∀ x : D, Φ x = MvPolynomial.C x := fun x => by
    simp [Φ, MvPolynomial.algebraMap_eq]
  have hG : GeneralLinearGroup.map (universalSpecialization g₀ u v).toRingHom (universalGL k r L) =
      GeneralLinearGroup.map Φ.toRingHom g₀ := by
    refine Matrix.GeneralLinearGroup.ext fun i j => ?_
    show universalSpecialization g₀ u v ((universalGL k r L : Matrix (Fin r) (Fin r) (UniversalRing k r L)) i j) =
      Φ ((g₀ : Matrix (Fin r) (Fin r) D) i j)
    rw [coe_universalGL, universalSpecialization_algebraMap, hΦ]
    simp [polynomialSpecialization]
  have hU : Units.map (universalSpecialization g₀ u v).toRingHom.toMonoidHom (universalFirstUnit k r L) =
      Units.map Φ.toRingHom.toMonoidHom u := by
    refine Units.ext ?_
    show universalSpecialization g₀ u v ((universalFirstUnit k r L : (UniversalRing k r L)ˣ) : UniversalRing k r L) = Φ (u : D)
    rw [coe_universalFirstUnit, universalSpecialization_algebraMap, hΦ]
    simp [polynomialSpecialization]
  have hV : Units.map (universalSpecialization g₀ u v).toRingHom.toMonoidHom (universalSecondUnit k r L) =
      Units.map Φ.toRingHom.toMonoidHom v := by
    refine Units.ext ?_
    show universalSpecialization g₀ u v ((universalSecondUnit k r L : (UniversalRing k r L)ˣ) : UniversalRing k r L) = Φ (v : D)
    rw [coe_universalSecondUnit, universalSpecialization_algebraMap, hΦ]
    simp [polynomialSpecialization]
  have hrep : _root_.Desingularization.FunctorialResolution.GroupoidQuotient.representationEval ρ
      (GeneralLinearGroup.map (universalSpecialization g₀ u v).toRingHom (universalGL k r L))
      (Units.map (universalSpecialization g₀ u v).toRingHom.toMonoidHom (universalFirstUnit k r L))
      (Units.map (universalSpecialization g₀ u v).toRingHom.toMonoidHom (universalSecondUnit k r L)) =
      (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.representationEval ρ g₀ u v).map Φ := by
    rw [hG, hU, hV]
    exact representationEval_map ρ Φ g₀ u v
  have hcoord : ∀ j, universalSpecialization g₀ u v (universalCoordinate k r L j) = MvPolynomial.X j := fun j => by
    have := RingHom.congr_fun (universalSpecialization_comp (k := k) (L := L) g₀ u v) (MvPolynomial.X j)
    simpa using this
  rw [map_universalSubstitution, hrep]
  refine congrArg (fun f => MvPolynomial.aeval f h) ?_
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, hcoord, hΦ]

end

end Desingularization.FunctorialResolution.PluckerQuotient

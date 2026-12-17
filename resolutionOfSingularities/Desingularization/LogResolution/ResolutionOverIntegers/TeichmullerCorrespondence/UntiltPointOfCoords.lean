import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfAlgHom
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.WittClassAbsoluteValue
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift
universe u

section
variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
  [IsScalarTower Λ K Kh]

def adjoinCoords (A : Subalgebra Λ K) {n : ℕ} (z : Fin n → Kh) : Subalgebra Λ Kh :=
  Algebra.adjoin Λ ((mapToExtensionField (K' := Kh) A : Set Kh) ∪ Set.range z)

noncomputable def chartAlgebraMap (A : Subalgebra Λ K) : A →+* Kh := (algebraMap K Kh).comp A.val.toRingHom

noncomputable def mvPolynomialEvalCoords (A : Subalgebra Λ K) {n : ℕ} (z : Fin n → Kh) : MvPolynomial (Fin n) A →+* Kh :=
  MvPolynomial.eval₂Hom (chartAlgebraMap A) z

variable (A : Subalgebra Λ K) {n : ℕ} (z : Fin n → Kh)

theorem mvPolynomialEvalCoords_eq_aeval (m : MvPolynomial (Fin n) A) :
    mvPolynomialEvalCoords A z m = MvPolynomial.aeval z (MvPolynomial.map A.val.toRingHom m) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]; rfl

theorem mvPolynomialEvalCoords_injective (hz : AlgebraicIndependent K z) : Function.Injective (mvPolynomialEvalCoords A z) := by
  intro m m' h
  rw [mvPolynomialEvalCoords_eq_aeval, mvPolynomialEvalCoords_eq_aeval] at h
  exact MvPolynomial.map_injective _ Subtype.val_injective (hz h)

theorem chartAlgebraMap_mem_mapToExtensionField (a : A) : chartAlgebraMap A a ∈ mapToExtensionField (K' := Kh) A :=
  Subalgebra.mem_map.mpr ⟨a, a.2, rfl⟩

theorem mvPolynomialEvalCoords_mem_adjoinCoords (m : MvPolynomial (Fin n) A) : mvPolynomialEvalCoords A z m ∈ adjoinCoords A z := by
  induction m using MvPolynomial.induction_on with
  | C a =>
    show (MvPolynomial.eval₂Hom (chartAlgebraMap A) z) (MvPolynomial.C a) ∈ _
    rw [MvPolynomial.eval₂Hom_C]
    exact Algebra.subset_adjoin (Or.inl (chartAlgebraMap_mem_mapToExtensionField A a))
  | add f g hf hg => rw [map_add]; exact Subalgebra.add_mem _ hf hg
  | mul_X f i hf =>
    rw [map_mul]
    refine Subalgebra.mul_mem _ hf ?_
    show (MvPolynomial.eval₂Hom (chartAlgebraMap A) z) (MvPolynomial.X i) ∈ _
    rw [MvPolynomial.eval₂Hom_X']
    exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

theorem mvPolynomialEvalCoords_C_algebraMap (r : Λ) : mvPolynomialEvalCoords A z (MvPolynomial.C (algebraMap Λ A r)) = algebraMap Λ Kh r := by
  show (MvPolynomial.eval₂Hom (chartAlgebraMap A) z) (MvPolynomial.C _) = _
  rw [MvPolynomial.eval₂Hom_C]
  show algebraMap K Kh ((algebraMap Λ A r : A) : K) = _
  rw [Subalgebra.coe_algebraMap, ← IsScalarTower.algebraMap_apply]

theorem exists_mvPolynomialEvalCoords_eq_of_mem {x : Kh} (hx : x ∈ adjoinCoords A z) : ∃ m, mvPolynomialEvalCoords A z m = x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨i, rfl⟩
    · obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.mp hx
      exact ⟨MvPolynomial.C ⟨a, ha⟩, by
        show (MvPolynomial.eval₂Hom (chartAlgebraMap A) z) (MvPolynomial.C _) = _
        rw [MvPolynomial.eval₂Hom_C]; rfl⟩
    · exact ⟨MvPolynomial.X i, by
        show (MvPolynomial.eval₂Hom (chartAlgebraMap A) z) (MvPolynomial.X i) = _
        rw [MvPolynomial.eval₂Hom_X']⟩
  | algebraMap r => exact ⟨_, mvPolynomialEvalCoords_C_algebraMap A z r⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, rfl⟩ := hx; obtain ⟨m', rfl⟩ := hy; exact ⟨m + m', map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨m, rfl⟩ := hx; obtain ⟨m', rfl⟩ := hy; exact ⟨m * m', map_mul _ _ _⟩

noncomputable def mvPolynomialEquivAdjoin (hz : AlgebraicIndependent K z) : MvPolynomial (Fin n) A ≃+* adjoinCoords A z :=
  RingEquiv.ofBijective ((mvPolynomialEvalCoords A z).codRestrict (adjoinCoords A z) (mvPolynomialEvalCoords_mem_adjoinCoords A z))
    ⟨fun m m' h => mvPolynomialEvalCoords_injective A z hz (congrArg Subtype.val h),
     fun x => by obtain ⟨m, hm⟩ := exists_mvPolynomialEvalCoords_eq_of_mem A z x.2; exact ⟨m, Subtype.ext hm⟩⟩

theorem mvPolynomialEquivAdjoin_apply (hz : AlgebraicIndependent K z) (m : MvPolynomial (Fin n) A) :
    ((mvPolynomialEquivAdjoin A z hz m : adjoinCoords A z) : Kh) = mvPolynomialEvalCoords A z m := rfl

end

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
  [IsScalarTower Λ K Kh] [Algebra Λ (WittVector p O)]
variable {V : PerfectCompleteValuation p O} (P : UntiltPoint V Λ K) (A : Subalgebra Λ K) (hA : A ≤ P.R) {n : ℕ} (z : Fin n → Kh)
  (hz : AlgebraicIndependent K z) [IsDomain (UntiltRing V P.ξ)]

noncomputable def evalOnChart : A →+* UntiltField V P.ξ := P.η.toRingHom.comp (Subalgebra.inclusion hA).toRingHom

theorem evalOnChart_apply (a : A) : evalOnChart P A hA a = P.η ⟨a, hA a.2⟩ := rfl

noncomputable def adjoinCoordsEval (t : Fin n → UntiltField V P.ξ) : adjoinCoords A z →ₐ[Λ] UntiltField V P.ξ :=
  { (MvPolynomial.eval₂Hom (evalOnChart P A hA) t).comp (mvPolynomialEquivAdjoin A z hz).symm.toRingHom with
    commutes' := fun r => by
      have e : (mvPolynomialEquivAdjoin A z hz).symm (algebraMap Λ (adjoinCoords A z) r) = MvPolynomial.C (algebraMap Λ A r) := by
        rw [RingEquiv.symm_apply_eq]
        apply Subtype.ext
        rw [mvPolynomialEquivAdjoin_apply, mvPolynomialEvalCoords_C_algebraMap]; rfl
      show MvPolynomial.eval₂Hom (evalOnChart P A hA) t ((mvPolynomialEquivAdjoin A z hz).symm (algebraMap Λ (adjoinCoords A z) r)) = _
      rw [e, MvPolynomial.eval₂Hom_C, evalOnChart_apply]
      have : (⟨((algebraMap Λ A r : A) : K), hA (algebraMap Λ A r).2⟩ : P.R) = algebraMap Λ P.R r := rfl
      rw [this, P.η.commutes] }

noncomputable def untiltPointOfCoords (t : Fin n → UntiltField V P.ξ) : UntiltPoint V Λ Kh :=
  untiltPointOfAlgHom V (adjoinCoords A z) P.ξ (adjoinCoordsEval P A hA z hz t) P.dist

theorem untiltPointOfCoords_support (t : Fin n → UntiltField V P.ξ) :
    (untiltPointOfCoords P A hA z hz t).R = localizationAt (adjoinCoords A z) (RingHom.ker (adjoinCoordsEval P A hA z hz t : adjoinCoords A z →+* UntiltField V P.ξ)) := rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct

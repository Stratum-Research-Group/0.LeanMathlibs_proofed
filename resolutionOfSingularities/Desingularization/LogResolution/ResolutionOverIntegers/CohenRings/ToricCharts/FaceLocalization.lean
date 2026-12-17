import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricPolynomialLocalizationAway
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

namespace MonomialFaceCharts
variable {r rb f : ℕ} (k : Type*) [CommRing k] (c : ℕ) (Q : AddSubmonoid (Fin r → ℤ))
  (pb : (Fin r → ℤ) →+ (Fin rb → ℤ)) (γ : (Fin r → ℤ) →+ (Fin f → ℤ))

abbrev imageMonoid : AddSubmonoid (Fin rb → ℤ) := Q.map pb

def toImageMonoid : Q →+ imageMonoid Q pb where
  toFun q := ⟨pb q, AddSubmonoid.mem_map_of_mem pb q.2⟩
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

abbrev face : AddSubmonoid (Fin r → ℤ) := Q ⊓ pb.ker.toAddSubmonoid

noncomputable def monomialHom : Multiplicative Q →* ToricPolynomialRing k Q c where
  toFun q := toricMonomial k Q c q.toAdd
  map_one' := LastVariablesLocalization.toricMonomial_zero k c Q
  map_mul' a b := LastVariablesLocalization.toricMonomial_add k c Q a.toAdd b.toAdd

noncomputable def faceMonomialHom : Multiplicative (face Q pb) →* ToricPolynomialRing k Q c :=
  (monomialHom k c Q).comp (AddMonoidHom.toMultiplicative (AddSubmonoid.inclusion (inf_le_left : face Q pb ≤ Q)))

theorem faceMonomialHom_apply (a : face Q pb) : faceMonomialHom k c Q pb (Multiplicative.ofAdd a) = toricMonomial k Q c ⟨a, a.2.1⟩ := rfl

noncomputable abbrev faceMonomials : Submonoid (ToricPolynomialRing k Q c) := MonoidHom.mrange (faceMonomialHom k c Q pb)

abbrev ImageToricPolynomialRing : Type _ := ToricPolynomialRing k (imageMonoid Q pb) (f + c)

noncomputable def unitCoordinatesProd : ImageToricPolynomialRing k c Q pb (f := f) := ∏ i : Fin f, MvPolynomial.X (Fin.castAdd c i)

abbrev AwayUnitCoordinates : Type _ := Localization.Away (unitCoordinatesProd k c Q pb (f := f))

theorem isUnit_algebraMap_X (i : Fin f) :
    IsUnit (algebraMap (ImageToricPolynomialRing k c Q pb (f := f)) (AwayUnitCoordinates k c Q pb (f := f)) (MvPolynomial.X (Fin.castAdd c i))) :=
  isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem
    (fun i : Fin f => (MvPolynomial.X (Fin.castAdd c i) : ImageToricPolynomialRing k c Q pb (f := f))) (Finset.mem_univ i)))
    (IsLocalization.Away.algebraMap_isUnit (unitCoordinatesProd k c Q pb (f := f)))

noncomputable def unitCoordinate (i : Fin f) : (AwayUnitCoordinates k c Q pb (f := f))ˣ := (isUnit_algebraMap_X k c Q pb i).unit

noncomputable def unitCoordinateMonomial : Multiplicative (Fin f → ℤ) →* (AwayUnitCoordinates k c Q pb (f := f))ˣ where
  toFun v := ∏ i, unitCoordinate k c Q pb i ^ (v.toAdd i)
  map_one' := by simp
  map_mul' a b := by simp only [toAdd_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

noncomputable def monomialToAway : Multiplicative Q →* AwayUnitCoordinates k c Q pb (f := f) where
  toFun q := algebraMap _ (AwayUnitCoordinates k c Q pb (f := f)) (toricMonomial k (imageMonoid Q pb) (f + c) (toImageMonoid Q pb q.toAdd)) *
    (unitCoordinateMonomial k c Q pb (Multiplicative.ofAdd (γ q.toAdd)) : AwayUnitCoordinates k c Q pb (f := f))
  map_one' := by simp [LastVariablesLocalization.toricMonomial_zero]
  map_mul' a b := by
    simp only [toAdd_mul, map_add, AddSubmonoid.coe_add, ofAdd_add, map_mul, Units.val_mul, LastVariablesLocalization.toricMonomial_add]
    ring

theorem monomialToAway_apply (q : Q) : monomialToAway k c Q pb γ (Multiplicative.ofAdd q) =
    algebraMap _ (AwayUnitCoordinates k c Q pb (f := f)) (toricMonomial k (imageMonoid Q pb) (f + c) (toImageMonoid Q pb q)) *
      (unitCoordinateMonomial k c Q pb (Multiplicative.ofAdd (γ q)) : AwayUnitCoordinates k c Q pb (f := f)) := rfl

noncomputable def monoidAlgebraToAway : AddMonoidAlgebra k Q →+* AwayUnitCoordinates k c Q pb (f := f) :=
  AddMonoidAlgebra.liftNCRingHom ((algebraMap (ImageToricPolynomialRing k c Q pb (f := f)) (AwayUnitCoordinates k c Q pb (f := f))).comp
    (algebraMap k (ImageToricPolynomialRing k c Q pb (f := f)))) (monomialToAway k c Q pb γ) (fun _ _ => Commute.all _ _)

theorem monoidAlgebraToAway_single (q : Q) (b : k) : monoidAlgebraToAway k c Q pb γ (AddMonoidAlgebra.single q b) =
    algebraMap (ImageToricPolynomialRing k c Q pb (f := f)) (AwayUnitCoordinates k c Q pb (f := f)) (MvPolynomial.C (AddMonoidAlgebra.single (0 : imageMonoid Q pb) b)) *
      monomialToAway k c Q pb γ (Multiplicative.ofAdd q) :=
  (AddMonoidAlgebra.liftNC_single _ _ q b).trans rfl

noncomputable def toAwayHom : ToricPolynomialRing k Q c →+* AwayUnitCoordinates k c Q pb (f := f) :=
  MvPolynomial.eval₂Hom (monoidAlgebraToAway k c Q pb γ)
    (fun j => algebraMap (ImageToricPolynomialRing k c Q pb (f := f)) (AwayUnitCoordinates k c Q pb (f := f)) (MvPolynomial.X (Fin.natAdd f j)))

theorem toAwayHom_toricMonomial (q : Q) : toAwayHom k c Q pb γ (toricMonomial k Q c q) = monomialToAway k c Q pb γ (Multiplicative.ofAdd q) := by
  rw [toAwayHom, toricMonomial, MvPolynomial.eval₂Hom_C, monoidAlgebraToAway_single, ← AddMonoidAlgebra.one_def, map_one, map_one, one_mul]

theorem toAwayHom_X (j : Fin c) : toAwayHom k c Q pb γ (MvPolynomial.X j) =
    algebraMap (ImageToricPolynomialRing k c Q pb (f := f)) (AwayUnitCoordinates k c Q pb (f := f)) (MvPolynomial.X (Fin.natAdd f j)) := by
  rw [toAwayHom, MvPolynomial.eval₂Hom_X']

theorem toImageMonoid_face (a : face Q pb) : toImageMonoid Q pb ⟨a, a.2.1⟩ = 0 :=
  Subtype.ext (by simpa [toImageMonoid] using a.2.2)

theorem isUnit_toAwayHom : ∀ z : faceMonomials k c Q pb, IsUnit (toAwayHom k c Q pb γ z) := by
  rintro ⟨_, a, rfl⟩
  show IsUnit (toAwayHom k c Q pb γ (faceMonomialHom k c Q pb (Multiplicative.ofAdd (Multiplicative.toAdd a))))
  rw [faceMonomialHom_apply, toAwayHom_toricMonomial, monomialToAway_apply, toImageMonoid_face, LastVariablesLocalization.toricMonomial_zero, map_one, one_mul]
  exact Units.isUnit _

abbrev FaceLocalization : Type _ := Localization (faceMonomials k c Q pb)

noncomputable def faceMonomial (a : face Q pb) : faceMonomials k c Q pb :=
  ⟨faceMonomialHom k c Q pb (Multiplicative.ofAdd a), MonoidHom.mem_mrange.mpr ⟨_, rfl⟩⟩

theorem faceMonomial_add (a b : face Q pb) : faceMonomial k c Q pb (a + b) = faceMonomial k c Q pb a * faceMonomial k c Q pb b :=
  Subtype.ext (by simp only [faceMonomial, ofAdd_add, map_mul, Submonoid.coe_mul])

theorem faceMonomial_zero : faceMonomial k c Q pb 0 = 1 :=
  Subtype.ext (by simp only [faceMonomial, ofAdd_zero, map_one, OneMemClass.coe_one])

def MemDiffFace (x : Fin r → ℤ) : Prop := ∃ q : Q, ∃ a : face Q pb, x = (q : Fin r → ℤ) - (a : Fin r → ℤ)

open Classical in
noncomputable def fractionMonomial (x : Fin r → ℤ) : FaceLocalization k c Q pb :=
  if h : MemDiffFace Q pb x then IsLocalization.mk' (FaceLocalization k c Q pb) (toricMonomial k Q c h.choose) (faceMonomial k c Q pb h.choose_spec.choose)
  else 0

theorem fractionMonomial_eq_mk (x : Fin r → ℤ) (q : Q) (a : face Q pb) (hx : x = (q : Fin r → ℤ) - (a : Fin r → ℤ)) :
    fractionMonomial k c Q pb x = IsLocalization.mk' (FaceLocalization k c Q pb) (toricMonomial k Q c q) (faceMonomial k c Q pb a) := by
  have h : MemDiffFace Q pb x := ⟨q, a, hx⟩
  rw [fractionMonomial, dif_pos h]
  have hx' := h.choose_spec.choose_spec
  refine IsLocalization.mk'_eq_of_eq ?_
  have h2 : (h.choose : Fin r → ℤ) + (a : Fin r → ℤ) = (q : Fin r → ℤ) + (h.choose_spec.choose : Fin r → ℤ) :=
    (sub_eq_sub_iff_add_eq_add).mp (hx'.symm.trans hx)
  simp only [faceMonomial, faceMonomialHom_apply]
  rw [← LastVariablesLocalization.toricMonomial_add, ← LastVariablesLocalization.toricMonomial_add]
  congr 1
  apply Subtype.ext
  simp only [AddSubmonoid.coe_add]
  rw [add_comm, h2.symm, add_comm]

theorem fractionMonomial_add_of_eq_sub (x y : Fin r → ℤ) (q q' : Q) (a a' : face Q pb) (hx : x = (q : Fin r → ℤ) - (a : Fin r → ℤ))
    (hy : y = (q' : Fin r → ℤ) - (a' : Fin r → ℤ)) : fractionMonomial k c Q pb (x + y) = fractionMonomial k c Q pb x * fractionMonomial k c Q pb y := by
  rw [fractionMonomial_eq_mk k c Q pb x q a hx, fractionMonomial_eq_mk k c Q pb y q' a' hy, fractionMonomial_eq_mk k c Q pb (x + y) (q + q') (a + a') (by
    rw [hx, hy, AddSubmonoid.coe_add, AddSubmonoid.coe_add]; abel), LastVariablesLocalization.toricMonomial_add, faceMonomial_add, IsLocalization.mk'_mul]

theorem fractionMonomial_coe (q : Q) : fractionMonomial k c Q pb (q : Fin r → ℤ) = algebraMap _ (FaceLocalization k c Q pb) (toricMonomial k Q c q) := by
  rw [fractionMonomial_eq_mk k c Q pb _ q 0 (by simp), faceMonomial_zero, IsLocalization.mk'_one]

theorem fractionMonomial_zero : fractionMonomial k c Q pb 0 = 1 := by
  have h := fractionMonomial_coe k c Q pb 0
  rw [AddSubmonoid.coe_zero, LastVariablesLocalization.toricMonomial_zero, map_one] at h
  exact h

theorem memDiffFace_of_mem_imageMonoid (hker : ∀ x, pb x = 0 → ∃ a ∈ Q, ∃ b ∈ Q, pb a = 0 ∧ pb b = 0 ∧ x = a - b) (x : Fin r → ℤ)
    (hx : pb x ∈ imageMonoid Q pb) : MemDiffFace Q pb x := by
  obtain ⟨q0, hq0, he⟩ := AddSubmonoid.mem_map.mp hx
  obtain ⟨a, ha, b, hb, -, hpb, hab⟩ := hker (x - q0) (by rw [map_sub, he, sub_self])
  refine ⟨⟨q0 + a, add_mem hq0 ha⟩, ⟨b, hb, (AddMonoidHom.mem_ker).mpr hpb⟩, ?_⟩
  show x = (q0 + a) - b
  rw [add_sub_assoc, ← hab]
  abel

theorem fractionMonomial_add (hker : ∀ x, pb x = 0 → ∃ a ∈ Q, ∃ b ∈ Q, pb a = 0 ∧ pb b = 0 ∧ x = a - b) (x y : Fin r → ℤ)
    (hx : pb x ∈ imageMonoid Q pb) (hy : pb y ∈ imageMonoid Q pb) : fractionMonomial k c Q pb (x + y) = fractionMonomial k c Q pb x * fractionMonomial k c Q pb y := by
  obtain ⟨q, a, hq⟩ := memDiffFace_of_mem_imageMonoid Q pb hker x hx
  obtain ⟨q', a', hq'⟩ := memDiffFace_of_mem_imageMonoid Q pb hker y hy
  exact fractionMonomial_add_of_eq_sub k c Q pb x y q q' a a' hq hq'

theorem fractionMonomial_mul_neg_of_eq_zero (hker : ∀ x, pb x = 0 → ∃ a ∈ Q, ∃ b ∈ Q, pb a = 0 ∧ pb b = 0 ∧ x = a - b) (x : Fin r → ℤ)
    (hx : pb x = 0) : fractionMonomial k c Q pb x * fractionMonomial k c Q pb (-x) = 1 := by
  rw [← fractionMonomial_add k c Q pb hker x (-x) (by rw [hx]; exact zero_mem _) (by rw [map_neg, hx, neg_zero]; exact zero_mem _),
    add_neg_cancel, fractionMonomial_zero]

end MonomialFaceCharts
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts

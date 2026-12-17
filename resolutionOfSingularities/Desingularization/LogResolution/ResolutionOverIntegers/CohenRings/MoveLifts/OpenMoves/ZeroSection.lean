import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.DictionaryProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.OpenMoveOfRadiusValue
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.CongruenceAndNearness
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.OpenMoveLocalizingPolynomial

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight boundaryTube)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O}

theorem hasValue_unique {kb K : Type u} [Field kb] [Field K] [Algebra kb K] {ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K}
    {f : K} {c c' : O} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ f c) (h' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ f c') : c = c' := by
  obtain ⟨h1, e1⟩ := h
  obtain ⟨h2, e2⟩ := h'
  apply IsFractionRing.injective O (FractionRing O)
  rw [← e1, ← e2]

theorem hasValue_add {kb K : Type u} [Field kb] [Field K] [Algebra kb K] {ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K}
    {f g : K} {c d : O} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ f c) (h' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ g d) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ (f + g) (c + d) := by
  obtain ⟨h1, e1⟩ := h
  obtain ⟨h2, e2⟩ := h'
  refine ⟨ζ.R.add_mem h1 h2, ?_⟩
  have : (⟨f + g, ζ.R.add_mem h1 h2⟩ : ζ.R) = ⟨f, h1⟩ + ⟨g, h2⟩ := rfl
  rw [this, map_add, e1, e2, map_add]

theorem hasValue_mul {kb K : Type u} [Field kb] [Field K] [Algebra kb K] {ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K}
    {f g : K} {c d : O} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ f c) (h' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ g d) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ (f * g) (c * d) := by
  obtain ⟨h1, e1⟩ := h
  obtain ⟨h2, e2⟩ := h'
  refine ⟨ζ.R.mul_mem h1 h2, ?_⟩
  have : (⟨f * g, ζ.R.mul_mem h1 h2⟩ : ζ.R) = ⟨f, h1⟩ * ⟨g, h2⟩ := rfl
  rw [this, map_mul, e1, e2, map_mul]

theorem hasValue_one {kb K : Type u} [Field kb] [Field K] [Algebra kb K] (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ 1 1 := by
  refine ⟨ζ.R.one_mem, ?_⟩
  have : (⟨1, ζ.R.one_mem⟩ : ζ.R) = 1 := rfl
  rw [this, map_one, map_one]

theorem hasValue_zero {kb K : Type u} [Field kb] [Field K] [Algebra kb K] (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ 0 0 := by
  refine ⟨ζ.R.zero_mem, ?_⟩
  have : (⟨0, ζ.R.zero_mem⟩ : ζ.R) = 0 := rfl
  rw [this, map_zero, map_zero]

theorem hasValue_pow {kb K : Type u} [Field kb] [Field K] [Algebra kb K] {ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K}
    {f : K} {c : O} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ f c) (n : ℕ) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ (f ^ n) (c ^ n) := by
  induction n with
  | zero => simpa using hasValue_one ζ
  | succ n ih => rw [pow_succ, pow_succ]; exact hasValue_mul ih h

noncomputable def valueRingHom {kb K : Type u} [Field kb] [Field K] [Algebra kb K] (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K)
    (A : Subalgebra kb K) (h : ∀ a : A, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ a c) : A →+* O where
  toFun a := (h a).choose
  map_one' := hasValue_unique (h 1).choose_spec (hasValue_one ζ)
  map_mul' a b := hasValue_unique (h (a * b)).choose_spec (hasValue_mul (h a).choose_spec (h b).choose_spec)
  map_zero' := hasValue_unique (h 0).choose_spec (hasValue_zero ζ)
  map_add' a b := hasValue_unique (h (a + b)).choose_spec (hasValue_add (h a).choose_spec (h b).choose_spec)

theorem hasValue_valueRingHom {kb K : Type u} [Field kb] [Field K] [Algebra kb K] (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K)
    (A : Subalgebra kb K) (h : ∀ a : A, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ a c) (a : A) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ a (valueRingHom ζ A h a) :=
  (h a).choose_spec

theorem valueRingHom_eq_of_hasValue {kb K : Type u} [Field kb] [Field K] [Algebra kb K] (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K)
    (A : Subalgebra kb K) (h : ∀ a : A, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ a c) (a : A) {c : O} (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ a c) :
    valueRingHom ζ A h a = c :=
  hasValue_unique (hasValue_valueRingHom ζ A h a) hc

noncomputable def quotientValueRingHom {kb K : Type u} [Field kb] [Field K] [Algebra kb K] (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K)
    (A : Subalgebra kb K) (h : ∀ a : A, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ a c) (x : A) (ϖ : O) (hx : ϖ ∣ valueRingHom ζ A h x) :
    A ⧸ Ideal.span {x} →+* O ⧸ Ideal.span {ϖ} :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (valueRingHom ζ A h)) (fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, map_mul]
    exact Dvd.dvd.mul_left hx _)

theorem quotientValueRingHom_mk {kb K : Type u} [Field kb] [Field K] [Algebra kb K] (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K)
    (A : Subalgebra kb K) (h : ∀ a : A, ∃ c : O, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ a c) (x : A) (ϖ : O) (hx : ϖ ∣ valueRingHom ζ A h x)
    (a : A) {c : O} (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.HasValue Vp ζ a c) : quotientValueRingHom ζ A h x ϖ hx (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ c := by
  rw [quotientValueRingHom, Ideal.Quotient.lift_mk, RingHom.comp_apply, valueRingHom_eq_of_hasValue ζ A h a hc]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.OpenMoveLocalizingPolynomial

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.OpenMoveLocalizingPolynomial

open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence

theorem exists_point_of_isUnit_localizingPoly {E B : Type u} [CommRing E] [CommRing B] {nB : ℕ} (τ : ZeroSectionNbhdMap E nB) (ρ : E →+* B) (β : Fin nB → B)
    (hu : IsUnit (MvPolynomial.eval₂Hom ρ β τ.h)) :
    ∃ e : Localization.Away τ.h →+* B, e.comp τ.baseMap = ρ ∧ ∀ c, e (τ.fiberCoord c) = β c := by
  refine ⟨IsLocalization.Away.lift τ.h hu, ?_, fun c => ?_⟩
  · ext x
    simp only [ZeroSectionNbhdMap.baseMap, RingHom.comp_apply, IsLocalization.Away.lift_eq, MvPolynomial.eval₂Hom_C]
  · simp only [ZeroSectionNbhdMap.fiberCoord, IsLocalization.Away.lift_eq, MvPolynomial.eval₂Hom_X']

theorem isUnit_eval_localizingPoly_of_isNilpotent {E B : Type u} [CommRing E] [CommRing B] {nB : ℕ} (τ : ZeroSectionNbhdMap E nB) (ρ : E →+* B)
    (β : Fin nB → B) (hβ : ∀ c, IsNilpotent (β c)) : IsUnit (MvPolynomial.eval₂Hom ρ β τ.h) := by
  have hmk : (Ideal.Quotient.mk (nilradical B)).comp (MvPolynomial.eval₂Hom ρ β) =
      ((Ideal.Quotient.mk (nilradical B)).comp ρ).comp MvPolynomial.constantCoeff := by
    rw [MvPolynomial.comp_eval₂Hom]
    have : (fun c => (Ideal.Quotient.mk (nilradical B)) (β c)) = fun _ => 0 := by
      funext c
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr (hβ c))
    rw [this, MvPolynomial.eval₂Hom_zero']
  have h1 := RingHom.congr_fun hmk τ.h
  simp only [RingHom.comp_apply, τ.h0, map_one] at h1
  have hn : IsNilpotent (MvPolynomial.eval₂Hom ρ β τ.h - 1) := by
    rw [← mem_nilradical, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, h1, map_one, sub_self]
  have := hn.isUnit_add_one
  rwa [sub_add_cancel] at this

theorem exists_zeroSection {E : Type u} [CommRing E] {nB : ℕ} (τ : ZeroSectionNbhdMap E nB) :
    ∃ z : Localization.Away τ.h →+* E, z.comp τ.baseMap = RingHom.id E ∧ ∀ c, z (τ.fiberCoord c) = 0 :=
  exists_point_of_isUnit_localizingPoly τ (RingHom.id E) (fun _ => 0) (isUnit_eval_localizingPoly_of_isNilpotent τ _ _ fun _ => IsNilpotent.zero)

theorem comp_map_eq_of_neg_fiberCoord {E B : Type u} [CommRing E] [CommRing B] {nB : ℕ} (τ : ZeroSectionNbhdMap E nB) (ht0 : IsIdentityOnZeroSection τ)
    (hadd : IsAdditiveInFiberCoords τ) (s t : E →+* B) (b : Fin nB → B) (ev ev' : Localization.Away τ.h →+* B)
    (hev : ev.comp τ.baseMap = s) (hevb : ∀ c, ev (τ.fiberCoord c) = b c) (ht : t = ev.comp τ.tau)
    (hev' : ev'.comp τ.baseMap = t) (hevb' : ∀ c, ev' (τ.fiberCoord c) = -b c) : ev'.comp τ.tau = s := by
  obtain ⟨z, hz, hz0⟩ := exists_zeroSection τ
  have hzt : z.comp τ.tau = RingHom.id E := ht0 z hz hz0
  have := hadd B ev (s.comp z) ev' (by rw [RingHom.comp_assoc, hz, RingHom.comp_id, hev])
    (by rw [hev', ht]) (fun c => by rw [RingHom.comp_apply, hz0, map_zero, hevb, hevb', add_neg_cancel])
  rw [this, RingHom.comp_assoc, hzt, RingHom.comp_id]

theorem comp_map_eq_of_isPointOfBasicOpen_of_isNilpotent {E B : Type u} [CommRing E] [CommRing B] {nB : ℕ} (τ : ZeroSectionNbhdMap E nB) (ht0 : IsIdentityOnZeroSection τ)
    (hadd : IsAdditiveInFiberCoords τ) (ρ : E →+* B) (β : Fin nB → B) (ρB : Localization.Away τ.h →+* B)
    (hOm : IsPointOfBasicOpen τ ρ β ρB) (hβ : ∀ c, IsNilpotent (β c)) (bQ : Fin nB → B)
    (e1 e3 : Localization.Away τ.h →+* B) (h1 : e1.comp τ.baseMap = ρB.comp τ.tau) (h1b : ∀ c, e1 (τ.fiberCoord c) = bQ c)
    (h3 : e3.comp τ.baseMap = e1.comp τ.tau) (h3b : ∀ c, e3 (τ.fiberCoord c) = -(bQ c + β c)) :
    e3.comp τ.tau = ρ := by
  obtain ⟨e2, he2, he2b⟩ := exists_point_of_isUnit_localizingPoly τ (ρB.comp τ.tau) (fun c => -β c)
    (isUnit_eval_localizingPoly_of_isNilpotent τ _ _ fun c => (hβ c).neg)
  have s1 : e3.comp τ.tau = e2.comp τ.tau :=
    hadd B e1 e2 e3 (by rw [he2, h1]) h3 (fun c => by rw [he2b, h1b, h3b]; ring)
  obtain ⟨z, hz, hz0⟩ := exists_zeroSection τ
  have hzt : z.comp τ.tau = RingHom.id E := ht0 z hz hz0
  have s2 : e2.comp τ.tau = (ρ.comp z).comp τ.tau :=
    hadd B ρB (ρ.comp z) e2 (by rw [RingHom.comp_assoc, hz, RingHom.comp_id, hOm.1]) he2
      (fun c => by rw [RingHom.comp_apply, hz0, map_zero, hOm.2, he2b, add_neg_cancel])
  rw [s1, s2, RingHom.comp_assoc, hzt, RingHom.comp_id]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence.OpenMoveLocalizingPolynomial

import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricRecognition
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Localization.Away.Basic
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace FlatRelativelyPerfectRecognition
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing

variable {p : ℕ} [Fact p.Prime] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}

def LocalizationFlatOverToricPolynomial (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (C : Type u) [CommRing C] [CharP C p] (χ : Multiplicative Q →* C)
    (c' c'' : ℕ) (y' : Fin c' → C) (y'' : Fin c'' → C) (z : Ideal C) [z.IsPrime]
    [CharP (ResidueField (Localization.AtPrime z)) p],
    RecognitionHypotheses p Q C χ y' y'' z → ((algebraMap C (Localization.AtPrime z)).comp (toricPolynomialLift (p := p) χ (Fin.append y' y''))).Flat

def ExistsAwayRelativelyPerfectOfFlat (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (C : Type u) [CommRing C] [CharP C p] (χ : Multiplicative Q →* C)
    (c' c'' : ℕ) (y' : Fin c' → C) (y'' : Fin c'' → C) (z : Ideal C) [z.IsPrime]
    [CharP (ResidueField (Localization.AtPrime z)) p],
    RecognitionHypotheses p Q C χ y' y'' z → ((algebraMap C (Localization.AtPrime z)).comp (toricPolynomialLift (p := p) χ (Fin.append y' y''))).Flat →
    ∃ h : C, ∃ hh : h ∉ z, (haveI := charP_away z h hh; letI := (toricPolynomialToAway (p := p) χ (Fin.append y' y'') h).toAlgebra;
      haveI := ToricRelativeFrobenius.charP_toricPolynomialRing (p := p) Q (c' + c''); IsRelativelyPerfect p (ToricPolynomialRing (ZMod p) Q (c' + c'')) (Localization.Away h))

def RelativeFrobeniusBijectiveAtOfFlat (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (C : Type u) [CommRing C] [CharP C p] (χ : Multiplicative Q →* C)
    (c' c'' : ℕ) (y' : Fin c' → C) (y'' : Fin c'' → C) (z : Ideal C) [z.IsPrime]
    [CharP (ResidueField (Localization.AtPrime z)) p],
    RecognitionHypotheses p Q C χ y' y'' z → ((algebraMap C (Localization.AtPrime z)).comp (toricPolynomialLift (p := p) χ (Fin.append y' y''))).Flat →
    (letI := (toricPolynomialLift (p := p) χ (Fin.append y' y'')).toAlgebra; haveI := ToricRelativeFrobenius.charP_toricPolynomialRing (p := p) Q (c' + c'');
      ∃ g g' : C, g ∉ z ∧ g' ∉ z ∧
        (∀ x, relativeFrobenius (p := p) (ToricPolynomialRing (ZMod p) Q (c' + c'')) C x = 0 →
          (g ⊗ₜ[ToricPolynomialRing (ZMod p) Q (c' + c'')] (1 : FrobeniusTwist p (ToricPolynomialRing (ZMod p) Q (c' + c'')))) * x = 0) ∧
        ∀ c : C, ∃ x, relativeFrobenius (p := p) (ToricPolynomialRing (ZMod p) Q (c' + c'')) C x = g' * c)

theorem existsAwayRelativelyPerfectOfFlat_of_relativeFrobeniusBijectiveAt (hL : RelativeFrobeniusBijectiveAtOfFlat.{u} p) : ExistsAwayRelativelyPerfectOfFlat.{u} p := by
  intro r Q C _ _ χ c' c'' y' y'' z _ _ H hflat
  letI := (toricPolynomialLift (p := p) χ (Fin.append y' y'')).toAlgebra
  haveI := ToricRelativeFrobenius.charP_toricPolynomialRing (p := p) Q (c' + c'')
  obtain ⟨g, g', hg, hg', hK, hC⟩ := hL Q C χ c' c'' y' y'' z H hflat
  have hgg : g * g' ∉ z := fun hm => (‹z.IsPrime›.mem_or_mem hm).elim hg hg'
  refine ⟨g * g', hgg, ?_⟩
  have hrel := isRelativelyPerfect_away (p := p) (A := ToricPolynomialRing (ZMod p) Q (c' + c'')) g g' (charP_away z _ hgg) hK hC
  convert hrel using 2
  exact Algebra.algebra_ext _ _ (fun a => (IsScalarTower.algebraMap_apply _ C _ a).symm)

def ExistsAwayFlatOfRelativelyPerfect (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (C : Type u) [CommRing C] [CharP C p] (χ : Multiplicative Q →* C)
    (c' c'' : ℕ) (y' : Fin c' → C) (y'' : Fin c'' → C) (z : Ideal C) [z.IsPrime]
    [CharP (ResidueField (Localization.AtPrime z)) p],
    RecognitionHypotheses p Q C χ y' y'' z → ∀ h : C, ∀ hh : h ∉ z,
    (haveI := charP_away z h hh; letI := (toricPolynomialToAway (p := p) χ (Fin.append y' y'') h).toAlgebra;
      haveI := ToricRelativeFrobenius.charP_toricPolynomialRing (p := p) Q (c' + c''); IsRelativelyPerfect p (ToricPolynomialRing (ZMod p) Q (c' + c'')) (Localization.Away h)) →
    ∃ h' : C, ∃ hh' : h' ∉ z, (toricPolynomialToAway (p := p) χ (Fin.append y' y'') h').Flat ∧
      (haveI := charP_away z h' hh'; letI := (toricPolynomialToAway (p := p) χ (Fin.append y' y'') h').toAlgebra;
      haveI := ToricRelativeFrobenius.charP_toricPolynomialRing (p := p) Q (c' + c''); IsRelativelyPerfect p (ToricPolynomialRing (ZMod p) Q (c' + c'')) (Localization.Away h'))

theorem recognitionLemma_of_existsAwayRelativelyPerfectOfFlat (h1 : LocalizationFlatOverToricPolynomial.{u} p) (h2 : ExistsAwayRelativelyPerfectOfFlat.{u} p) (h3 : ExistsAwayFlatOfRelativelyPerfect.{u} p) : RecognitionLemma.{u} p := by
  intro r Q C _ _ χ c' c'' y' y'' z _ _ H
  obtain ⟨h, hh, hrel⟩ := h2 Q C χ c' c'' y' y'' z H (h1 Q C χ c' c'' y' y'' z H)
  obtain ⟨h', hh', hfl, hrel'⟩ := h3 Q C χ c' c'' y' y'' z H h hh hrel
  refine ⟨h', hh', charP_away z h' hh', ?_, hfl, hrel'⟩
  have := charP_away z h' hh'
  exact finite_frobenius_of_isLocalization (Submonoid.powers h') H.ffin

theorem recognitionLemma_of_relativeFrobeniusBijectiveAtOfFlat (h1 : LocalizationFlatOverToricPolynomial.{u} p) (h2 : RelativeFrobeniusBijectiveAtOfFlat.{u} p) (h3 : ExistsAwayFlatOfRelativelyPerfect.{u} p) : RecognitionLemma.{u} p :=
  recognitionLemma_of_existsAwayRelativelyPerfectOfFlat h1 (existsAwayRelativelyPerfectOfFlat_of_relativeFrobeniusBijectiveAt h2) h3

theorem frobenius_finite_of_finiteType {A B : Type*} [CommRing A] [CommRing B] [CharP A p] [CharP B p] (f : A →+* B)
    (hf : f.FiniteType) (hA : (frobenius A p).Finite) : (frobenius B p).Finite := by
  have hc : (frobenius B p).comp f = f.comp (frobenius A p) := by
    ext a; simp [frobenius_def, map_pow]
  have h1 : ((frobenius B p).comp f).FiniteType := by rw [hc]; exact hf.comp hA.finiteType
  have h2 : (frobenius B p).FiniteType := RingHom.FiniteType.of_comp_finiteType h1
  refine RingHom.IsIntegral.to_finite (fun b => ?_) h2
  refine ⟨Polynomial.X ^ p - Polynomial.C b, Polynomial.monic_X_pow_sub_C b (Fact.out : p.Prime).ne_zero, ?_⟩
  simp [frobenius_def]

open scoped AlgebraMonoidAlgebra in
theorem flat_algebraMap_addMonoidAlgebra (κ : Type u) [Field κ] [Algebra (ZMod p) κ] :
    (algebraMap (AddMonoidAlgebra (ZMod p) Q) (AddMonoidAlgebra κ Q)).Flat := by
  rw [RingHom.flat_algebraMap_iff]
  exact Module.Flat.isBaseChange (ZMod p) (AddMonoidAlgebra (ZMod p) Q) κ (AddMonoidAlgebra κ Q)
    (Algebra.IsPushout.out)

noncomputable def monomialChar (κ : Type u) [Field κ] (Rb : Type u) [CommRing Rb] [Algebra (AddMonoidAlgebra κ Q) Rb] :
    Multiplicative Q →* Rb :=
  (algebraMap (AddMonoidAlgebra κ Q) Rb : AddMonoidAlgebra κ Q →* Rb).comp (AddMonoidAlgebra.of κ Q)

structure IsToricPBasisChartAt (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (Q : AddSubmonoid (Fin r → ℤ))
    (Rb : Type u) [CommRing Rb] [CharP Rb p] [Algebra (AddMonoidAlgebra κ Q) Rb] {c' c'' : ℕ} (y' : Fin c' → Rb)
    (y'' : Fin c'' → Rb) (z : Ideal Rb) [z.IsPrime] [CharP (ResidueField (Localization.AtPrime z)) p] : Prop where
  toric : IsToric Q
  sharp : IsSharp Q
  ffinK : (frobenius κ p).Finite
  ftype : Algebra.FiniteType (AddMonoidAlgebra κ Q) Rb
  flat : Module.Flat (AddMonoidAlgebra κ Q) Rb
  chi_mem : ∀ q : Q, q ≠ 0 → monomialChar (Q := Q) κ Rb (Multiplicative.ofAdd q) ∈ z
  reg : IsRegularLocalRing
    (Localization.AtPrime z ⧸ (nonzeroChartIdeal (monomialChar (Q := Q) κ Rb)).map (algebraMap Rb (Localization.AtPrime z)))
  dim : ringKrullDim
    (Localization.AtPrime z ⧸ (nonzeroChartIdeal (monomialChar (Q := Q) κ Rb)).map (algebraMap Rb (Localization.AtPrime z))) =
    ((c' : ℕ∞) : WithBot ℕ∞)
  rsop : maximalIdeal (Localization.AtPrime z) =
    (nonzeroChartIdeal (monomialChar (Q := Q) κ Rb)).map (algebraMap Rb (Localization.AtPrime z)) ⊔
      Ideal.span (Set.range fun i => algebraMap Rb (Localization.AtPrime z) (y' i))
  pbasis : IsPBasis p (fun j => residue (Localization.AtPrime z) (algebraMap Rb (Localization.AtPrime z) (y'' j)))

open scoped AlgebraMonoidAlgebra in
theorem monoidAlgebraLift_monomialChar (κ : Type u) [Field κ] [CharP κ p] [Algebra (ZMod p) κ] (Rb : Type u) [CommRing Rb] [CharP Rb p]
    [Algebra (AddMonoidAlgebra κ Q) Rb] :
    monoidAlgebraLift (p := p) (monomialChar (Q := Q) κ Rb) =
      (algebraMap (AddMonoidAlgebra κ Q) Rb).comp (algebraMap (AddMonoidAlgebra (ZMod p) Q) (AddMonoidAlgebra κ Q)) := by
  refine AddMonoidAlgebra.ringHom_ext (fun a => ?_) (fun q => ?_)
  · have := RingHom.congr_fun (Subsingleton.elim
      ((monoidAlgebraLift (p := p) (monomialChar (Q := Q) κ Rb)).comp AddMonoidAlgebra.singleZeroRingHom)
      (((algebraMap (AddMonoidAlgebra κ Q) Rb).comp
        (algebraMap (AddMonoidAlgebra (ZMod p) Q) (AddMonoidAlgebra κ Q))).comp AddMonoidAlgebra.singleZeroRingHom)) a
    simpa using this
  · simp [monoidAlgebraLift, monomialChar, AddMonoidAlgebra.liftNCRingHom_single]

open scoped AlgebraMonoidAlgebra in
theorem existsAwayFFiniteFlatRelPerf_of_isToricPBasisChartAt (h3 : RecognitionLemma.{u} p) (κ : Type u) [Field κ] [CharP κ p] (Q : AddSubmonoid (Fin r → ℤ))
    (Rb : Type u) [CommRing Rb] [CharP Rb p] [Algebra (AddMonoidAlgebra κ Q) Rb] {c' c'' : ℕ} (y' : Fin c' → Rb)
    (y'' : Fin c'' → Rb) (z : Ideal Rb) [z.IsPrime] [CharP (ResidueField (Localization.AtPrime z)) p]
    (H : IsToricPBasisChartAt p κ Q Rb y' y'' z) : ExistsAwayFFiniteFlatRelPerf p Q Rb (monomialChar (Q := Q) κ Rb) y' y'' z := by
  letI : Algebra (ZMod p) κ := ZMod.algebra κ p
  have : AddMonoid.FG Q := (AddMonoid.fg_iff_addSubmonoid_fg Q).mpr H.toric.1
  have := H.ftype
  have := H.flat
  have hfκQ : (algebraMap κ (AddMonoidAlgebra κ Q)).FiniteType := RingHom.finiteType_algebraMap.mpr inferInstance
  have : IsNoetherianRing (AddMonoidAlgebra κ Q) := Algebra.FiniteType.isNoetherianRing κ _
  have hnoeth : IsNoetherianRing Rb := Algebra.FiniteType.isNoetherianRing (AddMonoidAlgebra κ Q) Rb
  have hffin : (frobenius Rb p).Finite :=
    frobenius_finite_of_finiteType ((algebraMap _ Rb).comp (algebraMap κ (AddMonoidAlgebra κ Q)))
      ((RingHom.finiteType_algebraMap.mpr H.ftype).comp hfκQ) H.ffinK
  refine h3 Q Rb (monomialChar (Q := Q) κ Rb) c' c'' y' y'' z
    ⟨H.toric, H.sharp, hnoeth, hffin, H.chi_mem, ⟨1, ?_, ?_⟩, H.reg, H.dim, H.rsop, H.pbasis⟩
  · exact fun h => ‹z.IsPrime›.ne_top ((Ideal.eq_top_iff_one z).mpr h)
  · rw [monoidAlgebraLift_monomialChar]
    exact ((flat_algebraMap_addMonoidAlgebra (p := p) (Q := Q) κ).comp (RingHom.flat_algebraMap_iff.mpr H.flat)).comp
      (RingHom.flat_algebraMap_iff.mpr inferInstance)

end FlatRelativelyPerfectRecognition
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts

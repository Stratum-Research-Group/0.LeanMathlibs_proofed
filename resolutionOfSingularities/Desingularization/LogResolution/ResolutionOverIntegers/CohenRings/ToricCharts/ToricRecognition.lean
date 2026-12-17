import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.RelativelyPerfectFormallyEtale
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.NilpotentLifting
import Mathlib.RingTheory.RegularLocalRing.Defs
universe u v

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace FlatRelativelyPerfectRecognition
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing

variable {p : ℕ} [Fact p.Prime] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}

noncomputable def monoidAlgebraLift {C : Type u} [CommRing C] [CharP C p] (χ : Multiplicative Q →* C) :
    AddMonoidAlgebra (ZMod p) Q →+* C :=
  AddMonoidAlgebra.liftNCRingHom (ZMod.castHom (dvd_refl p) C) χ (fun _ _ => Commute.all _ _)

noncomputable def toricPolynomialLift {C : Type u} [CommRing C] [CharP C p] {c : ℕ} (χ : Multiplicative Q →* C) (y : Fin c → C) :
    ToricPolynomialRing (ZMod p) Q c →+* C :=
  MvPolynomial.eval₂Hom (monoidAlgebraLift (p := p) χ) y

def nonzeroChartIdeal {C : Type u} [CommRing C] (χ : Multiplicative Q →* C) : Ideal C :=
  Ideal.span (Set.range fun q : {q : Q // q ≠ 0} => χ (Multiplicative.ofAdd q.1))

structure RecognitionHypotheses (p : ℕ) [Fact p.Prime] (Q : AddSubmonoid (Fin r → ℤ)) (C : Type u) [CommRing C] [CharP C p]
    (χ : Multiplicative Q →* C) {c' c'' : ℕ} (y' : Fin c' → C) (y'' : Fin c'' → C) (z : Ideal C) [z.IsPrime]
    [CharP (ResidueField (Localization.AtPrime z)) p] : Prop where
  toric : IsToric Q
  sharp : IsSharp Q
  noeth : IsNoetherianRing C
  ffin : (frobenius C p).Finite
  chi_mem : ∀ q : Q, q ≠ 0 → χ (Multiplicative.ofAdd q) ∈ z
  flat0 : ∃ h0 : C, h0 ∉ z ∧ ((algebraMap C (Localization.Away h0)).comp (monoidAlgebraLift (p := p) χ)).Flat
  reg : IsRegularLocalRing (Localization.AtPrime z ⧸ (nonzeroChartIdeal χ).map (algebraMap C (Localization.AtPrime z)))
  dim : ringKrullDim (Localization.AtPrime z ⧸ (nonzeroChartIdeal χ).map (algebraMap C (Localization.AtPrime z))) =
    ((c' : ℕ∞) : WithBot ℕ∞)
  rsop : maximalIdeal (Localization.AtPrime z) = (nonzeroChartIdeal χ).map (algebraMap C (Localization.AtPrime z)) ⊔
    Ideal.span (Set.range fun i => algebraMap C (Localization.AtPrime z) (y' i))
  pbasis : IsPBasis p (fun j => residue (Localization.AtPrime z) (algebraMap C (Localization.AtPrime z) (y'' j)))

def IsFFiniteFlatRelPerf (p : ℕ) [Fact p.Prime] (Q : AddSubmonoid (Fin r → ℤ)) (c : ℕ) (B : Type u) [CommRing B] (hB : CharP B p)
    (φ : ToricPolynomialRing (ZMod p) Q c →+* B) : Prop :=
  (frobenius B p).Finite ∧ φ.Flat ∧
    (letI := φ.toAlgebra; haveI := ToricRelativeFrobenius.charP_toricPolynomialRing (p := p) Q c; IsRelativelyPerfect p (ToricPolynomialRing (ZMod p) Q c) B)

def ExistsAwayFFiniteFlatRelPerf (p : ℕ) [Fact p.Prime] (Q : AddSubmonoid (Fin r → ℤ)) (C : Type u) [CommRing C] [CharP C p]
    (χ : Multiplicative Q →* C) {c' c'' : ℕ} (y' : Fin c' → C) (y'' : Fin c'' → C) (z : Ideal C) : Prop :=
  ∃ h : C, h ∉ z ∧ ∃ hB : CharP (Localization.Away h) p,
    IsFFiniteFlatRelPerf p Q (c' + c'') (Localization.Away h) hB ((algebraMap C _).comp (toricPolynomialLift (p := p) χ (Fin.append y' y'')))

def RecognitionLemma (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (C : Type u) [CommRing C] [CharP C p] (χ : Multiplicative Q →* C)
    (c' c'' : ℕ) (y' : Fin c' → C) (y'' : Fin c'' → C) (z : Ideal C) [z.IsPrime]
    [CharP (ResidueField (Localization.AtPrime z)) p],
    RecognitionHypotheses p Q C χ y' y'' z → ExistsAwayFFiniteFlatRelPerf p Q C χ y' y'' z

def MiracleFlatness : Prop :=
  ∀ (A : Type u) (B : Type v) [CommRing A] [CommRing B] [IsRegularLocalRing A] [IsRegularLocalRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)],
    ringKrullDim B = ringKrullDim A + ringKrullDim (B ⧸ (maximalIdeal A).map (algebraMap A B)) → Module.Flat A B

theorem finite_frobenius_of_isLocalization {A L : Type u} [CommRing A] [CommRing L]
    [Algebra A L] (M : Submonoid A) [IsLocalization M L] [CharP A p] [CharP L p]
    (h : (frobenius A p).Finite) : (frobenius L p).Finite := by
  have : IsLocalization (M.map (frobenius A p)) L := by
    refine (IsLocalization.iff_of_le_of_exists_dvd (M.map (frobenius A p)) M ?_ ?_).mpr inferInstance
    · rintro _ ⟨s, hs, rfl⟩
      simpa [frobenius_def] using pow_mem hs p
    · intro n hn
      exact ⟨n ^ p, ⟨n, hn, by simp [frobenius_def]⟩, dvd_pow_self n (Fact.out : p.Prime).ne_zero⟩
  have := RingHom.finite_localizationPreserves (frobenius A p) M L L h
  convert this using 1
  apply IsLocalization.ringHom_ext M
  ext a
  simp [frobenius_def, map_pow]

theorem charP_away {C : Type u} [CommRing C] [CharP C p] (z : Ideal C) [z.IsPrime] (h : C) (hh : h ∉ z) :
    CharP (Localization.Away h) p := by
  have hdisj : Disjoint (Submonoid.powers h : Set C) z := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact hh (‹z.IsPrime›.mem_of_pow_mem n hn)
  have hP := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers h) (Localization.Away h) z ‹_› hdisj
  have : Nontrivial (Localization.Away h) := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    exact hP.ne_top (Subsingleton.elim _ _)
  refine (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr ?_
  rw [← map_natCast (algebraMap C (Localization.Away h)), CharP.cast_eq_zero, map_zero]

noncomputable abbrev toricPolynomialToAway {C : Type u} [CommRing C] [CharP C p] (χ : Multiplicative Q →* C) {c : ℕ} (y : Fin c → C)
    (h : C) : ToricPolynomialRing (ZMod p) Q c →+* Localization.Away h :=
  (algebraMap C (Localization.Away h)).comp (toricPolynomialLift (p := p) χ y)

section
variable {A : Type*} {C : Type u} [CommRing A] [CommRing C] [Algebra A C] [CharP A p] [CharP C p]

noncomputable def relativeFrobenius (A : Type*) (C : Type u) [CommRing A] [CommRing C] [Algebra A C] [CharP A p] [CharP C p] :
    TensorProduct A C (FrobeniusTwist p A) →+* C :=
  ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricRelativeFrobenius.relativeFrobenius (p := p) A C).toRingHom : TensorProduct A (FrobeniusTwist p A) C →+* FrobeniusTwist p C).comp
    (Algebra.TensorProduct.comm A C (FrobeniusTwist p A)).toRingEquiv.toRingHom

omit [CharP C p] in
theorem relativeFrobenius_tmul [CharP C p] (c : C) (a : FrobeniusTwist p A) :
    relativeFrobenius (p := p) A C (c ⊗ₜ[A] a) = c ^ p * algebraMap A C a := by
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricRelativeFrobenius.relativeFrobenius_tmul (p := p) A C a c
  simp only [relativeFrobenius]
  rw [mul_comm]
  exact this

theorem isRelativelyPerfect_away (g g' : C) (hB : CharP (Localization.Away (g * g')) p)
    (hK : ∀ x, relativeFrobenius (p := p) A C x = 0 → (g ⊗ₜ[A] (1 : FrobeniusTwist p A)) * x = 0)
    (hC : ∀ c : C, ∃ x, relativeFrobenius (p := p) A C x = g' * c) :
    IsRelativelyPerfect p A (Localization.Away (g * g')) := by
  set h := g * g' with hh
  set L := Localization.Away h
  let ρ := relativeFrobenius (p := p) A C
  let ρL := relativeFrobenius (p := p) A L
  let ι : TensorProduct A C (FrobeniusTwist p A) →ₐ[A] TensorProduct A L (FrobeniusTwist p A) :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom A C L) (AlgHom.id A (FrobeniusTwist p A))
  let inv : L := IsLocalization.Away.invSelf h
  have hinv : algebraMap C L h * inv = 1 := IsLocalization.Away.mul_invSelf h
  have hcomm : ∀ x, ρL (ι x) = algebraMap C L (ρ x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c a =>
      simp only [ι, Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom', AlgHom.coe_id, id_eq, ρL, ρ,
        relativeFrobenius_tmul, map_mul, map_pow]
      congr 1
    | add x y hx hy => simp only [map_add, hx, hy]
  let u : TensorProduct A L (FrobeniusTwist p A) := inv ⊗ₜ[A] (1 : FrobeniusTwist p A)
  let H : TensorProduct A C (FrobeniusTwist p A) := h ⊗ₜ[A] (1 : FrobeniusTwist p A)
  have hu : u * ι H = 1 := by
    simp only [u, H, ι, Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom', AlgHom.coe_id, id_eq,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [mul_comm, hinv]
    rfl
  have hform : ∀ y, ∃ v N, y = u ^ N * ι v := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by simp⟩
    | tmul l a =>
      obtain ⟨⟨c, _, n, rfl⟩, hc⟩ := IsLocalization.surj (Submonoid.powers h) l
      refine ⟨c ⊗ₜ[A] a, n, ?_⟩
      have hl : l = inv ^ n * algebraMap C L c := by
        simp only at hc
        rw [← hc, map_pow, mul_comm l, ← mul_assoc, ← mul_pow, mul_comm inv, hinv, one_pow, one_mul]
      simp only [u, ι, Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom', AlgHom.coe_id, id_eq, hl]
      rw [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    | add y1 y2 h1 h2 =>
      obtain ⟨v1, N1, rfl⟩ := h1
      obtain ⟨v2, N2, rfl⟩ := h2
      refine ⟨H ^ N2 * v1 + H ^ N1 * v2, N1 + N2, ?_⟩
      have e1 : u ^ (N1 + N2) * ι H ^ N2 = u ^ N1 := by
        rw [pow_add, mul_assoc, ← mul_pow, hu, one_pow, mul_one]
      have e2 : u ^ (N1 + N2) * ι H ^ N1 = u ^ N2 := by
        rw [add_comm, pow_add, mul_assoc, ← mul_pow, hu, one_pow, mul_one]
      rw [map_add, map_mul, map_mul, map_pow, map_pow, mul_add, ← mul_assoc, ← mul_assoc, e1, e2]
  have hunitL : IsUnit (algebraMap C L h) := ⟨⟨_, inv, hinv, by rw [mul_comm]; exact hinv⟩, rfl⟩
  have hunitg : IsUnit (algebraMap C L g) := by
    have e : algebraMap C L g * (algebraMap C L g' * inv) = 1 := by
      rw [← mul_assoc, ← map_mul, ← hh]; exact hinv
    exact ⟨⟨_, _, e, by rw [mul_comm]; exact e⟩, rfl⟩
  have hιunit : ∀ x : C, IsUnit (algebraMap C L x) → IsUnit (ι (x ⊗ₜ[A] (1 : FrobeniusTwist p A))) := by
    intro x hx
    have : ι (x ⊗ₜ[A] (1 : FrobeniusTwist p A)) = Algebra.TensorProduct.includeLeftRingHom (algebraMap C L x) := by
      simp [ι]
    rw [this]
    exact hx.map _
  have hρu : ρL u = inv ^ p := by
    have : ρL u = inv ^ p * algebraMap A L (1 : A) := relativeFrobenius_tmul inv (1 : FrobeniusTwist p A)
    rw [this, map_one, mul_one]
  have hinvunit : IsUnit inv := ⟨⟨inv, _, by rw [mul_comm]; exact hinv, hinv⟩, rfl⟩
  refine ⟨ρL, fun b a => relativeFrobenius_tmul b a, fun y1 y2 hy => ?_, ?_⟩
  · rw [← sub_eq_zero] at hy ⊢
    rw [← map_sub] at hy
    obtain ⟨v, N, hv⟩ := hform (y1 - y2)
    rw [hv] at hy ⊢
    rw [map_mul, map_pow, hρu, hcomm] at hy
    have h0 : algebraMap C L (ρ v) = 0 := ((hinvunit.pow p).pow N).mul_right_eq_zero.mp hy
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers h) L (ρ v)).mp h0
    simp only at hn
    have hx : ρ (H ^ n * v) = 0 := by
      have hH : ρ H = h ^ p := by
        have : ρ H = h ^ p * algebraMap A C (1 : A) := relativeFrobenius_tmul h (1 : FrobeniusTwist p A)
        rw [this, map_one, mul_one]
      obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos (Fact.out : p.Prime).pos).symm⟩
      rw [map_mul, map_pow, hH, ← pow_mul, mul_comm p n, pow_mul]
      have e : (h ^ n) ^ p = (h ^ n) ^ k * h ^ n := by rw [hk, pow_succ]
      rw [e, mul_assoc, hn, mul_zero]
    have hgx := congrArg ι (hK _ hx)
    rw [map_mul, map_mul, map_pow, map_zero] at hgx
    have hHu : IsUnit (ι H) := hιunit h hunitL
    have := ((hιunit g hunitg).mul (hHu.pow n)).mul_right_eq_zero.mp (by rw [← mul_assoc] at hgx; exact hgx)
    rw [this, mul_zero]
  · have hrange : ∀ x, algebraMap C L (ρ x) ∈ ρL.range := fun x => ⟨ι x, hcomm x⟩
    have hg' : ∀ c : C, algebraMap C L (g' * c) ∈ ρL.range := by
      intro c
      obtain ⟨x, hx⟩ := hC c
      rw [← hx]
      exact hrange x
    obtain ⟨k, hk⟩ : ∃ k, p = k + 2 := ⟨p - 2, by have := (Fact.out : p.Prime).two_le; omega⟩
    have hinvr : inv ∈ ρL.range := by
      have e : inv = algebraMap C L (g' * (g * h ^ k)) * inv ^ p := by
        have : g' * (g * h ^ k) = h ^ (k + 1) := by rw [hh]; ring
        rw [this, hk, map_pow, pow_succ inv (k + 1), ← mul_assoc, ← mul_pow, hinv, one_pow, one_mul]
      rw [e]
      exact ρL.range.mul_mem (hg' _) ⟨u, hρu⟩
    have hC' : ∀ c : C, algebraMap C L c ∈ ρL.range := by
      intro c
      have e : algebraMap C L c = algebraMap C L (g' * (c * g)) * inv := by
        rw [show g' * (c * g) = c * h by rw [hh]; ring, map_mul, mul_assoc, hinv, mul_one]
      rw [e]
      exact ρL.range.mul_mem (hg' _) hinvr
    intro l
    obtain ⟨⟨c, _, n, rfl⟩, hc⟩ := IsLocalization.surj (Submonoid.powers h) l
    simp only at hc
    have hl : l = inv ^ n * algebraMap C L c := by
      rw [← hc, map_pow, mul_comm l, ← mul_assoc, ← mul_pow, mul_comm inv, hinv, one_pow, one_mul]
    rw [hl]
    exact ρL.range.mul_mem (ρL.range.pow_mem hinvr n) (hC' c)

end

end FlatRelativelyPerfectRecognition
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts

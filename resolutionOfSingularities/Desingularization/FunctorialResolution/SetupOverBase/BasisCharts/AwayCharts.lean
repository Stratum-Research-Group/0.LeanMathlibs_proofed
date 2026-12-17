import Desingularization.FunctorialResolution.SetupOverBase.StepConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.ChartDimension
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DimensionDecomposition.DimensionDecomposition
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ExceptionalGenerator
import Desingularization.FunctorialResolution.FormalTubes.AdmissibleExponents.CotangentTorsion
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

open Polynomial TensorProduct Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension

namespace Desingularization.FunctorialResolution.SetupOverBase.BasisCharts

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

private lemma smoothOfDimension_congr_algebra {D : ℕ} {R S : Type u} [CommRing R] [CommRing S] (i j : Algebra R S)
    (h : @algebraMap R S _ _ i = @algebraMap R S _ _ j) : SmoothOfDimension D R S i ↔ SmoothOfDimension D R S j := by
  have : i = j := Algebra.algebra_ext i j (fun r => DFunLike.congr_fun h r)
  subst this
  rfl

lemma good_away_chart_iff (k : Type u) [Field k] [Algebra k A] (Q : BigradedData A K) (D : ℕ) {n n' : ℕ} {m₁ m₂ : K}
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    SmoothOfDimension D k[X] (Localization.Away (Q.chartParameter h₁ h₂)) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartDimension.polynomialAlgebraOf (chartScalars k Q h₁ h₂) (chartCoordinate Q h₁ h₂)) ↔
    (letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
     letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
     Algebra.Smooth k[X] (Localization.Away (Q.chartParameter h₁ h₂)) ∧
     ∀ P : PrimeSpectrum (Localization.Away (Q.chartParameter h₁ h₂)),
      Module.finrank P.asIdeal.ResidueField (TensorProduct (Localization.Away (Q.chartParameter h₁ h₂))
        P.asIdeal.ResidueField (KaehlerDifferential k[X] (Localization.Away (Q.chartParameter h₁ h₂)))) = D) := by
  letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
  letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
  refine (smoothOfDimension_congr_algebra (D := D) _ inferInstance ?_).trans Iff.rfl
  apply Polynomial.ringHom_ext
  · intro a
    rw [IsScalarTower.algebraMap_apply k[X] (Q.Chart h₁ h₂) (Localization.Away (Q.chartParameter h₁ h₂)) (C a)]
    change (Polynomial.eval₂RingHom (chartScalars k Q h₁ h₂) (chartCoordinate Q h₁ h₂)) (C a) = _
    simp [chartScalars, _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf,
      RingHom.algebraMap_toAlgebra]
  · rw [IsScalarTower.algebraMap_apply k[X] (Q.Chart h₁ h₂) (Localization.Away (Q.chartParameter h₁ h₂)) X]
    change (Polynomial.eval₂RingHom (chartScalars k Q h₁ h₂) (chartCoordinate Q h₁ h₂)) X = _
    simp [chartCoordinate, _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf,
      RingHom.algebraMap_toAlgebra]

lemma chartParameter_mul (Q : BigradedData A K) {n n' : ℕ} {m₁ m₂ : K} (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) :
    Q.chartParameter h₁ h₂ * algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator h₁ * Q.generator h₂) =
      algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator (Q.piece_step 0 n' h₂) * Q.generator h₁) := by
  unfold BigradedData.chartParameter
  rw [mul_assoc, mul_comm (IsLocalization.Away.invSelf _), IsLocalization.Away.mul_invSelf, mul_one]

end

section

lemma smooth_of_subsingleton {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] [Subsingleton S] :
    Algebra.Smooth R S := by
  haveI : IsLocalization.Away (0 : R) S := (isLocalization_iff (Submonoid.powers (0 : R)) S).2
    ⟨fun _ => isUnit_of_subsingleton _, fun _ => ⟨(0, 1), Subsingleton.elim _ _⟩,
      fun {_ _} _ => ⟨⟨0, 1, pow_one 0⟩, by simp⟩⟩
  exact Algebra.Smooth.of_isLocalization_Away (0 : R)

lemma false_of_primeSpectrum_of_subsingleton {S : Type u} [CommRing S] [Subsingleton S] (P : PrimeSpectrum S) : False := by
  exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by
    rw [Subsingleton.elim (1 : S) 0]; exact P.asIdeal.zero_mem))

lemma mem_ideal_of_subsingleton {S : Type u} [CommRing S] [Subsingleton S] (I : Ideal S) (x : S) : x ∈ I := by
  rw [Subsingleton.elim x 0]
  exact I.zero_mem

lemma smul_eq_zero_of_subsingleton {S M : Type u} [CommRing S] [Subsingleton S] [AddCommGroup M] [Module S M]
    (s : S) (x : M) : s • x = 0 := by
  rw [Subsingleton.elim s 0, zero_smul]

end

section

variable {k : Type u} [Field k] {S S' : Type u} [CommRing S] [CommRing S'] [Algebra k S] [Algebra k S']
  [Algebra S S'] [IsScalarTower k S S'] (N : Submonoid S) [IsLocalization N S']

include N in
theorem cotangentTorsionBound_of_algebraMap (T : S) (T' : S') (hT : T' = algebraMap S S' T) (h₃ : ℕ)
    (H : letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) T; ∀ x : Algebra.H1Cotangent k[X] S, T ^ h₃ • x = 0) :
    letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) T'
    ∀ x : Algebra.H1Cotangent k[X] S', T' ^ h₃ • x = 0 := by
  subst hT
  letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) T
  letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (algebraMap S S' T)
  haveI : IsScalarTower k[X] S S' :=
    _root_.Desingularization.FunctorialResolution.FormalTubes.CotangentAnnihilatorLocalization.isScalarTower_polynomial T
  intro x
  obtain ⟨⟨y, m⟩, rfl⟩ := IsLocalizedModule.mk'_surjective N (Algebra.H1Cotangent.map k[X] k[X] S S') x
  simp only [Function.uncurry]
  rw [← map_pow, algebraMap_smul, ← IsLocalizedModule.mk'_smul, H y,
    IsLocalizedModule.mk'_zero]

include N in
theorem fittingIdeal_pow_mem_of_algebraMap (T : S) (T' : S') (hT : T' = algebraMap S S' T) (j h : ℕ)
    (hfg : letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) T; Algebra.FiniteType k[X] S)
    (H : letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) T; T ^ h ∈ fittingIdeal S (KaehlerDifferential k[X] S) j) :
    letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) T'
    T' ^ h ∈ fittingIdeal S' (KaehlerDifferential k[X] S') j := by
  subst hT
  letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) T
  letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (algebraMap S S' T)
  haveI : IsScalarTower k[X] S S' :=
    _root_.Desingularization.FunctorialResolution.FormalTubes.CotangentAnnihilatorLocalization.isScalarTower_polynomial T
  haveI : Algebra.FiniteType k[X] S := hfg
  haveI : Algebra.FormallyEtale S S' := Algebra.FormallyEtale.of_isLocalization N
  haveI : Module.Finite S (KaehlerDifferential k[X] S) := KaehlerDifferential.finite k[X] S
  rw [← _root_.Desingularization.FunctorialResolution.FormalTubes.KaehlerLocalization.fittingIdeal_eq_of_linearEquiv
      (KaehlerDifferential.isBaseChange_of_formallyEtale k[X] S S').equiv j,
    _root_.Desingularization.FunctorialResolution.FormalTubes.fittingIdeal_baseChange S S' _ j inferInstance,
    ← map_pow]
  exact Ideal.mem_map_of_mem _ H

end

section

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]

theorem cotangentTorsionBound_of_span_eq_top (T : R) (h₃ : ℕ) (s : Set R) (hs : Ideal.span s = ⊤)
    (H : ∀ r ∈ s, letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (algebraMap R (Localization.Away r) T)
      ∀ x : Algebra.H1Cotangent k[X] (Localization.Away r), (algebraMap R (Localization.Away r) T) ^ h₃ • x = 0) :
    letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) T; ∀ x : Algebra.H1Cotangent k[X] R, T ^ h₃ • x = 0 := by
  letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) T
  intro x
  have key : ∀ r ∈ s, ∃ n : ℕ, r ^ n • T ^ h₃ • x = 0 := fun r hr =>
    _root_.Desingularization.FunctorialResolution.FormalTubes.AdmissibleExponents.cotangentTorsionBound_away
      (k := k) (L := Localization.Away r) r T _ rfl h₃ (H r hr) x
  have : T ^ h₃ • x ∈ (⊥ : Submodule R (Algebra.H1Cotangent k[X] R)) :=
    Submodule.mem_of_span_eq_top_of_smul_pow_mem _ s hs _ (fun r => by
      obtain ⟨n, hn⟩ := key r.1 r.2
      exact ⟨n, by rw [Submodule.mem_bot]; exact hn⟩)
  simpa using this

private lemma fittingIdeal_pow_mem_of_away_aux {R L : Type u} [CommRing R] [CommRing L] [Algebra k R] [Algebra k L]
    [Algebra R L] [IsScalarTower k R L] (r : R) [IsLocalization.Away r L] (T : R) (j h : ℕ)
    (hfg : letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) T; Algebra.FiniteType k[X] R)
    (H : letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (algebraMap R L T)
      (algebraMap R L T) ^ h ∈ fittingIdeal L (KaehlerDifferential k[X] L) j) :
    ∃ n : ℕ, r ^ n * T ^ h ∈
      (letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) T
       fittingIdeal R (KaehlerDifferential k[X] R) j) := by
  letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) T
  letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (algebraMap R L T)
  haveI : IsScalarTower k[X] R L :=
    _root_.Desingularization.FunctorialResolution.FormalTubes.CotangentAnnihilatorLocalization.isScalarTower_polynomial T
  haveI : Algebra.FiniteType k[X] R := hfg
  rw [_root_.Desingularization.FunctorialResolution.FormalTubes.KaehlerLocalization.fittingIdeal_kaehler_map
      (R := k[X]) (B := R) (B' := L) r j, ← map_pow,
    IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers r)] at H
  obtain ⟨m, ⟨n, rfl⟩, hm⟩ := H
  exact ⟨n, hm⟩

theorem fittingIdeal_pow_mem_away (T : R) (j h : ℕ) (hfg : letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) T; Algebra.FiniteType k[X] R) (s : Set R)
    (hs : Ideal.span s = ⊤)
    (H : ∀ r ∈ s, letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (algebraMap R (Localization.Away r) T)
      (algebraMap R (Localization.Away r) T) ^ h ∈
        fittingIdeal (Localization.Away r) (KaehlerDifferential k[X] (Localization.Away r)) j) :
    letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) T; T ^ h ∈ fittingIdeal R (KaehlerDifferential k[X] R) j := by
  letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) T
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ s hs _ (fun r => ?_)
  obtain ⟨r, hr⟩ := r
  obtain ⟨n, hn⟩ := fittingIdeal_pow_mem_of_away_aux (k := k) (L := Localization.Away r) r T j h hfg (H r hr)
  exact ⟨n, by simpa [smul_eq_mul] using hn⟩

end

section

variable {B K : Type u} [CommRing B] [CommRing K] [Algebra B K]

lemma span_chart_generators_eq_top (Q : BigradedData B K) {n n' : ℕ} (G₁ G₂ : Set K)
    (hG₁ : G₁ ⊆ Q.piece (n + 1, 0)) (hG₂ : G₂ ⊆ Q.piece (0, n' + 1))
    {z₁ z₂ : K} (hz₁ : z₁ ∈ Q.piece (n + 1, 0)) (hz₂ : z₂ ∈ Q.piece (0, n' + 1))
    (hs₁ : z₁ ∈ Submodule.span B G₁) (hs₂ : z₂ ∈ Submodule.span B G₂)
    (Z : Type u) [CommRing Z] [Algebra Q.bigradedAlgebra Z] (hu : IsUnit (algebraMap Q.bigradedAlgebra Z (Q.generator hz₁ * Q.generator hz₂))) :
    Ideal.span {r : Z | ∃ g₁ g₂, ∃ (k₁ : g₁ ∈ G₁) (k₂ : g₂ ∈ G₂),
      r = algebraMap Q.bigradedAlgebra Z (Q.generator (hG₁ k₁) * Q.generator (hG₂ k₂))} = ⊤ := by
  set J : Ideal Q.bigradedAlgebra := Ideal.comap (algebraMap Q.bigradedAlgebra Z) (Ideal.span {r : Z | ∃ g₁ g₂, ∃ (k₁ : g₁ ∈ G₁) (k₂ : g₂ ∈ G₂),
      r = algebraMap Q.bigradedAlgebra Z (Q.generator (hG₁ k₁) * Q.generator (hG₂ k₂))}) with hJ
  have hsp : ∀ {ν : ℕ × ℕ} (G : Set K) (hG : G ⊆ Q.piece ν) {z : K} (hzs : z ∈ Submodule.span B G) (hz : z ∈ Q.piece ν),
      Q.generator hz ∈ Submodule.span B {y : Q.bigradedAlgebra | ∃ g, ∃ (kg : g ∈ G), y = Q.generator (hG kg)} := by
    intro ν G hG z hzs
    induction hzs using Submodule.span_induction with
    | mem x hx => intro hz; exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => intro hz; rw [generator_zero]; exact Submodule.zero_mem _
    | add x y hx hy ihx ihy =>
      intro hz
      have hx' : x ∈ Q.piece ν := Submodule.span_le.2 hG hx
      have hy' : y ∈ Q.piece ν := Submodule.span_le.2 hG hy
      rw [generator_add Q hx' hy' hz]
      exact Submodule.add_mem _ (ihx hx') (ihy hy')
    | smul b x hx ihx =>
      intro hz
      have hx' : x ∈ Q.piece ν := Submodule.span_le.2 hG hx
      have : Q.generator hz = b • Q.generator hx' := by
        apply Subtype.ext
        simp [BigradedData.generator, bigradedMonomial, AddMonoidAlgebra.smul_single]
      rw [this]
      exact Submodule.smul_mem _ b (ihx hx')
  have hmul : Q.generator hz₁ * Q.generator hz₂ ∈ J := by
    have h := Submodule.mul_mem_mul (hsp G₁ hG₁ hs₁ hz₁) (hsp G₂ hG₂ hs₂ hz₂)
    rw [Submodule.span_mul_span] at h
    refine (Submodule.span_le (p := J.restrictScalars B)).2 ?_ h
    rintro _ ⟨a, ⟨g₁, k₁, rfl⟩, c, ⟨g₂, k₂, rfl⟩, rfl⟩
    exact Ideal.subset_span ⟨g₁, g₂, k₁, k₂, rfl⟩
  exact Ideal.eq_top_of_isUnit_mem _ hmul hu

end

end Desingularization.FunctorialResolution.SetupOverBase.BasisCharts

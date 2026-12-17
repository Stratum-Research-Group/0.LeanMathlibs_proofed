import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormProperties
import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.JacobianCotangentIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.DerivationCriterionCharP
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularQuotientOfLinearIndependent
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverse
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.PrimeElementsInChart
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.PrimeFactorization
universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem exists_mul_mem_of_mem_adjoin (B : Subalgebra k L) (T : Set L) (hT1 : (1 : L) ∈ T) (hTm : ∀ s ∈ T, ∀ t ∈ T, s * t ∈ T)
    (hDenomSubset : T ⊆ B) (X : Set L) (hX : ∀ g ∈ X, ∃ s ∈ T, s * g ∈ B) :
    ∀ z ∈ Algebra.adjoin k X, ∃ s ∈ T, s * z ∈ B := by
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx => exact hX x hx
  | algebraMap r => exact ⟨1, hT1, by rw [one_mul]; exact B.algebraMap_mem r⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, hsx⟩ := hx
    obtain ⟨t, ht, hty⟩ := hy
    refine ⟨s * t, hTm s hs t ht, ?_⟩
    have e : s * t * (x + y) = t * (s * x) + s * (t * y) := by ring
    rw [e]
    exact B.add_mem (B.mul_mem (hDenomSubset ht) hsx) (B.mul_mem (hDenomSubset hs) hty)
  | mul x y _ _ hx hy =>
    obtain ⟨s, hs, hsx⟩ := hx
    obtain ⟨t, ht, hty⟩ := hy
    refine ⟨s * t, hTm s hs t ht, ?_⟩
    have e : s * t * (x * y) = (s * x) * (t * y) := by ring
    rw [e]
    exact B.mul_mem hsx hty

def primeComplement (B : Subalgebra k L) (Q : Ideal B) : Set L := {w | ∃ s : B, s ∉ Q ∧ (s : L) = w}

theorem one_mem_primeComplement (B : Subalgebra k L) (Q : Ideal B) (hQ : Q.IsPrime) : (1 : L) ∈ primeComplement B Q :=
  ⟨1, fun h => hQ.ne_top ((Ideal.eq_top_iff_one Q).2 h), rfl⟩

theorem mul_mem_primeComplement (B : Subalgebra k L) (Q : Ideal B) (hQ : Q.IsPrime) :
    ∀ s ∈ primeComplement B Q, ∀ t ∈ primeComplement B Q, s * t ∈ primeComplement B Q := by
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
  exact ⟨s * t, fun h => (hQ.mem_or_mem h).elim hs ht, rfl⟩

theorem primeComplement_subset (B : Subalgebra k L) (Q : Ideal B) : primeComplement B Q ⊆ B := by
  rintro _ ⟨s, -, rfl⟩; exact s.2

theorem ne_zero_of_mem_primeComplement (B : Subalgebra k L) (Q : Ideal B) {w : L} (hw : w ∈ primeComplement B Q) : w ≠ 0 := by
  obtain ⟨s, hs, rfl⟩ := hw
  intro h0
  apply hs
  have : s = 0 := Subtype.ext h0
  rw [this]; exact Q.zero_mem

theorem le_localizationAt (B : Subalgebra k L) (Q : Ideal B) : B ≤ localizationAt B Q :=
  fun x hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_localizationAt (B : Subalgebra k L) (Q : Ideal B) {w : L} (hw : w ∈ primeComplement B Q) : w⁻¹ ∈ localizationAt B Q := by
  obtain ⟨s, hs, rfl⟩ := hw
  exact Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩)

theorem exists_mul_mem_of_mem_localizationAt (B : Subalgebra k L) (Q : Ideal B) (hQ : Q.IsPrime) :
    ∀ z ∈ localizationAt B Q, ∃ s ∈ primeComplement B Q, s * z ∈ B := by
  refine exists_mul_mem_of_mem_adjoin B (primeComplement B Q) (one_mem_primeComplement B Q hQ) (mul_mem_primeComplement B Q hQ) (primeComplement_subset B Q) _ ?_
  rintro g (hg | ⟨s, hs, rfl⟩)
  · exact ⟨1, one_mem_primeComplement B Q hQ, by rw [one_mul]; exact hg⟩
  · refine ⟨s, ⟨s, hs, rfl⟩, ?_⟩
    rw [mul_inv_cancel₀ (ne_zero_of_mem_primeComplement B Q ⟨s, hs, rfl⟩)]
    exact B.one_mem

theorem isUnitIn_localizationAt (B : Subalgebra k L) (Q : Ideal B) {w : L} (hw : w ∈ primeComplement B Q) : IsUnitIn (localizationAt B Q) w :=
  ⟨le_localizationAt B Q (primeComplement_subset B Q hw), ne_zero_of_mem_primeComplement B Q hw, inv_mem_localizationAt B Q hw⟩

end

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem isPrimeElementIn_localizationAt_of_le (B D : Subalgebra k L) (Q : Ideal B) (hQ : Q.IsPrime) (y : B) (hyQ : y ∈ Q)
    (hBD : B ≤ D) (hDR : D ≤ localizationAt B Q) (hD : ∀ z ∈ D, ∃ s ∈ primeComplement B Q, s * z ∈ B) (hy : IsPrimeElementIn D (y : L)) :
    IsPrimeElementIn (localizationAt B Q) (y : L) := by
  obtain ⟨-, hy0, hyp⟩ := hy
  refine ⟨le_localizationAt B Q y.2, hy0, ?_⟩
  have noDiv : ∀ s ∈ primeComplement B Q, ∀ c ∈ D, s ≠ c * (y : L) := by
    rintro _ ⟨s, hs, rfl⟩ c hc he
    obtain ⟨_, ⟨t', ht', rfl⟩, htc⟩ := hD c hc
    have hmem : t' * s ∈ Q := by
      have : t' * s = ⟨(t' : L) * c, htc⟩ * y := Subtype.ext (by
        simp only [Subalgebra.coe_mul]; rw [he]; ring)
      rw [this]; exact Q.mul_mem_left _ hyQ
    exact (hQ.mem_or_mem hmem).elim ht' hs
  have divOut : ∀ a : L, ∀ s ∈ primeComplement B Q, ∀ c ∈ D, s * a = c * (y : L) →
      ∃ c' ∈ localizationAt B Q, a = c' * (y : L) := by
    intro a s hs c hc he
    refine ⟨s⁻¹ * c, (localizationAt B Q).mul_mem (inv_mem_localizationAt B Q hs) (hDR hc), ?_⟩
    rw [mul_assoc, ← he, ← mul_assoc, inv_mul_cancel₀ (ne_zero_of_mem_primeComplement B Q hs), one_mul]
  rintro a ha b hb ⟨c, hc, habc⟩
  obtain ⟨s1, hs1, h1⟩ := exists_mul_mem_of_mem_localizationAt B Q hQ a ha
  obtain ⟨s2, hs2, h2⟩ := exists_mul_mem_of_mem_localizationAt B Q hQ b hb
  obtain ⟨s3, hs3, h3⟩ := exists_mul_mem_of_mem_localizationAt B Q hQ c hc
  have hs3D : s3 ∈ D := hBD (primeComplement_subset B Q hs3)
  have e : (s1 * a) * ((s2 * b) * s3) = ((s3 * c) * s1 * s2) * (y : L) := by
    linear_combination (s1 * s2 * s3) * habc
  rcases hyp _ (hBD h1) _ (D.mul_mem (hBD h2) hs3D)
      ⟨_, D.mul_mem (D.mul_mem (hBD h3) (hBD (primeComplement_subset B Q hs1))) (hBD (primeComplement_subset B Q hs2)), e⟩ with
    ⟨c', hc', he'⟩ | ⟨c', hc', he'⟩
  · exact Or.inl (divOut a s1 hs1 c' hc' he')
  · rcases hyp _ (hBD h2) _ hs3D ⟨c', hc', he'⟩ with ⟨c'', hc'', he''⟩ | ⟨c'', hc'', he''⟩
    · exact Or.inr (divOut b s2 hs2 c'' hc'' he'')
    · exact absurd he'' (noDiv s3 hs3 c'' hc'')

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

def adjoinVars (D : Subalgebra k K) {l : ℕ} (v : Fin l → K') : Subalgebra k K' :=
  Algebra.adjoin k (((mapToExtensionField (K' := K') D : Subalgebra k K') : Set K') ∪ Set.range v)

noncomputable def mvPolyEval (D : Subalgebra k K) {l : ℕ} (v : Fin l → K') : MvPolynomial (Fin l) D →+* K' :=
  MvPolynomial.eval₂Hom ((algebraMap K K').comp D.val.toRingHom) v

theorem mem_mapToExtensionField {D : Subalgebra k K} {x : K'} : x ∈ mapToExtensionField (K' := K') D ↔ ∃ d ∈ D, algebraMap K K' d = x := by
  simp [mapToExtensionField, Subalgebra.mem_map, IsScalarTower.toAlgHom_apply]

theorem mvPolyEval_injective (D : Subalgebra k K) {l : ℕ} (v : Fin l → K') (hv : AlgebraicIndependent K v) :
    Function.Injective (mvPolyEval D v) := by
  have e : mvPolyEval D v = (MvPolynomial.aeval v : MvPolynomial (Fin l) K →ₐ[K] K').toRingHom.comp
      (MvPolynomial.map D.val.toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro d; simp [mvPolyEval]
    · intro j; simp [mvPolyEval]
  rw [e]
  exact ((algebraicIndependent_iff_injective_aeval).1 hv).comp (MvPolynomial.map_injective _ Subtype.val_injective)

theorem mvPolyEval_mem_adjoinVars (D : Subalgebra k K) {l : ℕ} (v : Fin l → K') (P : MvPolynomial (Fin l) D) :
    mvPolyEval D v P ∈ adjoinVars D v := by
  induction P using MvPolynomial.induction_on with
  | C d => exact Algebra.subset_adjoin (Or.inl (mem_mapToExtensionField.2 ⟨d, d.2, by simp [mvPolyEval]⟩))
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P j hP => rw [map_mul]; exact mul_mem hP (Algebra.subset_adjoin (Or.inr ⟨j, by simp [mvPolyEval]⟩))

theorem exists_mvPolyEval_eq_of_mem_adjoinVars (D : Subalgebra k K) {l : ℕ} (v : Fin l → K') : ∀ z ∈ adjoinVars D v, ∃ P, mvPolyEval D v P = z := by
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨j, rfl⟩
    · obtain ⟨d, hd, rfl⟩ := mem_mapToExtensionField.1 hx
      exact ⟨MvPolynomial.C ⟨d, hd⟩, by simp [mvPolyEval]⟩
    · exact ⟨MvPolynomial.X j, by simp [mvPolyEval]⟩
  | algebraMap r =>
    exact ⟨MvPolynomial.C (algebraMap k D r), by simp [mvPolyEval, IsScalarTower.algebraMap_apply k K K']⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := hy
    exact ⟨P + Q, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := hy
    exact ⟨P * Q, map_mul _ _ _⟩

theorem isPrimeElementIn_adjoinVars_mvPolyEval (D : Subalgebra k K) {l : ℕ} (v : Fin l → K') (hv : AlgebraicIndependent K v)
    (P0 : MvPolynomial (Fin l) D) (h0 : P0 ≠ 0)
    (hP : ∀ A B : MvPolynomial (Fin l) D, P0 ∣ A * B → P0 ∣ A ∨ P0 ∣ B) : IsPrimeElementIn (adjoinVars D v) (mvPolyEval D v P0) := by
  refine ⟨mvPolyEval_mem_adjoinVars D v P0, fun h => h0 (mvPolyEval_injective D v hv (by rw [h, map_zero])), ?_⟩
  rintro a ha b hb ⟨c, hc, habc⟩
  obtain ⟨A, rfl⟩ := exists_mvPolyEval_eq_of_mem_adjoinVars D v a ha
  obtain ⟨B', rfl⟩ := exists_mvPolyEval_eq_of_mem_adjoinVars D v b hb
  obtain ⟨C', rfl⟩ := exists_mvPolyEval_eq_of_mem_adjoinVars D v c hc
  have e : A * B' = C' * P0 := mvPolyEval_injective D v hv (by rw [map_mul, map_mul, habc])
  rcases hP A B' ⟨C', by rw [e, mul_comm]⟩ with ⟨Z, hZ⟩ | ⟨Z, hZ⟩
  · exact Or.inl ⟨mvPolyEval D v Z, mvPolyEval_mem_adjoinVars D v Z, by rw [hZ, map_mul, mul_comm]⟩
  · exact Or.inr ⟨mvPolyEval D v Z, mvPolyEval_mem_adjoinVars D v Z, by rw [hZ, map_mul, mul_comm]⟩

theorem isPrimeElementIn_adjoinVars_var (D : Subalgebra k K) {l : ℕ} (v : Fin l → K') (hv : AlgebraicIndependent K v) (j : Fin l) :
    IsPrimeElementIn (adjoinVars D v) (v j) := by
  have := isPrimeElementIn_adjoinVars_mvPolyEval D v hv (MvPolynomial.X j) (MvPolynomial.X_ne_zero j)
    (fun A B h => (MvPolynomial.X_prime : Prime (MvPolynomial.X j : MvPolynomial (Fin l) D)).dvd_or_dvd h)
  simpa [mvPolyEval] using this

theorem isPrimeElementIn_adjoinVars_algebraMap (D : Subalgebra k K) {l : ℕ} (v : Fin l → K') (hv : AlgebraicIndependent K v) (y : K)
    (hy : IsPrimeElementIn D y) : IsPrimeElementIn (adjoinVars D v) (algebraMap K K' y) := by
  obtain ⟨hyD, hy0, hyp⟩ := hy
  set y' : D := ⟨y, hyD⟩
  have hC0 : MvPolynomial.C (σ := Fin l) y' ≠ 0 := by
    rw [Ne, MvPolynomial.C_eq_zero]; intro h; exact hy0 (congrArg Subtype.val h)
  have key : ∀ A B : MvPolynomial (Fin l) D,
      MvPolynomial.C y' ∣ A * B → MvPolynomial.C y' ∣ A ∨ MvPolynomial.C y' ∣ B := by
    by_cases hu : IsUnit y'
    · intro A B _; exact Or.inl ((hu.map MvPolynomial.C).dvd)
    · have hpr : Prime y' := by
        refine ⟨fun h => hy0 (congrArg Subtype.val h), hu, ?_⟩
        rintro a b ⟨c, hc⟩
        rcases hyp a a.2 b b.2 ⟨c, c.2, by
          have := congrArg Subtype.val hc; simp only [Subalgebra.coe_mul] at this; rw [this, mul_comm]⟩ with
          ⟨c', hc', he⟩ | ⟨c', hc', he⟩
        · exact Or.inl ⟨⟨c', hc'⟩, Subtype.ext (by simp only [Subalgebra.coe_mul]; rw [he, mul_comm])⟩
        · exact Or.inr ⟨⟨c', hc'⟩, Subtype.ext (by simp only [Subalgebra.coe_mul]; rw [he, mul_comm])⟩
      intro A B h
      exact ((MvPolynomial.prime_C_iff (Fin l)).2 hpr).dvd_or_dvd h
  have := isPrimeElementIn_adjoinVars_mvPolyEval D v hv _ hC0 key
  simpa [mvPolyEval, y'] using this

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PrimeElementsOfPolynomialAdjoin

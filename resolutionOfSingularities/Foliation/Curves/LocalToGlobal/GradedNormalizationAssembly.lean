import Foliation.Curves.LocalToGlobal.KummerGrading
import Foliation.Curves.LocalToGlobal.LocalDerivationCases

namespace Foliation.Curves.LocalToGlobal

universe uk uK uL

open LocalToGlobal DirectSum IsLocalRing

variable {k : Type uk} {K : Type uK} {L : Type uL} [Field k] [CharZero k] [Field K] [Field L] [Algebra k L]
  [Algebra K L] [Algebra k K] [IsScalarTower k K L]
  {m r : ℕ} {O : Subalgebra k L} {n : Fin r → L} {I : Subgroup (L ≃ₐ[K] L)}

theorem shifted_derivation_homogeneous_graded (H : IsKummerGradingDatum m n I O) [Fintype I] {rep : KummerGradingGroup H.ne_zero I → (Fin r → ℤ)}
    (hrep : ∀ χ, (QuotientAddGroup.mk (rep χ) : KummerLatticeQuotient H.ne_zero I) = χ.down) (D : Derivation k L L)
    (hDK : ∀ c : K, ∃ d : K, D (algebraMap K L c) = algebraMap K L d) (c0 : Fin r → ℤ)
    (hδ : ∀ x ∈ kummerIntegralClosure K O n, (kummerMonomial n (-c0) • D) x ∈ kummerIntegralClosure K O n) :
    ∀ χ, ∀ x ∈ kummerGradingPiece K O n rep χ, restrictDerivationToSubalgebra _ (kummerMonomial n (-c0) • D) hδ x ∈
      kummerGradingPiece K O n rep (χ + ULift.up (QuotientAddGroup.mk (-c0))) := by
  intro χ x ⟨c, hc⟩
  obtain ⟨c', hc'⟩ := exists_derivation_algebraMap_mul_kummerMonomial H D hDK c (rep χ)
  have hd' : rep χ + -c0 + -rep (χ + ULift.up (QuotientAddGroup.mk (-c0))) ∈ kummerCharacterKernel H.ne_zero I := by
    rw [← QuotientAddGroup.eq_zero_iff]
    simp only [QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg, hrep, ULift.add_down]
    abel
  obtain ⟨g, hg⟩ := H.kummerMonomial_mem_range _ hd'
  refine ⟨c' * g, ?_⟩
  rw [restrictDerivationToSubalgebra_apply, Derivation.smul_apply, smul_eq_mul, hc, hc', map_mul, hg, _root_.mul_assoc,
    ← kummerMonomial_add H.ne_zero]
  have e : rep χ + -c0 + -rep (χ + ULift.up (QuotientAddGroup.mk (-c0))) +
      rep (χ + ULift.up (QuotientAddGroup.mk (-c0))) = -c0 + rep χ := by abel
  rw [e, kummerMonomial_add H.ne_zero]
  ring

theorem root_mem_Osh (H : IsKummerGradingDatum m n I O) (hGO : ∀ i, n i ^ m ∈ O) (i : Fin r) : n i ∈ kummerIntegralClosure K O n := by
  refine mem_kummerIntegralClosure.mpr ⟨IntermediateField.subset_adjoin K _ (Set.mem_range_self i), ?_⟩
  refine IsIntegral.of_pow (by have := H.one_le; omega : 0 < m) ?_
  exact isIntegral_algebraMap (x := (⟨_, hGO i⟩ : O))

theorem root_mem_piece (H : IsKummerGradingDatum m n I O) {rep : KummerGradingGroup H.ne_zero I → (Fin r → ℤ)}
    (hrep : ∀ χ, (QuotientAddGroup.mk (rep χ) : KummerLatticeQuotient H.ne_zero I) = χ.down) (hGO : ∀ i, n i ^ m ∈ O)
    (i : Fin r) :
    (⟨n i, root_mem_Osh H hGO i⟩ : kummerIntegralClosure K O n) ∈
      kummerGradingPiece K O n rep (ULift.up (QuotientAddGroup.mk (Pi.single i 1))) := by
  set χ : KummerGradingGroup H.ne_zero I := ULift.up (QuotientAddGroup.mk (Pi.single i 1))
  have hd : Pi.single i 1 + -rep χ ∈ kummerCharacterKernel H.ne_zero I := by
    rw [← QuotientAddGroup.eq_zero_iff]
    simp only [QuotientAddGroup.mk_add, QuotientAddGroup.mk_neg, hrep, χ]
    abel
  obtain ⟨g, hg⟩ := H.kummerMonomial_mem_range _ hd
  refine ⟨g, ?_⟩
  show n i = _
  have e1 : n i = kummerMonomial n (Pi.single i 1) := by
    classical
    simp [kummerMonomial, Pi.single_apply, Finset.prod_ite_eq']
  rw [hg, ← kummerMonomial_add H.ne_zero, e1]
  congr 1
  abel

theorem gradedNormalization_assembly (H : IsKummerGradingDatum m n I O) [Fintype I] {rep : KummerGradingGroup H.ne_zero I → (Fin r → ℤ)}
    (hrep : ∀ χ, (QuotientAddGroup.mk (rep χ) : KummerLatticeQuotient H.ne_zero I) = χ.down)
    (hOnorm : ∀ c : K, IsIntegral O (algebraMap K L c) → algebraMap K L c ∈ O) [IsLocalRing O]
    {Ot : Subalgebra k L} (HT : IsInertiaOverring m I O n Ot)
    [IsLocalRing (kummerIntegralClosure K O n)] [IsNoetherianRing (kummerIntegralClosure K O n)]
    (D : Derivation k L L) (hDK : ∀ c : K, ∃ d : K, D (algebraMap K L c) = algebraMap K L d)
    (c0 : Fin r → ℤ) (hδ : ∀ x ∈ kummerIntegralClosure K O n, (kummerMonomial n (-c0) • D) x ∈ kummerIntegralClosure K O n)
    (hGO : ∀ i, n i ^ m ∈ O)
    {e : ℕ} (hr : r ≤ e) (N : Fin e → kummerIntegralClosure K O n) (hNr : ∀ i : Fin r, (N (Fin.castLE hr i) : L) = n i)
    (χN : Fin e → KummerGradingGroup H.ne_zero I) (hN𝒜 : ∀ l : Fin e, r ≤ (l : ℕ) → N l ∈ kummerGradingPiece K O n rep (χN l))
    (hspan : Ideal.span (Set.range N) = maximalIdeal (kummerIntegralClosure K O n))
    (hdim : Module.finrank (ResidueField (kummerIntegralClosure K O n)) (CotangentSpace (kummerIntegralClosure K O n)) = e)
    (a : Fin r → kummerIntegralClosure K O n)
    (hlogA : ∀ i, restrictDerivationToSubalgebra _ (kummerMonomial n (-c0) • D) hδ (N (Fin.castLE hr i)) = a i * N (Fin.castLE hr i))
    (hgood : Statement.RankOne.IsLogCanonical k (restrictDerivationToSubalgebra _ (kummerMonomial n (-c0) • D) hδ)) :
    letI := kummerGradedRing H hrep
    (¬ ExistsGeneratorWithUnitDerivative (restrictDerivationToSubalgebra _ (kummerMonomial n (-c0) • D) hδ) r N ↔
      ∀ x ∈ maximalIdeal (kummerIntegralClosure K O n), restrictDerivationToSubalgebra _ (kummerMonomial n (-c0) • D) hδ x ∈ maximalIdeal (kummerIntegralClosure K O n)) ∧
    ∀ (hδm : ∀ x ∈ maximalIdeal (kummerIntegralClosure K O n), restrictDerivationToSubalgebra _ (kummerMonomial n (-c0) • D) hδ x ∈ maximalIdeal (kummerIntegralClosure K O n))
      (hu : ∀ i : Fin r, N (Fin.castLE hr i) ∈ maximalIdeal (kummerIntegralClosure K O n)),
      IsGradedCotangentQuotientConnection (kummerGradingPiece K O n rep) (restrictDerivationToSubalgebra _ (kummerMonomial n (-c0) • D) hδ) hδm (fun i => N (Fin.castLE hr i)) hu
        (fun i => ⟨a i, hlogA i⟩) (ULift.up (QuotientAddGroup.mk (-c0))) e ∧
      (residueDerivation (restrictDerivationToSubalgebra _ (kummerMonomial n (-c0) • D) hδ) hδm = 0 →
        LinearConnectionBlockData (kummerGradingPiece K O n rep) (restrictDerivationToSubalgebra _ (kummerMonomial n (-c0) • D) hδ) hδm
          (fun i => N (Fin.castLE hr i)) hu a hlogA (ULift.up (QuotientAddGroup.mk (-c0)))) ∧
      (residueDerivation (restrictDerivationToSubalgebra _ (kummerMonomial n (-c0) • D) hδ) hδm ≠ 0 →
        DegreeZeroConnectionBlockData (kummerGradingPiece K O n rep) (restrictDerivationToSubalgebra _ (kummerMonomial n (-c0) • D) hδ) hδm
          (fun i => N (Fin.castLE hr i)) hu (fun i => ⟨a i, hlogA i⟩)
          (ULift.up (QuotientAddGroup.mk (-c0)))) := by
  letI := kummerGradedRing H hrep
  haveI := instFintypeKummerGradingGroup H
  classical
  let χN' : Fin e → KummerGradingGroup H.ne_zero I := fun l =>
    if h : (l : ℕ) < r then ULift.up (QuotientAddGroup.mk (Pi.single (⟨l, h⟩ : Fin r) 1)) else χN l
  have hN' : ∀ l, N l ∈ kummerGradingPiece K O n rep (χN' l) := by
    intro l
    by_cases h : (l : ℕ) < r
    · have hl : l = Fin.castLE hr ⟨l, h⟩ := Fin.ext rfl
      have hx : N l = ⟨n ⟨l, h⟩, root_mem_Osh H hGO _⟩ := by
        apply Subtype.ext
        have := hNr ⟨l, h⟩
        rw [← hl] at this
        exact this
      simp only [χN', dif_pos h]
      rw [hx]; exact root_mem_piece H hrep hGO _
    · simp only [χN', dif_neg h]; exact hN𝒜 l (by omega)
  exact localDerivation_cases (kummerGradingPiece K O n rep) (homogeneous_mem_maximalIdeal_kummerIntegralClosure H hrep hOnorm HT) (restrictDerivationToSubalgebra _ (kummerMonomial n (-c0) • D) hδ)
    (ULift.up (QuotientAddGroup.mk (-c0))) (shifted_derivation_homogeneous_graded H hrep D hDK c0 hδ) hr N χN' hN' hspan hdim a
    hlogA hgood

end Foliation.Curves.LocalToGlobal

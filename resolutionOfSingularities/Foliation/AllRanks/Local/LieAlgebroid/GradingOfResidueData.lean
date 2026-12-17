import Foliation.AllRanks.Local.LieAlgebroid.GradingOfSharpRing
import Foliation.AllRanks.Local.LieAlgebroid.Equivariance
import Foliation.Curves.Local.ThickTowers.DerivationsOnAlgebraicExtensions
import Foliation.AllRanks.Local.GradedData.KummerCharacterInjective

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

set_option linter.style.haveILetI false

open IsLocalRing Statement.RationalCharts Slicing LieAlgebroid TerminalCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E}

theorem gradingDegree_add (a b : Fin D.numBoundary → ℤ) : gradingDegree D (a + b) = gradingDegree D a + gradingDegree D b := rfl

theorem eq_ite_add_ite_not {p : Prop} [Decidable p] (x : E) : x = (if p then x else 0) + (if ¬ p then x else 0) := by
  split_ifs <;> simp

theorem connectionResidueMatricesGraded : ConnectionResidueMatricesGraded.{u} := by
  intro k Ω E _ _ _ _ _ _ _ n ρ D ch hok hcont B2 hB2 j l l' hdeg
  classical
  have hV : D.IsValidWithoutGoodOrDensity n ρ := hok.isValid.1.toIsValidWithoutGoodOrDensity
  haveI := isLocalRing_boundaryNormalization hV
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨b, hbO, hJ, hres⟩ := hB2 j l
  refine eq_zero_of_isResidue_of_isInMaximalIdeal hV (hres l') ?_
  choose ι hι e f hf hsum using fun l'' => hasHomogeneousDecomposition_of_mem hV (hbO l'')
  letI : ∀ l'', Fintype (ι l'') := hι
  obtain ⟨κ, hκ, d, g, hg, hw⟩ := hasHomogeneousDecomposition_maxSqAddBoundary hV hJ
  have hXh : IsHomogeneousOfDegree D (ch.complementDegree l + ch.basisDegree j) (ch.basis j (ch.complement l)) := hok.isHomogeneousBasis.isHomogeneous j _ _ (hok.isParameterCompletion.isHomogeneous l)
  let deg : Unit ⊕ ((Σ l'', ι l'') ⊕ κ) → Fin D.numBoundary → ℤ :=
    Sum.elim (fun _ => ch.complementDegree l + ch.basisDegree j) (Sum.elim (fun p => e p.1 p.2 + ch.complementDegree p.1) d)
  let hh : Unit ⊕ ((Σ l'', ι l'') ⊕ κ) → E :=
    Sum.elim (fun _ => ch.basis j (ch.complement l)) (Sum.elim (fun p => -(f p.1 p.2 * ch.complement p.1)) (fun q => -g q))
  have hH : ∀ t, IsHomogeneousOfDegree D (deg t) (hh t) := by
    rintro (_ | (p | q))
    · exact hXh
    · exact isHomogeneousOfDegree_neg (isHomogeneousOfDegree_mul_of_isValid hV (hf p.1 p.2).2.1 (hok.isParameterCompletion.isHomogeneous p.1))
    · exact isHomogeneousOfDegree_neg (hg q).2.1
  have h0 : ∑ t, hh t = 0 := by
    simp only [hh, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton,
      Fintype.sum_sigma, Finset.sum_neg_distrib]
    have e1 : ∑ l'', ∑ i, f l'' i * ch.complement l'' = ∑ l'', b l'' * ch.complement l'' :=
      Finset.sum_congr rfl fun l'' _ => by rw [hsum l'', Finset.sum_mul]
    rw [e1, ← hw]; ring
  have hC := classSum_eq_zero_of_sum_eq_zero hV deg hh hH h0 (gradingDegree D (ch.complementDegree l'))
  have hne1 : gradingDegree D (ch.complementDegree l + ch.basisDegree j) ≠ gradingDegree D (ch.complementDegree l') := fun h => hdeg h.symm
  simp only [deg, hh, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
    Finset.sum_singleton, Fintype.sum_sigma] at hC
  simp only [hne1, ↓reduceIte, zero_add] at hC
  let Q : Fin ch.complementLength → E := fun l'' => ∑ i, if gradingDegree D (e l'' i + ch.complementDegree l'') = gradingDegree D (ch.complementDegree l') then f l'' i else 0
  have hQO : ∀ l'', Q l'' ∈ D.boundaryNormalization := fun l'' =>
    D.boundaryNormalization.sum_mem fun i _ => by split_ifs; exacts [(hf l'' i).1, D.boundaryNormalization.zero_mem]
  have hA : ∑ l'', Q l'' * ch.complement l'' = -∑ x, ∑ i,
      (if gradingDegree D (e x i + ch.complementDegree x) = gradingDegree D (ch.complementDegree l') then -(f x i * ch.complement x) else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  have hQJ : MemMaxSqAddBoundary D (∑ l'', Q l'' * ch.complement l'') := by
    have e2 : ∑ l'', Q l'' * ch.complement l'' = ∑ q, (if gradingDegree D (d q) = gradingDegree D (ch.complementDegree l') then -g q else 0) := by
      have key : ∀ A B : E, A + B = 0 → -A = B := fun A B h => by linear_combination -h
      rw [hA]
      convert key _ _ hC using 4 <;> split_ifs with h <;> simp [h]
    rw [e2]
    exact memMaxSqAddBoundary_sum _ _ fun q _ => by
      split_ifs
      · exact memMaxSqAddBoundary_neg (hg q).2.2
      · exact memMaxSqAddBoundary_zero
  have hQm := secondConnection_coefficients_isInMaximalIdeal hok.isParameterCompletion Q hQO hQJ l'
  have hbl : b l' = Q l' + ∑ i, (if ¬ gradingDegree D (e l' i + ch.complementDegree l') = gradingDegree D (ch.complementDegree l') then f l' i else 0) := by
    rw [hsum l', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => eq_ite_add_ite_not _
  rw [hbl]
  refine isInMaximalIdeal_add hQm (isInMaximalIdeal_sum _ _ fun i _ => ?_)
  split_ifs with hc
  · exact isInMaximalIdeal_zero D.boundaryNormalization
  · refine isInMaximalIdeal_of_isHomogeneousOfDegree_gradingDegree_ne_zero hV (hf l' i).1 (hf l' i).2.1 fun h0 => hc ?_
    rw [gradingDegree_add, h0, zero_add]

theorem derivation_eq_zero_of_kills_homogeneous [CharZero k] {n ρ : ℕ} (hV : D.IsValidWithoutGoodOrDensity n ρ) (Y : Derivation k E E)
    (hY : ∀ (δ : Fin D.numBoundary → ℤ) (z : E), IsHomogeneousOfDegree D δ z → Y z = 0) : Y = 0 := by
  have hm : 0 < D.rootOrder := hV.isWeakKummerData.1
  have hn0 := n_ne_zero_of_isValidWithoutGoodOrDensity hV
  have hYK : ∀ h ∈ adjoinKummerRoots D, Y h = 0 := by
    intro h hh
    have hspan := GradedData.mem_span_laurentMonomials_of_mem_adjoin (K := D.K) (L := E) hm hn0
      (fun i => ⟨⟨D.n i ^ D.rootOrder, n_pow_m_mem_K hV i⟩, rfl⟩) (h := h) hh
    obtain ⟨cf, hcf⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hspan
    have hhs : h = ∑ a ∈ cf.support, (cf a : E) * laurentMonomial D.n a := by
      rw [← hcf, Finsupp.sum]
      rfl
    rw [hhs, map_sum]
    exact Finset.sum_eq_zero fun a _ => hY a _ ⟨(cf a : E), (cf a).2, rfl⟩
  have : CharZero D.K := charZero_of_injective_algebraMap (algebraMap k D.K).injective
  have : CharZero (adjoinKummerRoots D) := charZero_of_injective_algebraMap (algebraMap D.K (adjoinKummerRoots D)).injective
  have : Algebra.IsAlgebraic D.K E := hV.isAlgebraic
  ext z
  have halg : IsAlgebraic (adjoinKummerRoots D) z := (Algebra.IsAlgebraic.isAlgebraic (R := D.K) z).tower_top (adjoinKummerRoots D)
  exact Curves.Local.ThickTowers.derivation_eq_zero_of_isAlgebraic_of_kills_field (R := k) (E := adjoinKummerRoots D) (A := E) (M := E) Y (fun c => hYK c c.2) halg

theorem residueStructureConstantsGraded : ResidueStructureConstantsGraded.{u} := by
  intro k Ω E _ _ _ _ _ _ _ n ρ D ch hok hcont cst hcst a b m0 hne
  classical
  by_contra hdeg
  have hV : D.IsValidWithoutGoodOrDensity n ρ := hok.isValid.1.toIsValidWithoutGoodOrDensity
  haveI := isLocalRing_boundaryNormalization hV
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨c, hcO, hbr, hres⟩ := hcst a b
  apply hne
  refine eq_zero_of_isResidue_of_isInMaximalIdeal hV (hres m0) ?_
  choose ι hι e f hf hsum using fun m => hasHomogeneousDecomposition_of_mem hV (hcO m)
  letI : ∀ m, Fintype (ι m) := hι
  let Q : Fin ρ → E := fun m => ∑ i, if gradingDegree D (e m i + ch.basisDegree m) = ch.basisDegreeClass m0 then f m i else 0
  have hYh : ∀ (δ : Fin D.numBoundary → ℤ) (z : E), IsHomogeneousOfDegree D δ z → (∑ m, Q m • ch.basis m) z = 0 := by
    intro δ z hz
    have hXz : ∀ m, IsHomogeneousOfDegree D (δ + ch.basisDegree m) (ch.basis m z) := fun m => hok.isHomogeneousBasis.isHomogeneous m δ z hz
    let deg : Unit ⊕ (Unit ⊕ (Σ m, ι m)) → Fin D.numBoundary → ℤ :=
      Sum.elim (fun _ => δ + ch.basisDegree b + ch.basisDegree a)
        (Sum.elim (fun _ => δ + ch.basisDegree a + ch.basisDegree b) (fun p => e p.1 p.2 + (δ + ch.basisDegree p.1)))
    let hh : Unit ⊕ (Unit ⊕ (Σ m, ι m)) → E :=
      Sum.elim (fun _ => ch.basis a (ch.basis b z))
        (Sum.elim (fun _ => -ch.basis b (ch.basis a z)) (fun p => -(f p.1 p.2 * ch.basis p.1 z)))
    have hH : ∀ t, IsHomogeneousOfDegree D (deg t) (hh t) := by
      rintro (_ | (_ | p))
      · exact hok.isHomogeneousBasis.isHomogeneous a _ _ (hXz b)
      · exact isHomogeneousOfDegree_neg (hok.isHomogeneousBasis.isHomogeneous b _ _ (hXz a))
      · exact isHomogeneousOfDegree_neg (isHomogeneousOfDegree_mul_of_isValid hV (hf p.1 p.2).2.1 (hXz p.1))
    have h0 : ∑ t, hh t = 0 := by
      have hb := congrArg (fun Y : Derivation k E E => Y z) hbr
      simp only [Derivation.commutator_apply, derivation_smul_sum_apply] at hb
      simp only [hh, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton,
        Fintype.sum_sigma, Finset.sum_neg_distrib]
      have e1 : ∑ m, ∑ i, f m i * ch.basis m z = ∑ m, c m * ch.basis m z :=
        Finset.sum_congr rfl fun m _ => by rw [hsum m, Finset.sum_mul]
      rw [e1, ← hb]; ring
    have hC := classSum_eq_zero_of_sum_eq_zero hV deg hh hH h0 (ch.basisDegreeClass m0 + gradingDegree D δ)
    have hne1 : gradingDegree D (δ + ch.basisDegree b + ch.basisDegree a) ≠ ch.basisDegreeClass m0 + gradingDegree D δ := by
      intro h; apply hdeg
      simp only [gradingDegree_add, FrameAndBasisChoice.basisDegreeClass] at h ⊢
      have : gradingDegree D (ch.basisDegree m0) = gradingDegree D (ch.basisDegree a) + gradingDegree D (ch.basisDegree b) := by
        have h' := h.symm
        rw [show gradingDegree D δ + gradingDegree D (ch.basisDegree b) + gradingDegree D (ch.basisDegree a) =
          (gradingDegree D (ch.basisDegree a) + gradingDegree D (ch.basisDegree b)) + gradingDegree D δ by abel] at h'
        exact add_right_cancel h'
      exact this
    have hne2 : gradingDegree D (δ + ch.basisDegree a + ch.basisDegree b) ≠ ch.basisDegreeClass m0 + gradingDegree D δ := by
      intro h; apply hne1
      rw [← h]; simp only [gradingDegree_add]; abel
    simp only [deg, hh, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton, Fintype.sum_sigma] at hC
    simp only [hne1, hne2, ↓reduceIte, zero_add] at hC
    rw [derivation_smul_sum_apply]
    have key : ∀ A : E, A = 0 → -A = 0 := fun A h => by rw [h, neg_zero]
    have hcl : ∀ m i, (gradingDegree D (e m i + (δ + ch.basisDegree m)) = ch.basisDegreeClass m0 + gradingDegree D δ) ↔
        (gradingDegree D (e m i + ch.basisDegree m) = ch.basisDegreeClass m0) := by
      intro m i
      simp only [gradingDegree_add]
      constructor
      · intro h
        have h' : (gradingDegree D (e m i) + gradingDegree D (ch.basisDegree m)) + gradingDegree D δ = ch.basisDegreeClass m0 + gradingDegree D δ := by
          rw [← h]; abel
        exact add_right_cancel h'
      · intro h; rw [← h]; abel
    have e3 : ∑ m, Q m * ch.basis m z = -∑ m, ∑ i,
        (if gradingDegree D (e m i + (δ + ch.basisDegree m)) = ch.basisDegreeClass m0 + gradingDegree D δ then -(f m i * ch.basis m z) else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hcl m i]
      split_ifs <;> ring
    rw [e3]
    convert key _ hC using 4
    split_ifs with h <;> simp [h]
  have hY0 := derivation_eq_zero_of_kills_homogeneous hV _ hYh
  have hQ0 := hok.isHomogeneousBasis.linearIndependent Q hY0 m0
  have hcm : c m0 = Q m0 + ∑ i, (if ¬ gradingDegree D (e m0 i + ch.basisDegree m0) = ch.basisDegreeClass m0 then f m0 i else 0) := by
    rw [hsum m0, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => eq_ite_add_ite_not _
  rw [hcm, hQ0, zero_add]
  refine isInMaximalIdeal_sum _ _ fun i _ => ?_
  split_ifs with hc
  · exact isInMaximalIdeal_zero D.boundaryNormalization
  · refine isInMaximalIdeal_of_isHomogeneousOfDegree_gradingDegree_ne_zero hV (hf m0 i).1 (hf m0 i).2.1 fun h0 => hc ?_
    rw [gradingDegree_add, h0, zero_add]; rfl

end Foliation.AllRanks.Local.LieAlgebroid

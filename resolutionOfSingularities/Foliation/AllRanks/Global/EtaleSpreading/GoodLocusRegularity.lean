import Foliation.AllRanks.Global.EtaleSpreading.GoodLocusReduction
import Foliation.AllRanks.Global.EtaleSpreading.LogTangentCommonBasis
import Foliation.AllRanks.Local.Slicing.LogDerivationLiftDescent
import Foliation.AllRanks.Local.Slicing.DerivationRestrictSlice

universe u

namespace Foliation.AllRanks.Global.EtaleSpreading

open Statement.RationalCharts IsLocalRing Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem inv_not_mem_locAt_iff (B : Subalgebra k E) (Q : Ideal B) (hQ : Q.IsPrime) (z : B) :
    (z : E)⁻¹ ∉ localizationAt B Q ↔ (z : E) ≠ 0 ∧ z ∈ Q := by
  constructor
  · intro h
    by_contra hc
    apply h
    by_cases h0 : (z : E) = 0
    · rw [h0, inv_zero]; exact zero_mem _
    · have hzQ : z ∉ Q := fun hz => hc ⟨h0, hz⟩
      exact (Local.Slicing.mem_localizationAt_iff B Q hQ _).2 ⟨1, z, hzQ, by simp⟩
  · rintro ⟨h0, hzQ⟩ hi
    obtain ⟨a, b, hb, he⟩ := (Local.Slicing.mem_localizationAt_iff B Q hQ _).1 hi
    have hb0 : (b : E) ≠ 0 := Local.Slicing.coe_ne_zero_of_not_mem_prime B Q hQ hb
    have h2 : (z : E)⁻¹ * (b : E) = (a : E) := (eq_div_iff hb0).1 he
    have hbe : (b : E) = (z : E) * (a : E) := by
      calc (b : E) = (z : E) * ((z : E)⁻¹ * (b : E)) := by rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
        _ = (z : E) * (a : E) := by rw [h2]
    have hb' : b = z * a := Subtype.ext (by rw [hbe]; rfl)
    exact hb (hb' ▸ Q.mul_mem_right a hzQ)

theorem exists_basicOpen_isRegularLocalRing [CharZero k] (B : Subalgebra k E) (hfg : B.FG) (P : Ideal B) [P.IsPrime]
    (h : IsRegularLocalRing (localizationAt B P)) :
    ∃ f : B, f ∉ P ∧ ∀ Q : Ideal B, Q.IsPrime → f ∉ Q → IsRegularLocalRing (localizationAt B Q) := by
  haveI : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k
  haveI : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType B).1 hfg
  have hopen := Compat.Regularity.isOpen_regularLocus k B (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.dimensionFormula k)
  have hP : (⟨P, inferInstance⟩ : PrimeSpectrum B) ∈
      {p : PrimeSpectrum B | IsRegularLocalRing (Localization.AtPrime p.asIdeal)} :=
    IsRegularLocalRing.of_ringEquiv (localizationEquivLocAt B P).symm.toRingEquiv
  obtain ⟨_, ⟨f, rfl⟩, hmem, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hP hopen
  refine ⟨f, hmem, fun Q hQ hfQ => ?_⟩
  haveI := hQ
  have hQr : IsRegularLocalRing (Localization.AtPrime Q) :=
    hsub (show (⟨Q, hQ⟩ : PrimeSpectrum B) ∈ PrimeSpectrum.basicOpen f from hfQ)
  exact IsRegularLocalRing.of_ringEquiv (localizationEquivLocAt B Q).toRingEquiv

theorem exists_basicOpen_roots_nonunit_stable (B : Subalgebra k E) {r : ℕ} (n : Fin r → E) (hnB : ∀ i, n i ∈ B) (P : Ideal B)
    (hP : P.IsPrime) :
    ∃ fU : B, fU ∉ P ∧ ∀ Q : Ideal B, Q.IsPrime → fU ∉ Q → ∀ i,
      (n i)⁻¹ ∉ localizationAt B Q → (n i)⁻¹ ∉ localizationAt B P := by
  let nB : Fin r → B := fun i => ⟨n i, hnB i⟩
  let T : Finset (Fin r) := Finset.univ.filter (fun i => n i ≠ 0 ∧ nB i ∉ P)
  refine ⟨∏ i ∈ T, nB i, fun h => ?_, fun Q hQ hfU i hi => ?_⟩
  · haveI := hP
    obtain ⟨i, hi, hiP⟩ := Ideal.IsPrime.prod_mem_iff.1 h
    exact (Finset.mem_filter.1 hi).2.2 hiP
  · obtain ⟨h0, hiQ⟩ := (inv_not_mem_locAt_iff B Q hQ (nB i)).1 hi
    refine (inv_not_mem_locAt_iff B P hP (nB i)).2 ⟨h0, ?_⟩
    by_contra hiP
    apply hfU
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem nB (show i ∈ T from Finset.mem_filter.2 ⟨Finset.mem_univ i, h0, hiP⟩)
    rw [hc]
    exact Q.mul_mem_right c hiQ

theorem exists_basicOpen_regular_boundary [CharZero k] (K : IntermediateField k E) [Algebra.IsAlgebraic K E]
    (B : Subalgebra k E) (hfg : B.FG) (hfr : ∀ z ∈ K, ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ z = a / b)
    {r : ℕ} (n : Fin r → E) (hnB : ∀ i, n i ∈ B) (P : Ideal B) (hP : P.IsPrime)
    [hreg : IsRegularLocalRing (localizationAt B P)]
    (nb : {i : Fin r // (n i)⁻¹ ∉ localizationAt B P} → localizationAt B P) (hnb : ∀ i, (nb i : E) = n i)
    (hbd : CodimOne.Local.Statement.IsPartOfRegularSystem nb) :
    ∃ f : B, f ∉ P ∧ ∀ Q : Ideal B, Q.IsPrime → f ∉ Q →
      (∀ i, (n i)⁻¹ ∉ localizationAt B Q → (n i)⁻¹ ∉ localizationAt B P) ∧
      ∃ _ : IsRegularLocalRing (localizationAt B Q), ∃ nbQ : {i : Fin r // (n i)⁻¹ ∉ localizationAt B Q} → localizationAt B Q,
        (∀ i, (nbQ i : E) = n i) ∧ CodimOne.Local.Statement.IsPartOfRegularSystem nbQ := by
  haveI := hP
  haveI : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType B).1 hfg
  haveI : Algebra.EssFiniteType k (localizationAt B P) := Local.Slicing.essFiniteType_localizationAt B P hP
  obtain ⟨N, g, hg⟩ := exists_adjoin_range_eq B hfg
  have hgB : ∀ l, g l ∈ B := fun l => hg ▸ Algebra.subset_adjoin ⟨l, rfl⟩
  have hBO : B ≤ localizationAt B P := Local.Slicing.le_localizationAt B P hP

  obtain ⟨fA, hfAP, hfA⟩ := exists_basicOpen_isRegularLocalRing B hfg P hreg

  obtain ⟨fU, hfUP, hfU⟩ := exists_basicOpen_roots_nonunit_stable B n hnB P hP

  obtain ⟨e, nl, hspan, hdim⟩ := hbd
  let I := {i : Fin r // (n i)⁻¹ ∉ localizationAt B P}
  let y : I ⊕ Fin e → localizationAt B P := Sum.elim nb nl
  have hspan' : Ideal.span (Set.range y) = maximalIdeal (localizationAt B P) := by
    rw [Set.Sum.elim_range]; exact hspan
  have hdim' : ringKrullDim (localizationAt B P) = (Fintype.card (I ⊕ Fin e) : WithBot ℕ∞) := by
    rw [← hdim, Fintype.card_sum, Fintype.card_fin]
    norm_cast
  obtain ⟨d, hd⟩ := Local.Slicing.exists_dual_derivations (k := k) (O := localizationAt B P) y hspan' hdim'

  have hfrO : ∀ z ∈ K, ∃ a ∈ localizationAt B P, ∃ b ∈ localizationAt B P, b ≠ 0 ∧ z = a / b := fun z hz => by
    obtain ⟨a, ha, b, hb, hb0, h⟩ := hfr z hz
    exact ⟨a, hBO ha, b, hBO hb, hb0, h⟩
  choose θ hθ using fun i : I => Local.Slicing.exists_derivation_extend_of_subalgebra_algebraic (localizationAt B P) K hfrO (d (Sum.inl i))
  have hθn : ∀ i j : I, θ i (n j) = if j = i then 1 else 0 := by
    intro i j
    rw [← hnb j, hθ i (nb j)]
    have h1 := hd (Sum.inl i) (Sum.inl j)
    simp only [y, Sum.elim_inl] at h1
    rw [h1]
    by_cases hji : j = i
    · simp [hji]
    · have : (Sum.inl j : I ⊕ Fin e) ≠ Sum.inl i := fun h => hji (Sum.inl_injective h)
      simp [hji, this]

  have hval : ∀ il : I × Fin N, θ il.1 (g il.2) ∈ localizationAt B P := fun il => by
    have := hθ il.1 ⟨g il.2, hBO (hgB il.2)⟩
    rw [show g il.2 = ((⟨g il.2, hBO (hgB il.2)⟩ : localizationAt B P) : E) from rfl, this]
    exact SetLike.coe_mem _
  obtain ⟨sA, hsAP, α, hα⟩ := Local.Uniformization.exists_common_denominator_locAt hP (fun il : I × Fin N => (⟨_, hval il⟩ : localizationAt B P))
  have hs0 : (sA : E) ≠ 0 := Local.Slicing.coe_ne_zero_of_not_mem_prime B P hP hsAP
  refine ⟨fA * fU * sA, fun h => ?_, fun Q hQ hfQ => ?_⟩
  · rcases hP.mem_or_mem h with h1 | h1
    · rcases hP.mem_or_mem h1 with h2 | h2
      exacts [hfAP h2, hfUP h2]
    · exact hsAP h1
  haveI := hQ
  have hfAQ : fA ∉ Q := fun h => hfQ (Q.mul_mem_right _ (Q.mul_mem_right _ h))
  have hfUQ : fU ∉ Q := fun h => hfQ (Q.mul_mem_right _ (Q.mul_mem_left _ h))
  have hsAQ : sA ∉ Q := fun h => hfQ (Q.mul_mem_left _ h)
  haveI hregQ : IsRegularLocalRing (localizationAt B Q) := hfA Q hQ hfAQ
  have hBQ : B ≤ localizationAt B Q := Local.Slicing.le_localizationAt B Q hQ

  have hstab : ∀ (i : I), ∀ z ∈ localizationAt B Q, θ i z ∈ localizationAt B Q := by
    intro i
    have hgl : ∀ l, ∃ w ∈ (⊤ : Ideal (localizationAt B Q)), θ i (g l) = (w : E) := by
      intro l
      refine ⟨⟨θ i (g l), (Local.Slicing.mem_localizationAt_iff B Q hQ _).2 ⟨α (i, l), sA, hsAQ, ?_⟩⟩, trivial, rfl⟩
      rw [eq_div_iff hs0, mul_comm]
      exact (hα (i, l)).symm
    intro z hz
    obtain ⟨w, -, hw⟩ := Local.Uniformization.derivation_mem_ideal_of_generators hg hQ ⊤ (θ i) hgl z hz
    rw [hw]; exact w.2
  let dQ : I → Derivation k (localizationAt B Q) (localizationAt B Q) := fun i => Local.Uniformization.restrictDerivation (localizationAt B Q) (θ i) (hstab i)
  have hdQ : ∀ (i : I) (z : localizationAt B Q), ((dQ i z : localizationAt B Q) : E) = θ i (z : E) := fun _ _ => rfl
  let incl : {j : Fin r // (n j)⁻¹ ∉ localizationAt B Q} → I := fun j => ⟨j.1, hfU Q hQ hfUQ j.1 j.2⟩
  have hincl : Function.Injective incl := fun a b h => Subtype.ext (congrArg (fun t : I => t.1) h)
  refine ⟨fun i hi => hfU Q hQ hfUQ i hi, hregQ, fun j => ⟨n j, hBQ (hnB j)⟩, fun j => rfl, ?_⟩

  let J := {j : Fin r // (n j)⁻¹ ∉ localizationAt B Q}
  let eJ : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let x : Fin (Fintype.card J) → localizationAt B Q := fun a => ⟨n (eJ.symm a), hBQ (hnB _)⟩
  have hx : CodimOne.Local.Statement.IsPartOfRegularSystem x := by
    rw [Local.Slicing.isPartOfRegularSystem_iff]
    refine ⟨fun a => ?_, fun c hc a => ?_⟩
    · have hmem := (inv_not_mem_locAt_iff B Q hQ ⟨n (eJ.symm a), hnB _⟩).1 (eJ.symm a).2
      exact (Local.Uniformization.mem_maximalIdeal_locAt_iff hQ ⟨n (eJ.symm a), hnB _⟩).2 hmem.2
    · let i0 : I := incl (eJ.symm a)
      have hδ : ∀ b, dQ i0 (x b) = if a = b then 1 else 0 := by
        intro b
        apply Subtype.ext
        rw [hdQ]
        show θ i0 (n (eJ.symm b)) = _
        have h1 := hθn i0 (incl (eJ.symm b))
        rw [show n (eJ.symm b) = n (incl (eJ.symm b)) from rfl, h1]
        by_cases hab : a = b
        · subst hab; simp [i0]
        · have hne : incl (eJ.symm b) ≠ i0 := fun h => hab (eJ.symm.injective (hincl h)).symm
          simp [hab, hne]
      have h1 : dQ i0 (∑ b, c b * x b) ∈ maximalIdeal (localizationAt B Q) := by
        have := CodimOne.PowerSeries.derivationMapsPowSuccToPow k (localizationAt B Q) (dQ i0) (maximalIdeal _) 1 _
          (by rwa [one_add_one_eq_two])
        rwa [pow_one] at this
      rw [map_sum] at h1
      have e2 : ∑ b, dQ i0 (c b * x b) = ∑ b, x b * dQ i0 (c b) + c a := by
        simp only [Derivation.leibniz, smul_eq_mul, hδ, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
          Finset.sum_ite_eq, Finset.mem_univ, if_true]
        exact add_comm _ _
      rw [e2] at h1
      have hxm : ∀ b, x b ∈ maximalIdeal (localizationAt B Q) := fun b => by
        have hmem := (inv_not_mem_locAt_iff B Q hQ ⟨n (eJ.symm b), hnB _⟩).1 (eJ.symm b).2
        exact (Local.Uniformization.mem_maximalIdeal_locAt_iff hQ ⟨n (eJ.symm b), hnB _⟩).2 hmem.2
      have h2 : ∑ b, x b * dQ i0 (c b) ∈ maximalIdeal (localizationAt B Q) :=
        Ideal.sum_mem _ fun b _ => Ideal.mul_mem_right _ _ (hxm b)
      have := Ideal.sub_mem (maximalIdeal (localizationAt B Q)) h1 h2
      rwa [add_sub_cancel_left] at this
  have := (isPartOfRegularSystem_comp_equiv_iff (fun j : J => (⟨n j, hBQ (hnB j)⟩ : localizationAt B Q)) eJ.symm).1 hx
  exact this

end Foliation.AllRanks.Global.EtaleSpreading

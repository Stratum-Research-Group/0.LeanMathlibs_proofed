import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LogRegularLocalForm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FaceSaturatedIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.FlatToricBoundary
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace MonomialIdealWeights
universe u
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.WeightFiltrationGraded Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AssociatedGradedDimension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularWeightFiltration

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K} {r c : ℕ}
  {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K}

noncomputable abbrev monomial (H : KatoForm R e Q y) (q : Q) : R := monomialHom e Q H.mem (Multiplicative.ofAdd q)

theorem monomial_add (H : KatoForm R e Q y) (a b : Q) : monomial H (a + b) = monomial H a * monomial H b := by
  simp only [monomial, ofAdd_add, map_mul]

theorem monomial_zero (H : KatoForm R e Q y) : monomial H 0 = 1 := by
  simp only [monomial, ofAdd_zero, map_one]

noncomputable def monomialIdeal (H : KatoForm R e Q y) (E : Set Q) : Ideal R := Ideal.span (monomial H '' E)

def IsMonoidIdeal (E : Set Q) : Prop := ∀ a ∈ E, ∀ b : Q, a + b ∈ E

theorem nonUnitMonomialIdeal_eq_monomialIdeal_ne_zero (H : KatoForm R e Q y) : nonUnitMonomialIdeal R e Q = monomialIdeal H {q | q ≠ 0} := by
  rw [nonUnitMonomialIdeal, monomialIdeal]
  congr 1
  ext x
  constructor
  · rintro ⟨a, ha, ha0, hx⟩
    exact ⟨⟨a, ha⟩, fun h => ha0 (congrArg Subtype.val h), (Subtype.ext hx).symm⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, q.2, fun h => hq (Subtype.ext h), rfl⟩

theorem monomial_mem_nonUnitMonomialIdeal (H : KatoForm R e Q y) (q : Q) (hq : q ≠ 0) : monomial H q ∈ nonUnitMonomialIdeal R e Q := by
  rw [nonUnitMonomialIdeal_eq_monomialIdeal_ne_zero H]
  exact Ideal.subset_span ⟨q, hq, rfl⟩

theorem exists_nsmul_sum_monomial_mem_pow (H : KatoForm R e Q y) (S : Finset (Fin r → ℤ)) (hS : AddSubmonoid.closure (S : Set (Fin r → ℤ)) = Q)
    (x : Fin r → ℤ) (hx : x ∈ AddSubmonoid.closure (S : Set (Fin r → ℤ))) :
    ∃ n : (S.filter (· ≠ 0)) → ℕ, x = ∑ i, n i • (i : Fin r → ℤ) ∧
      ∀ hq : x ∈ Q, monomial H ⟨x, hq⟩ ∈ nonUnitMonomialIdeal R e Q ^ (∑ i, n i) := by
  classical
  induction hx using AddSubmonoid.closure_induction with
  | mem x hxS =>
    by_cases h0 : x = 0
    · subst h0
      refine ⟨0, by simp, fun hq => ?_⟩
      simp only [Pi.zero_apply, Finset.sum_const_zero, pow_zero, Ideal.one_eq_top]
      trivial
    · have hmem : x ∈ S.filter (· ≠ 0) := Finset.mem_filter.2 ⟨hxS, h0⟩
      refine ⟨Pi.single ⟨x, hmem⟩ 1, ?_, fun hq => ?_⟩
      · rw [Finset.sum_eq_single ⟨x, hmem⟩]
        · simp
        · intro b _ hb
          simp [hb]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_pi_single', if_pos (Finset.mem_univ _), pow_one]
        exact monomial_mem_nonUnitMonomialIdeal H ⟨x, hq⟩ (fun h => h0 (congrArg Subtype.val h))
  | zero =>
    refine ⟨0, by simp, fun hq => ?_⟩
    simp only [Pi.zero_apply, Finset.sum_const_zero, pow_zero, Ideal.one_eq_top]
    trivial
  | add a b ha' hb' ha hb =>
    obtain ⟨n, hn, hna⟩ := ha
    obtain ⟨n', hn', hnb⟩ := hb
    refine ⟨n + n', by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, ← hn, ← hn'], fun hq => ?_⟩
    have haQ : a ∈ Q := hS ▸ ha'
    have hbQ : b ∈ Q := hS ▸ hb'
    have e1 : (⟨a + b, hq⟩ : Q) = ⟨a, haQ⟩ + ⟨b, hbQ⟩ := rfl
    rw [e1, monomial_add, show (∑ i, (n + n') i) = (∑ i, n i) + ∑ i, n' i by
      simp only [Pi.add_apply, Finset.sum_add_distrib], pow_add]
    exact Ideal.mul_mem_mul (hna haQ) (hnb hbQ)

theorem finite_setOf_monomial_not_mem_pow (H : KatoForm R e Q y) (n : ℕ) : {q : Q | monomial H q ∉ nonUnitMonomialIdeal R e Q ^ n}.Finite := by
  classical
  obtain ⟨S, hS, -⟩ := H.toric.1.exists_minimal_closure_eq
  set S' := S.filter (· ≠ 0)
  apply Set.Finite.of_finite_image _ Subtype.val_injective.injOn
  refine (Set.finite_range (fun m : S' → Fin n => ∑ i, (m i : ℕ) • (i : Fin r → ℤ))).subset ?_
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨m, hm, hmem⟩ := exists_nsmul_sum_monomial_mem_pow H S hS q (hS ▸ q.2)
  have hlt : ∑ i, m i < n := by
    by_contra hge
    push Not at hge
    exact hq (Ideal.pow_le_pow_right hge (hmem q.2))
  refine ⟨fun i => ⟨m i, lt_of_le_of_lt (Finset.single_le_sum (fun j _ => Nat.zero_le (m j))
    (Finset.mem_univ i)) hlt⟩, ?_⟩
  simp only
  exact hm.symm

theorem mem_of_forall_mem_sup_pow {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] (I J : Ideal O) (haa : I ≠ ⊤)
    (f : O) (h : ∀ n : ℕ, f ∈ J ⊔ I ^ n) : f ∈ J := by
  have hK := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := O ⧸ J) _ haa
  have hmem : Ideal.Quotient.mk J f ∈
      ⨅ i : ℕ, I ^ i • (⊤ : Submodule O (O ⧸ J)) := by
    rw [Submodule.mem_iInf]
    intro n
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp (h n)
    have : Ideal.Quotient.mk J (x + y) = y • (1 : O ⧸ J) := by
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hx, zero_add, Algebra.smul_def, mul_one]
      rfl
    rw [this]
    exact Submodule.smul_mem_smul hy Submodule.mem_top
  rw [hK, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hmem
  exact hmem

theorem mem_monomialIdeal_sInter_of_isChain [IsLocalRing R] [IsNoetherianRing R] (H : KatoForm R e Q y) (C : Set (Set Q))
    (hch : IsChain (· ⊆ ·) C) (hne : C.Nonempty) (f : R) (hf : ∀ E ∈ C, f ∈ monomialIdeal H E) : f ∈ monomialIdeal H (⋂₀ C) := by
  classical
  refine mem_of_forall_mem_sup_pow (nonUnitMonomialIdeal R e Q) _
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (nonUnitMonomialIdeal_le_maximalIdeal H)) f fun n => ?_
  obtain ⟨E, hE, hEX⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.FaceSaturation.exists_mem_chain_not_mem_of_not_mem_sInter C hch hne (finite_setOf_monomial_not_mem_pow H n).toFinset
  refine (show monomialIdeal H E ≤ monomialIdeal H (⋂₀ C) ⊔ nonUnitMonomialIdeal R e Q ^ n from ?_) (hf E hE)
  rw [monomialIdeal, Ideal.span_le]
  rintro _ ⟨q, hq, rfl⟩
  by_cases hl : monomial H q ∈ nonUnitMonomialIdeal R e Q ^ n
  · exact Ideal.mem_sup_right hl
  · have hqI : q ∈ ⋂₀ C := by
      by_contra hI
      exact hEX q ((Set.Finite.mem_toFinset _).2 hl) hI hq
    exact Ideal.mem_sup_left (Ideal.subset_span ⟨q, hqI, rfl⟩)

theorem exists_minimal_isMonoidIdeal_mem_monomialIdeal [IsLocalRing R] [IsNoetherianRing R] (H : KatoForm R e Q y) (f : R) :
    ∃ E, Minimal (· ∈ {E : Set Q | IsMonoidIdeal E ∧ f ∈ monomialIdeal H E}) E := by
  apply zorn_superset
  intro C hC hch
  rcases C.eq_empty_or_nonempty with rfl | hne
  · refine ⟨Set.univ, ⟨fun _ _ _ => Set.mem_univ _, ?_⟩, by simp⟩
    have h1 : (1 : R) ∈ monomialIdeal H Set.univ := by
      rw [← monomial_zero H]
      exact Ideal.subset_span ⟨0, trivial, rfl⟩
    rw [(Ideal.eq_top_iff_one _).2 h1]
    trivial
  · refine ⟨⋂₀ C, ⟨fun a ha b E hE => (hC hE).1 a (ha E hE) b, ?_⟩,
      fun E hE => Set.sInter_subset_of_mem hE⟩
    exact mem_monomialIdeal_sInter_of_isChain H C hch hne f fun E hE => (hC hE).2

theorem exists_antichain_sum_monomial_mul_eq (H : KatoForm R e Q y) : ∀ (n : ℕ) (A : Finset Q) (h : Q → R), A.card = n →
    ∃ (B : Finset Q) (h' : Q → R), B ⊆ A ∧ (∀ q ∈ B, ∀ q' ∈ B, ∀ b : Q, q' = q + b → q' = q) ∧
      ∑ q ∈ A, monomial H q * h q = ∑ q ∈ B, monomial H q * h' q := by
  classical
  intro n
  induction n with
  | zero =>
    intro A h hA
    rw [Finset.card_eq_zero] at hA
    subst hA
    exact ⟨∅, h, subset_rfl, by simp, rfl⟩
  | succ m ih =>
    intro A h hA
    by_cases hanti : ∀ q ∈ A, ∀ q' ∈ A, ∀ b : Q, q' = q + b → q' = q
    · exact ⟨A, h, subset_rfl, hanti, rfl⟩
    push Not at hanti
    obtain ⟨q, hq, q', hq', b, hb, hne⟩ := hanti
    set h2 : Q → R := fun x => h x + if x = q then monomial H b * h q' else 0
    have hqA' : q ∈ A.erase q' := Finset.mem_erase.2 ⟨fun h => hne h.symm, hq⟩
    obtain ⟨B, h', hBA, hB, hsum⟩ := ih (A.erase q') h2 (by rw [Finset.card_erase_of_mem hq', hA]; rfl)
    refine ⟨B, h', hBA.trans (Finset.erase_subset _ _), hB, ?_⟩
    rw [← hsum, ← Finset.add_sum_erase A _ hq']
    simp only [h2, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', if_pos hqA']
    rw [hb, monomial_add]
    ring

theorem exists_sum_monomial_mul_eq [IsLocalRing R] [IsNoetherianRing R] (H : KatoForm R e Q y) (f : R) (hf : f ≠ 0) :
    ∃ (A : Finset Q) (h : Q → R), A.Nonempty ∧ (∀ q ∈ A, h q ∉ nonUnitMonomialIdeal R e Q) ∧
      f = ∑ q ∈ A, monomial H q * h q := by
  classical
  obtain ⟨E, hmin⟩ := exists_minimal_isMonoidIdeal_mem_monomialIdeal H f
  obtain ⟨hEI, hfE⟩ := hmin.1
  rw [monomialIdeal, Finsupp.mem_span_image_iff_linearCombination] at hfE
  obtain ⟨l, hl, hlf⟩ := hfE
  rw [Finsupp.mem_supported] at hl
  obtain ⟨B, h', hBA, hB, hsum⟩ := exists_antichain_sum_monomial_mul_eq H _ l.support l rfl
  have hf' : f = ∑ q ∈ B, monomial H q * h' q := by
    rw [← hsum, ← hlf, Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun q _ => by rw [smul_eq_mul, mul_comm]
  refine ⟨B, h', ?_, ?_, hf'⟩
  · rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact hf (by rw [hf', Finset.sum_empty])
  intro q0 hq0 hh
  have hsharp := isSharp H
  have hinE : ∀ q ∈ B, q ∈ E := fun q hq => hl (Finset.mem_coe.2 (hBA hq))
  set E' : Set Q := {x | (∃ q ∈ B, q ≠ q0 ∧ ∃ b, x = q + b) ∨ ∃ g : Q, g ≠ 0 ∧ ∃ b, x = q0 + g + b}
  have hE'I : IsMonoidIdeal E' := by
    rintro x (⟨q, hq, hne, b, rfl⟩ | ⟨g, hg, b, rfl⟩) b'
    · exact Or.inl ⟨q, hq, hne, b + b', by rw [add_assoc]⟩
    · exact Or.inr ⟨g, hg, b + b', by rw [add_assoc]⟩
  have hE'E : E' ⊆ E := by
    rintro x (⟨q, hq, -, b, rfl⟩ | ⟨g, -, b, rfl⟩)
    · exact hEI q (hinE q hq) b
    · rw [add_assoc]
      exact hEI q0 (hinE q0 hq0) _
  have hfE' : f ∈ monomialIdeal H E' := by
    rw [hf']
    refine Ideal.sum_mem _ fun q hq => ?_
    by_cases hqq : q = q0
    · subst hqq
      rw [nonUnitMonomialIdeal_eq_monomialIdeal_ne_zero H, monomialIdeal] at hh
      refine Submodule.span_induction (p := fun x _ => monomial H q * x ∈ monomialIdeal H E') ?_ ?_ ?_ ?_ hh
      · rintro _ ⟨g, hg, rfl⟩
        rw [← monomial_add, ← add_zero (q + g)]
        exact Ideal.subset_span ⟨_, Or.inr ⟨g, hg, 0, rfl⟩, rfl⟩
      · rw [mul_zero]
        exact zero_mem _
      · intro x z _ _ hx hz
        rw [mul_add]
        exact add_mem hx hz
      · intro a x _ hx
        rw [smul_eq_mul, mul_left_comm]
        exact Ideal.mul_mem_left _ _ hx
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨q, Or.inl ⟨q, hq, hqq, 0, (add_zero q).symm⟩, rfl⟩)
  rcases hmin.2 ⟨hE'I, hfE'⟩ hE'E (hinE q0 hq0) with ⟨q, hq, hne, b, hb⟩ | ⟨g, hg, b, hb⟩
  · exact hne (hB q hq q0 hq0 b hb).symm
  · apply hg
    have h3 : (g : Fin r → ℤ) + b = 0 := by
      have h := congrArg Subtype.val hb
      simp only [AddSubmonoid.coe_add] at h
      calc (g : Fin r → ℤ) + b = ((q0 : Fin r → ℤ) + g + b) - q0 := by abel
        _ = 0 := by rw [← h]; abel
    exact Subtype.ext (hsharp g g.2 (by rw [neg_eq_of_add_eq_zero_right h3]; exact b.2))

end MonomialIdealWeights
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts

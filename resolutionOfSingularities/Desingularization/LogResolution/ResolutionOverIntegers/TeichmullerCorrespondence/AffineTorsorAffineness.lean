import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.AffineTorsorUnitLocus
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

theorem affineTorsorIsAffine_of_varietyProperties (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) : AffineTorsorIsAffine Λ := by
  intro K _ _ _ jj F Q K₁ _ _ _ _ _ z hz hadj
  classical
  have hs := Q.ne
  choose Ach hAc _ hAeq using Q.aff
  let C : Fin (Q.M + 1) → Subalgebra Λ K₁ := fun i => affineTorsorChart (Ach i) Q.s z i
  let e : Fin (Q.M + 1) → K₁ := fun i => affineTorsorCoord Q.s z i i
  have hratio : ∀ b l, Q.s l / Q.s b ∈ Ach b :=
    fun b l => hB.mem_local.2 fun R hR => by rw [hAeq b] at hR; exact hR.2 l
  have hCc : ∀ i, IsNormalAffineChart (C i) := fun i =>
    (affineTorsorChartSpecEqPreimage_of_varietyProperties Λ hB hV K jj F Q K₁ z hz hadj i (Ach i) (hAc i) (hAeq i)).1
  have he0 : ∀ i, e i ≠ 0 := fun i => JouanolouTrick.affineTorsorCoord_ne_zero Q.s z hs hz i i
  have heC : ∀ i b, e i ∈ C b := by
    intro i b
    show affineTorsorCoord Q.s z i i ∈ C b
    rw [JouanolouTrick.affineTorsorCoord_eq_mul_div Q.s z hs i b i]
    exact Subalgebra.mul_mem _ (JouanolouTrick.affineTorsorCoord_mem_adjoinCoords (Ach b) Q.s z hs b (hratio b) i)
      (Algebra.subset_adjoin (Or.inl (JouanolouTrick.mem_mapToExtensionField.2 ⟨_, hratio b i, rfl⟩)))
  have hW : ∀ R ∈ affineTorsorSpace F.X Q.s z, ∃ b, R ∈ spec (C b) := by
    rintro R ⟨b, Ab, _, hAbeq, hR⟩
    refine ⟨b, ?_⟩
    have : Ab = Ach b := JouanolouTrick.eq_of_spec_eq hB (hAbeq.trans (hAeq b).symm)
    rw [this] at hR; exact hR
  have hCW : ∀ b, spec (C b) ⊆ affineTorsorSpace F.X Q.s z := fun b R hR => ⟨b, Ach b, hAc b, hAeq b, hR⟩
  let Γ : Subalgebra Λ K₁ := ⨅ (R : Subalgebra Λ K₁) (_ : R ∈ affineTorsorSpace F.X Q.s z), R
  have hmemΓ : ∀ x, x ∈ Γ ↔ ∀ R ∈ affineTorsorSpace F.X Q.s z, x ∈ R := by
    intro x; simp only [Γ, Algebra.mem_iInf]
  have hΓC : ∀ b, Γ ≤ C b := fun b x hx => hB.mem_local.2 fun R hR => (hmemΓ x).1 hx R (hCW b hR)
  have hCΓ : ∀ x, (∀ b, x ∈ C b) → x ∈ Γ := fun x h => (hmemΓ x).2 fun R hR => by
    obtain ⟨b, hb⟩ := hW R hR; exact CubeExtension.le_of_mem_spec hb (h b)
  have heΓ : ∀ i, e i ∈ Γ := fun i => hCΓ _ (heC i)
  have hsum : ∑ i, e i = 1 := JouanolouTrick.sum_unitCombination_mul_eq_one Q.s z (hs 0)
  have hD : ∀ i, {R | R ∈ affineTorsorSpace F.X Q.s z ∧ IsUnitIn R (e i)} = spec (away (C i) (e i)) := fun i =>
    JouanolouTrick.affineTorsorSpace_isUnitIn_eq_spec_away hB hV F Q z hz hadj i (Ach i) (hAc i) (hAeq i)
  have haway : ∀ i, away Γ (e i) = away (C i) (e i) := by
    intro i
    apply le_antisymm
    · exact Algebra.adjoin_mono (Set.union_subset_union_left _ (hΓC i))
    · intro x hx
      have hxb : ∀ b, ∃ n : ℕ, e i ^ n * x ∈ C b := by
        intro b
        rw [← hB.mem_away (heC i b) (he0 i), hB.mem_local]
        intro R hR
        rw [(hB.away_chart (hCc b) (heC i b) (he0 i)).2] at hR
        have hRi : R ∈ spec (away (C i) (e i)) := by rw [← hD i]; exact ⟨hCW b hR.1, hR.2⟩
        exact CubeExtension.le_of_mem_spec hRi hx
      choose n hn using hxb
      have hN : e i ^ (∑ b, n b) * x ∈ Γ := hCΓ _ fun b => by
        have hle : n b ≤ ∑ b, n b := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
        have : e i ^ (∑ b, n b) * x = e i ^ (∑ b, n b - n b) * (e i ^ n b * x) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
        rw [this]; exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (heC i b) _) (hn b)
      rw [hB.mem_away (heΓ i) (he0 i)]; exact ⟨_, hN⟩
  have haway_mem : ∀ i, ∀ x ∈ C i, ∃ n : ℕ, e i ^ n * x ∈ Γ := by
    intro i x hx
    have : x ∈ away Γ (e i) := by rw [haway i]; exact Algebra.subset_adjoin (Or.inl hx)
    exact (hB.mem_away (heΓ i) (he0 i)).1 this
  have hΓc : IsNormalAffineChart Γ := by
    refine ⟨?_, ?_, ?_⟩
    · choose T hT using fun b => (hCc b).1
      choose nT hnT using fun b (t : T b) => haway_mem b t (by rw [← hT b]; exact Algebra.subset_adjoin t.2)
      let G₀ : Set K₁ := Set.range e ∪ ⋃ b, Set.range (fun t : T b => e b ^ nT b t * (t : K₁))
      have hG₀fin : G₀.Finite := (Set.finite_range e).union (Set.finite_iUnion fun b => Set.finite_range _)
      let B' := Algebra.adjoin Λ G₀
      have hB'Γ : B' ≤ Γ := by
        apply Algebra.adjoin_le
        rintro x (⟨i, rfl⟩ | hx)
        · exact heΓ i
        · obtain ⟨b, ⟨t, rfl⟩⟩ := Set.mem_iUnion.1 hx; exact hnT b t
      have heB' : ∀ i, e i ∈ B' := fun i => Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
      have hΓB' : Γ ≤ B' := by
        intro x hx
        have hxb : ∀ b, ∃ N : ℕ, e b ^ N * x ∈ B' := by
          intro b
          rw [← hB.mem_away (heB' b) (he0 b)]
          have hCle : C b ≤ away B' (e b) := by
            rw [← hT b]
            apply Algebra.adjoin_le
            intro t ht
            have h1 : e b ^ nT b ⟨t, ht⟩ * t ∈ away B' (e b) :=
              Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr (Set.mem_iUnion.2 ⟨b, ⟨t, ht⟩, rfl⟩))))
            have h2 : (e b)⁻¹ ∈ away B' (e b) := Algebra.subset_adjoin (Or.inr rfl)
            have h3 : t = e b ^ nT b ⟨t, ht⟩ * t * ((e b)⁻¹) ^ nT b ⟨t, ht⟩ := by
              rw [inv_pow, mul_comm (_ ^ _) t, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (he0 b)), mul_one]
            rw [h3]; exact Subalgebra.mul_mem _ h1 (Subalgebra.pow_mem _ h2 _)
          exact hCle (hΓC b hx)
        choose N hN using hxb
        let I : Ideal B' :=
          { carrier := {y | (y : K₁) * x ∈ B'}
            add_mem' := by
              intro a b ha hb
              show ((a : K₁) + b) * x ∈ B'
              rw [add_mul]; exact add_mem ha hb
            zero_mem' := by show (0 : K₁) * x ∈ B'; rw [zero_mul]; exact zero_mem _
            smul_mem' := by
              intro c y hy
              show ((c : K₁) * y) * x ∈ B'
              rw [mul_assoc]; exact Subalgebra.mul_mem _ c.2 hy }
        let e' : Fin (Q.M + 1) → B' := fun i => ⟨e i, heB' i⟩
        have hspan : Ideal.span (Set.range e') = ⊤ := by
          rw [Ideal.eq_top_iff_one]
          have h1 : (1 : B') = ∑ i, e' i := Subtype.ext (by simp [e', hsum])
          rw [h1]
          exact Ideal.sum_mem _ fun i _ => Ideal.subset_span ⟨i, rfl⟩
        have hpow := Ideal.span_pow_eq_top (Set.range e') hspan (∑ b, N b)
        have hle : Ideal.span ((fun y => y ^ (∑ b, N b)) '' Set.range e') ≤ I := by
          rw [Ideal.span_le]
          rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
          show (e b) ^ (∑ b, N b) * x ∈ B'
          have hle' : N b ≤ ∑ b, N b := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
          have : e b ^ (∑ b, N b) * x = e b ^ (∑ b, N b - N b) * (e b ^ N b * x) := by
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle']
          rw [this]; exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (heB' b) _) (hN b)
        rw [hpow, top_le_iff] at hle
        have h1I : (1 : B') ∈ I := by rw [hle]; exact Submodule.mem_top
        have : (1 : K₁) * x ∈ B' := h1I
        rwa [one_mul] at this
      refine ⟨hG₀fin.toFinset, ?_⟩
      rw [Set.Finite.coe_toFinset]
      exact le_antisymm hB'Γ hΓB'
    · intro x
      obtain ⟨a, ha, b, hb, hb0, rfl⟩ := (hCc 0).2.1 x
      obtain ⟨n, hn⟩ := haway_mem 0 a ha
      obtain ⟨m, hm⟩ := haway_mem 0 b hb
      refine ⟨e 0 ^ m * (e 0 ^ n * a), Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (heΓ 0) _) hn,
        e 0 ^ n * (e 0 ^ m * b), Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (heΓ 0) _) hm,
        mul_ne_zero (pow_ne_zero _ (he0 0)) (mul_ne_zero (pow_ne_zero _ (he0 0)) hb0), ?_⟩
      rw [div_eq_div_iff hb0 (mul_ne_zero (pow_ne_zero _ (he0 0)) (mul_ne_zero (pow_ne_zero _ (he0 0)) hb0))]
      ring
    · intro x hx
      apply hCΓ
      intro b
      apply (hCc b).2.2
      rw [hB.normal_val] at hx ⊢
      exact fun O hO hCO => hx O hO ((hΓC b).trans hCO)
  refine ⟨Γ, hΓc, ?_⟩
  have hunit : ∀ R : Subalgebra Λ K₁, IsLocalSubalgebra R → (∀ i, e i ∈ R) → ∃ i, IsUnitIn R (e i) := by
    intro R hR he
    by_contra hn
    push Not at hn
    have h1 : (1 : K₁) ∈ nonUnitsIn R := by
      rw [← hB.nonU_add hR, ← hsum]
      exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨he i, hn i⟩
    exact h1.2 ⟨R.one_mem, one_ne_zero, by simp⟩
  ext R
  constructor
  · intro hR
    have hRloc : IsLocalSubalgebra R := (hB.spec_iff.1 hR).1
    obtain ⟨i, hi⟩ := hunit R hRloc fun i => CubeExtension.le_of_mem_spec hR (heΓ i)
    have h1 : R ∈ spec (away Γ (e i)) := by
      rw [(hB.away_chart hΓc (heΓ i) (he0 i)).2]; exact ⟨hR, hi⟩
    rw [haway i, ← hD i] at h1
    exact h1.1
  · intro hR
    obtain ⟨b, hb⟩ := hW R hR
    have hRloc : IsLocalSubalgebra R := (hB.spec_iff.1 hb).1
    obtain ⟨i, hi⟩ := hunit R hRloc fun i => CubeExtension.le_of_mem_spec hb (heC i b)
    have h1 : R ∈ spec (away (C i) (e i)) := by rw [← hD i]; exact ⟨hR, hi⟩
    rw [← haway i, (hB.away_chart hΓc (heΓ i) (he0 i)).2] at h1
    exact h1.1

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc

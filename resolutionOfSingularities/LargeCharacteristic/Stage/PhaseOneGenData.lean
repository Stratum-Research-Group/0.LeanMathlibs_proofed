import LargeCharacteristic.Stage.PhaseOneGenBasis

noncomputable section

universe u

open scoped ENNReal
open IsLocalRing

namespace LargeCharacteristic

variable {k : Type u} [Field k] {d : ℕ} (I : StageInvariant k d)
variable {R : Type u} [CommRing R] [Algebra k R] {r : ℕ} (st : AffineStage R r)
variable (io₀ : Lex (ℕᵒᵈ × ℝ≥0∞)) (ep₀ : Fin r → ℝ)

def phaseOneGen_M (q : Ideal st.algebra) [q.IsPrime] {e : ℕ} (z : Fin e → st.algebra)
    (α : Fin e → ℝ) (b : ℝ) : Ideal (Localization.AtPrime q) :=
  Ideal.span {g | ∃ (β : Fin e →₀ ℕ) (γ : Fin r →₀ ℕ),
    (∀ j, γ j ≠ 0 → st.tauElem j ∈ q) ∧
    b ≤ ∑ i, (β i : ℝ) * α i + ∑ j, (γ j : ℝ) * ep₀ j ∧
    g = algebraMap st.algebra (Localization.AtPrime q)
      ((∏ i, z i ^ β i) * ∏ j, st.tauElem j ^ γ j)}

section MLemmas

variable {q : Ideal st.algebra} [q.IsPrime] {e : ℕ} (z : Fin e → st.algebra) (α : Fin e → ℝ)

theorem phaseOneGen_M_antitone {b b' : ℝ} (h : b ≤ b') :
    phaseOneGen_M st ep₀ q z α b' ≤ phaseOneGen_M st ep₀ q z α b := by
  refine Ideal.span_mono ?_
  rintro g ⟨β, γ, hγ, hw, rfl⟩
  exact ⟨β, γ, hγ, h.trans hw, rfl⟩

theorem phaseOneGen_M_eq_top {b : ℝ} (h : b ≤ 0) : phaseOneGen_M st ep₀ q z α b = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  refine Ideal.subset_span ⟨0, 0, fun j h => absurd rfl h, by simpa using h, by simp⟩

theorem phaseOneGen_M_mul (b b' : ℝ) :
    phaseOneGen_M st ep₀ q z α b * phaseOneGen_M st ep₀ q z α b' ≤
      phaseOneGen_M st ep₀ q z α (b + b') := by
  unfold phaseOneGen_M
  rw [Ideal.span_mul_span']
  refine Ideal.span_mono ?_
  rintro _ ⟨_, ⟨β, γ, hγ, hw, rfl⟩, _, ⟨β', γ', hγ', hw', rfl⟩, rfl⟩
  refine ⟨β + β', γ + γ', fun j hj => ?_, ?_, ?_⟩
  · by_cases h0 : γ j = 0
    · exact hγ' j (by simpa [h0] using hj)
    · exact hγ j h0
  · simp only [Finsupp.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    linarith
  · simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, map_mul]
    ring

theorem phaseOneGen_z_mem_M (i : Fin e) :
    algebraMap st.algebra (Localization.AtPrime q) (z i) ∈ phaseOneGen_M st ep₀ q z α (α i) := by
  classical
  refine Ideal.subset_span ⟨Finsupp.single i 1, 0, fun j h => absurd rfl h, ?_, ?_⟩
  · rw [Finset.sum_eq_single i (fun i' _ hi' => by simp [Ne.symm hi']) (by simp)]
    simp
  · rw [Finset.prod_eq_single i (fun i' _ hi' => by simp [Ne.symm hi']) (by simp)]
    simp

theorem phaseOneGen_tau_mem_M (j : Fin r) (hj : st.tauElem j ∈ q) :
    algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) ∈
      phaseOneGen_M st ep₀ q z α (ep₀ j) := by
  classical
  refine Ideal.subset_span ⟨0, Finsupp.single j 1, fun j' h => ?_, ?_, ?_⟩
  · by_cases hjj : j' = j
    · exact hjj ▸ hj
    · simp [Ne.symm hjj] at h
  · rw [Finset.sum_eq_single j (fun j' _ hj' => by simp [Ne.symm hj']) (by simp)]
    simp
  · rw [Finset.prod_eq_single j (fun j' _ hj' => by simp [Ne.symm hj']) (by simp)]
    simp

end MLemmas

section Lift

variable {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]

theorem lift_cotClass_linearIndependent {m₀ e₀ f₀ : ℕ} (x : Fin m₀ → O) (Y : Fin e₀ → O)
    (u : Fin f₀ → O)
    (hspan : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u) = maximalIdeal O)
    (hrank : Module.finrank (ResidueField O) (CotangentSpace O) = m₀ + e₀ + f₀) :
    LinearIndependent (ResidueField O)
      (fun t : Fin m₀ ⊕ Fin e₀ ⊕ Fin f₀ => cotClass (Sum.elim x (Sum.elim Y u) t)) := by
  have hT : Set.range x ∪ Set.range Y ∪ Set.range u ⊆ maximalIdeal O := by
    rw [← hspan]; exact Ideal.subset_span
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ ?_
  · intro v _
    obtain ⟨⟨y, hy⟩, rfl⟩ := (maximalIdeal O).toCotangent_surjective v
    rw [← cotClass_of_mem hy]
    have h1 := (cotClass_mem_span_iff hT hy).2 (Submodule.mem_sup_left (hspan ▸ hy))
    refine (Submodule.span_mono ?_) h1
    rintro _ ⟨t, ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩), rfl⟩
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr (Sum.inl i), rfl⟩
    · exact ⟨Sum.inr (Sum.inr i), rfl⟩
  · simp [hrank, add_assoc]

end Lift

section Setting

variable [IsNoetherianRing R] [Algebra.FiniteType k R] (hS1 : st.S1) (hS5 : st.S5)
    (heft : ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q → EFTLocal k d (Localization.AtPrime q))
    (hle : ∀ (q : Ideal st.algebra) (hq : q.IsPrime), st.IsPoint q → io₀ ≤ st.ioAt I q hq)

include hS1 hS5 heft hle

theorem phaseOneGen_ideal_le_M (q : Ideal st.algebra) [q.IsPrime]
    (hqS : q ∈ st.phaseOneSigma I io₀ ep₀) {m₀ e₀ f₀ : ℕ} (x : Fin m₀ → Localization.AtPrime q)
    (Y : Fin e₀ → Localization.AtPrime q) (u : Fin f₀ → Localization.AtPrime q) (w : Fin e₀ → ℚ)
    (hl : IsInvariantLift (I.mu (Localization.AtPrime q)) (I.ideal (Localization.AtPrime q))
      (I.centre (Localization.AtPrime q)) x Y u w)
    (D : ℕ) (hD : 0 < D) (hDw : ∀ j, ∃ n : ℕ, (D : ℝ) * (w j : ℝ) = n)
    {e : ℕ} (z : Fin e → st.algebra) (α : Fin e → ℝ)
    (hz : ∀ i, phaseOneGen_even st q (z i) ∧
      α i ∈ insert (0 : ℝ) (insert 1 (Finset.univ.image fun j => (w j : ℝ))) ∧
      phaseOneGen_lvlMem I st io₀ ep₀ q (α i) (z i))
    (hB3 : ∀ c ∈ insert (0 : ℝ) (insert 1 (Finset.univ.image fun j => (w j : ℝ))), 0 < c → c ≤ 1 →
      ∀ y ∈ I.ideal (Localization.AtPrime q) c,
        y ∈ Ideal.span ((fun i => algebraMap st.algebra (Localization.AtPrime q) (z i)) '' {i | c ≤ α i} ∪
          (fun j => algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)) ''
            {j | st.tauElem j ∈ q ∧ c ≤ ep₀ j}) ⊔ maximalIdeal (Localization.AtPrime q) ^ 2) :
    ∀ b, 0 < b → b ≤ 1 → I.ideal (Localization.AtPrime q) b ≤ phaseOneGen_M st ep₀ q z α b := by
  classical
  have hE := heft q hqS.2.1
  have := phaseOneSigma_isNoetherianRing st hS1
  have : IsNoetherianRing (Localization.AtPrime q) :=
    IsLocalization.isNoetherianRing q.primeCompl _ inferInstance
  set s : Finset ℝ := insert (0 : ℝ) (insert 1 (Finset.univ.image fun j => (w j : ℝ))) with hs
  have hA := hl.2.2.2.2.1
  have hmspan := hl.2.1
  have hwpos : ∀ j, (0 : ℝ) < w j := fun j => by exact_mod_cast (hl.1 j).1
  have hw1 : ∀ j, (w j : ℝ) ≤ 1 := fun j => by exact_mod_cast (hl.1 j).2
  have hxm : ∀ i, x i ∈ maximalIdeal (Localization.AtPrime q) := fun i => by
    rw [← hmspan]; exact Ideal.subset_span (Or.inl (Or.inl ⟨i, rfl⟩))
  have hYm : ∀ j, Y j ∈ maximalIdeal (Localization.AtPrime q) := fun j => by
    rw [← hmspan]; exact Ideal.subset_span (Or.inl (Or.inr ⟨j, rfl⟩))
  have hYA : ∀ b, 0 < b → b ≤ 1 → ∀ β : Fin e₀ →₀ ℕ, b ≤ ∑ i, (β i : ℝ) * (w i : ℝ) →
      ∏ i, Y i ^ β i ∈ I.ideal (Localization.AtPrime q) b := fun b hb hb1 β hβ => by
    rw [hA b hb hb1]
    exact Submodule.mem_sup_right (Ideal.subset_span ⟨β, hβ, rfl⟩)
  have hprod1 : ∀ j, ∏ i, Y i ^ (Finsupp.single j 1 : Fin e₀ →₀ ℕ) i = Y j := fun j => by
    rw [Finset.prod_eq_single j (fun i _ hi => by simp [Ne.symm hi]) (by simp)]
    simp
  have hwt1 : ∀ j, ∑ i, ((Finsupp.single j 1 : Fin e₀ →₀ ℕ) i : ℝ) * (w i : ℝ) = w j := fun j => by
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [Ne.symm hi]) (by simp)]
    simp
  have hYjA : ∀ b, 0 < b → b ≤ 1 → ∀ j, b ≤ (w j : ℝ) → Y j ∈ I.ideal (Localization.AtPrime q) b :=
    fun b hb hb1 j hj => by
      rw [← hprod1 j]; exact hYA b hb hb1 _ (by rw [hwt1]; exact hj)
  have hxA : ∀ b, 0 < b → b ≤ 1 → ∀ i, x i ∈ I.ideal (Localization.AtPrime q) b :=
    fun b hb hb1 i => by
      rw [hA b hb hb1]; exact Submodule.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)
  choose nn hnn using hDw
  have hint : ∀ β : Fin e₀ →₀ ℕ, (∑ i, (β i : ℝ) * (w i : ℝ)) * D = ((∑ i, β i * nn i : ℕ) : ℝ) := by
    intro β
    rw [Finset.sum_mul]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hnn i]; ring
  have hceil : ∀ c b : ℝ, c < b → ∀ n : ℕ, c * D = n → ⌈c * D⌉₊ < ⌈b * D⌉₊ := by
    intro c b hcb n hn
    rw [hn, Nat.ceil_natCast]
    refine Nat.lt_ceil.2 ?_
    rw [← hn]
    exact mul_lt_mul_of_pos_right hcb (by exact_mod_cast hD)
  have hli := lift_cotClass_linearIndependent x Y u hmspan hl.2.2.1
  have hep1 : ∀ j, ep₀ j ≤ 1 := fun j => by
    rw [← hqS.2.2.2]; exact Real.sSup_le (fun a ha => ha.2.1) zero_le_one
  have hTA : ∀ c ∈ s, ∀ b, 0 < b → b ≤ c → c ≤ 1 →
      (fun i => algebraMap st.algebra (Localization.AtPrime q) (z i)) '' {i | c ≤ α i} ∪
          (fun j => algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)) ''
            {j | st.tauElem j ∈ q ∧ c ≤ ep₀ j} ⊆
        (I.ideal (Localization.AtPrime q) b : Set _) ∩ (phaseOneGen_M st ep₀ q z α b : Set _) := by
    intro c _ b hb hbc hc1
    rintro _ (⟨i, hi, rfl⟩ | ⟨j, ⟨hj, hjc⟩, rfl⟩)
    · have hαpos : 0 < α i := lt_of_lt_of_le hb (hbc.trans hi)
      rcases (hz i).2.2 with ⟨h0, -⟩ | ⟨-, h1, hC⟩
      · exact absurd h0 (not_le.2 hαpos)
      · refine ⟨phaseOneGen_ideal_antitone I _ hE hb (hbc.trans hi) h1
          (phaseOneGen_alg_mem_ideal I st io₀ ep₀ hS1 hS5 heft hle q hqS hαpos h1 hC), ?_⟩
        exact phaseOneGen_M_antitone st ep₀ z α (hbc.trans hi) (phaseOneGen_z_mem_M st ep₀ z α i)
    · have hjpos : 0 < ep₀ j := lt_of_lt_of_le hb (hbc.trans hjc)
      have hτ := (phaseOne_epAt_spec I st hS1 hS5 q hqS.2.1 hE x Y u w hl j).2.1
      rw [hqS.2.2.2] at hτ
      refine ⟨phaseOneGen_ideal_antitone I _ hE hb (hbc.trans hjc) (hep1 j) (hτ hjpos), ?_⟩
      exact phaseOneGen_M_antitone st ep₀ z α (hbc.trans hjc) (phaseOneGen_tau_mem_M st ep₀ z α j hj)
  suffices H : ∀ n : ℕ, ∀ b : ℝ, 0 < b → b ≤ 1 → ⌈b * D⌉₊ ≤ n →
      I.ideal (Localization.AtPrime q) b ≤ phaseOneGen_M st ep₀ q z α b from
    fun b hb hb1 => H _ b hb hb1 le_rfl
  intro n
  induction n with
  | zero =>
    intro b hb _ hbn
    have : 0 < ⌈b * D⌉₊ := Nat.ceil_pos.2 (mul_pos hb (by exact_mod_cast hD))
    omega
  | succ n ih =>
    intro b hb hb1 hbn
    have IH : ∀ c : ℝ, 0 < c → c ≤ 1 → ⌈c * D⌉₊ < ⌈b * D⌉₊ →
        I.ideal (Localization.AtPrime q) c ≤ phaseOneGen_M st ep₀ q z α c :=
      fun c h1 h2 h3 => ih c h1 h2 (by omega)

    have GY : ∀ β : Fin e₀ →₀ ℕ, b ≤ ∑ i, (β i : ℝ) * (w i : ℝ) →
        (∃ j, β = Finsupp.single j 1 ∧ b ≤ (w j : ℝ)) ∨
          (∏ i, Y i ^ β i ∈ maximalIdeal (Localization.AtPrime q) ^ 2 ∧
            ∏ i, Y i ^ β i ∈ phaseOneGen_M st ep₀ q z α b ⊔
              maximalIdeal (Localization.AtPrime q) * I.ideal (Localization.AtPrime q) b) := by
      intro β hβ
      obtain ⟨j, hj⟩ : ∃ j, β j ≠ 0 := by
        by_contra hc
        push Not at hc
        have : ∑ i, (β i : ℝ) * (w i : ℝ) = 0 := by simp [hc]
        linarith
      set β' := β - Finsupp.single j 1 with hβ'
      have hβeq : β = β' + Finsupp.single j 1 := by
        ext i
        simp only [hβ', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
          Finsupp.single_apply]
        split_ifs with h
        · subst h; omega
        · omega
      have hprod : ∏ i, Y i ^ β i = (∏ i, Y i ^ β' i) * Y j := by
        conv_lhs => rw [hβeq]
        simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
        rw [hprod1]
      have hwt : ∑ i, (β i : ℝ) * (w i : ℝ) = ∑ i, (β' i : ℝ) * (w i : ℝ) + w j := by
        conv_lhs => rw [hβeq]
        simp only [Finsupp.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
        rw [hwt1]
      by_cases hβ'0 : β' = 0
      · left
        refine ⟨j, by rw [hβeq, hβ'0, zero_add], ?_⟩
        rw [hwt, hβ'0] at hβ
        simpa using hβ
      · right
        obtain ⟨j', hj'⟩ : ∃ j', β' j' ≠ 0 := by
          by_contra hc
          push Not at hc
          exact hβ'0 (Finsupp.ext hc)
        have hY'm : ∏ i, Y i ^ β' i ∈ maximalIdeal (Localization.AtPrime q) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j')]
          exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (hYm j') _ (Nat.pos_of_ne_zero hj'))
        refine ⟨?_, ?_⟩
        · rw [hprod, pow_two]
          exact Ideal.mul_mem_mul hY'm (hYm j)
        · by_cases h1 : b ≤ (w j : ℝ)
          · rw [hprod]
            exact Submodule.mem_sup_right (Ideal.mul_mem_mul hY'm (hYjA b hb hb1 j h1))
          · by_cases h2 : b ≤ ∑ i, (β' i : ℝ) * (w i : ℝ)
            · rw [hprod, mul_comm (∏ i, Y i ^ β' i) (Y j)]
              exact Submodule.mem_sup_right (Ideal.mul_mem_mul (hYm j) (hYA b hb hb1 β' h2))
            · push Not at h1 h2
              have hwt'pos : 0 < ∑ i, (β' i : ℝ) * (w i : ℝ) := by
                have h3 : (β' j' : ℝ) * (w j' : ℝ) ≤ ∑ i, (β' i : ℝ) * (w i : ℝ) :=
                  Finset.single_le_sum (f := fun i => (β' i : ℝ) * (w i : ℝ))
                    (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hwpos i).le) (Finset.mem_univ j')
                have h4 : 0 < (β' j' : ℝ) * (w j' : ℝ) :=
                  mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hj') (hwpos j')
                linarith
              have i1 := IH (w j) (hwpos j) (hw1 j) (hceil _ _ h1 _ (by rw [mul_comm]; exact hnn j))
              have i2 := IH _ hwt'pos (by linarith) (hceil _ _ h2 _ (hint β'))
              have hm1 := i1 (hYjA (w j) (hwpos j) (hw1 j) j le_rfl)
              have hm2 := i2 (hYA _ hwt'pos (by linarith) β' le_rfl)
              rw [hprod]
              refine Submodule.mem_sup_left (phaseOneGen_M_antitone st ep₀ z α (by linarith)
                (phaseOneGen_M_mul st ep₀ z α _ _ (Ideal.mul_mem_mul hm2 hm1)))

    have G1' : ∀ ρ ∈ I.ideal (Localization.AtPrime q) b, ρ ∈ maximalIdeal (Localization.AtPrime q) ^ 2 →
        ρ ∈ phaseOneGen_M st ep₀ q z α b ⊔
          maximalIdeal (Localization.AtPrime q) * I.ideal (Localization.AtPrime q) b := by
      intro ρ hρA hρm
      have hρA' := hρA
      rw [hA b hb hb1] at hρA'
      obtain ⟨ρx, hρx, ρy, hρy, rfl⟩ := Submodule.mem_sup.1 hρA'
      have hwMI : ρy ∈ Ideal.span (Set.range (fun j : {j // b ≤ (w j : ℝ)} => Y j.1)) ⊔
          (maximalIdeal (Localization.AtPrime q) ^ 2 ⊓ (phaseOneGen_M st ep₀ q z α b ⊔
            maximalIdeal (Localization.AtPrime q) * I.ideal (Localization.AtPrime q) b)) := by
        refine (Ideal.span_le.2 ?_) hρy
        rintro g ⟨β, hβ, rfl⟩
        rcases GY β hβ with ⟨j, rfl, hj⟩ | ⟨h1, h2⟩
        · exact Submodule.mem_sup_left (Ideal.subset_span ⟨⟨j, hj⟩, (hprod1 j).symm⟩)
        · exact Submodule.mem_sup_right ⟨h1, h2⟩
      obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.1 hwMI
      obtain ⟨rr, hrr⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hρx
      obtain ⟨ss, hss⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hy1
      have hy2m : y2 ∈ maximalIdeal (Localization.AtPrime q) ^ 2 := hy2.1
      have hsum : ∑ t, Sum.elim rr ss t * Sum.elim x (fun j : {j // b ≤ (w j : ℝ)} => Y j.1) t ∈
          maximalIdeal (Localization.AtPrime q) ^ 2 := by
        rw [Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Sum.elim_inr]
        have : ∑ i, rr i * x i + ∑ j, ss j * Y j.1 = (ρx + (y1 + y2)) - y2 := by
          rw [← hrr, ← hss]
          simp only [smul_eq_mul]
          ring
        rw [this]
        exact sub_mem hρm hy2m
      have hli' : LinearIndependent (ResidueField (Localization.AtPrime q))
          (fun t => cotClass (Sum.elim x (fun j : {j // b ≤ (w j : ℝ)} => Y j.1) t)) := by
        have hinj : Function.Injective
            (Sum.map (id : Fin m₀ → Fin m₀)
              (fun j : {j // b ≤ (w j : ℝ)} => (Sum.inl j.1 : Fin e₀ ⊕ Fin f₀))) :=
          Sum.map_injective.2 ⟨Function.injective_id, fun (a a' : {j // b ≤ (w j : ℝ)})
            (h : (Sum.inl a.1 : Fin e₀ ⊕ Fin f₀) = Sum.inl a'.1) => Subtype.ext (Sum.inl_injective h)⟩
        have := hli.comp _ hinj
        convert this using 1
        funext t
        cases t <;> rfl
      have hcoef := mem_maximalIdeal_of_cotClass_linearIndependent _
        (fun t => by cases t; exacts [hxm _, hYm _]) hli' (Sum.elim rr ss) hsum
      have h1 : ρx ∈ maximalIdeal (Localization.AtPrime q) * I.ideal (Localization.AtPrime q) b := by
        rw [← hrr]
        exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (hcoef (Sum.inl i)) (hxA b hb hb1 i)
      have h2 : y1 ∈ maximalIdeal (Localization.AtPrime q) * I.ideal (Localization.AtPrime q) b := by
        rw [← hss]
        exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_mul (hcoef (Sum.inr j)) (hYjA b hb hb1 j.1 j.2)
      rw [← add_assoc]
      exact add_mem (Submodule.mem_sup_right (add_mem h1 h2)) hy2.2

    have G1 : ∀ c ∈ s, b ≤ c → c ≤ 1 → ∀ y ∈ I.ideal (Localization.AtPrime q) c,
        y ∈ phaseOneGen_M st ep₀ q z α b ⊔
          maximalIdeal (Localization.AtPrime q) * I.ideal (Localization.AtPrime q) b := by
      intro c hc hbc hc1 y hy
      have hc0 : 0 < c := hb.trans_le hbc
      obtain ⟨t, ht, ρ, hρ, rfl⟩ := Submodule.mem_sup.1 (hB3 c hc hc0 hc1 y hy)
      have hT := hTA c hc b hb hbc hc1
      have htA : t ∈ I.ideal (Localization.AtPrime q) b :=
        (Ideal.span_le.2 fun g hg => (hT hg).1) ht
      have htM : t ∈ phaseOneGen_M st ep₀ q z α b :=
        (Ideal.span_le.2 fun g hg => (hT hg).2) ht
      have hyA : t + ρ ∈ I.ideal (Localization.AtPrime q) b :=
        phaseOneGen_ideal_antitone I _ hE hb hbc hc1 hy
      have hρA : ρ ∈ I.ideal (Localization.AtPrime q) b := by
        have := sub_mem hyA htA
        rwa [add_sub_cancel_left] at this
      exact add_mem (Submodule.mem_sup_left htM) (G1' ρ hρA hρ)
    have key : I.ideal (Localization.AtPrime q) b ≤ phaseOneGen_M st ep₀ q z α b ⊔
        maximalIdeal (Localization.AtPrime q) • I.ideal (Localization.AtPrime q) b := by
      intro y hy
      rw [Ideal.smul_eq_mul]
      have hy' := hy
      rw [hA b hb hb1] at hy'
      obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.1 hy'
      refine add_mem ((Ideal.span_le.2 ?_) hy1) ((Ideal.span_le.2 ?_) hy2)
      · rintro _ ⟨i, rfl⟩
        exact G1 1 (by simp [hs]) hb1 le_rfl _ (hxA 1 one_pos le_rfl i)
      · rintro _ ⟨β, hβ, rfl⟩
        rcases GY β hβ with ⟨j, rfl, hj⟩ | ⟨-, h2⟩
        · rw [hprod1]
          exact G1 (w j) (by simp [hs]) hj (hw1 j) _ (hYjA (w j) (hwpos j) (hw1 j) j le_rfl)
        · exact h2
    exact Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (IsLocalRing.maximalIdeal_le_jacobson ⊥) key

theorem phaseOneGen_data (q : Ideal st.algebra) [q.IsPrime]
    (hqS : q ∈ st.phaseOneSigma I io₀ ep₀) :
    ∃ (e : ℕ) (z : Fin e → st.algebra) (α : Fin e → ℝ),
      (∀ i, ((z i : st.algebra) : Laurent R r).IsHomogeneous ∧
        (∀ l, ((z i : st.algebra) : Laurent R r).IsHomogeneousOfDegree l →
          ∀ j, st.tauElem j ∈ q → Even (l j)) ∧
        0 ≤ α i ∧ α i ≤ 1 ∧
        (α i = 0 → z i ∈ q) ∧ (0 < α i → z i ∈ st.phaseOneCentreIdeal I io₀ ep₀ (α i))) ∧
      Ideal.span (Set.range (fun i => algebraMap st.algebra (Localization.AtPrime q) (z i)) ∪
          (fun j => algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)) ''
            {j | st.tauElem j ∈ q}) =
        IsLocalRing.maximalIdeal (Localization.AtPrime q) ∧
      Module.finrank (IsLocalRing.ResidueField (Localization.AtPrime q))
          (IsLocalRing.CotangentSpace (Localization.AtPrime q)) =
        e + {j | st.tauElem j ∈ q}.ncard ∧
      ∀ b : ℝ, 0 < b → b ≤ 1 →
        I.ideal (Localization.AtPrime q) b ≤ phaseOneGen_M st ep₀ q z α b := by
  classical
  have hE := heft q hqS.2.1
  have := phaseOneSigma_isNoetherianRing st hS1
  have : IsNoetherianRing (Localization.AtPrime q) :=
    IsLocalization.isNoetherianRing q.primeCompl _ inferInstance
  obtain ⟨m₀, e₀, f₀, x, Y, u, w, hl⟩ := I.lift _ hE
  obtain ⟨e, z, α, hz, hli, hspan, hB3⟩ := phaseOneGen_basis I st io₀ ep₀ hS1 hS5 heft hle q hqS
    (insert (0 : ℝ) (insert 1 (Finset.univ.image fun j => (w j : ℝ)))) (Finset.mem_insert_self _ _)
  have hs01 : ∀ c ∈ insert (0 : ℝ) (insert 1 (Finset.univ.image fun j => (w j : ℝ))), 0 ≤ c ∧ c ≤ 1 := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hc
    rcases hc with rfl | rfl | ⟨j, rfl⟩
    · norm_num
    · norm_num
    · exact ⟨by exact_mod_cast (hl.1 j).1.le, by exact_mod_cast (hl.1 j).2⟩
  have hD := I.den_pos (I.inv (Localization.AtPrime q))
  have hDw : ∀ j, ∃ n : ℕ, ((I.den (I.inv (Localization.AtPrime q)) : ℕ) : ℝ) * (w j : ℝ) = n := by
    intro j
    obtain ⟨zz, hzz⟩ := I.den_spec _ hE m₀ e₀ f₀ x Y u w hl j
    have hzz0 : 0 ≤ zz := by
      have h0 : (0 : ℚ) ≤ (I.den (I.inv (Localization.AtPrime q)) : ℚ) * w j :=
        mul_nonneg (Nat.cast_nonneg _) (hl.1 j).1.le
      rw [hzz] at h0
      exact_mod_cast h0
    refine ⟨zz.toNat, ?_⟩
    have h1 : ((I.den (I.inv (Localization.AtPrime q)) : ℚ) * w j : ℚ) = (zz.toNat : ℚ) := by
      rw [hzz]; exact_mod_cast (Int.toNat_of_nonneg hzz0).symm
    exact_mod_cast h1
  refine ⟨e, z, α, fun i => ?_, ?_, ?_, phaseOneGen_ideal_le_M I st io₀ ep₀ hS1 hS5 heft hle q hqS
    x Y u w hl _ hD hDw z α hz hB3⟩
  · obtain ⟨⟨hh, hev⟩, hαs, hlvl⟩ := hz i
    obtain ⟨h0, h1⟩ := hs01 _ hαs
    refine ⟨hh, hev, h0, h1, fun h => ?_, fun h => ?_⟩
    · rcases hlvl with ⟨-, hq⟩ | ⟨hpos, -, -⟩
      · exact hq
      · linarith
    · rcases hlvl with ⟨hle0, -⟩ | ⟨-, -, hC⟩
      · linarith
      · exact hC
  · have hT : Set.range (fun i => algebraMap st.algebra (Localization.AtPrime q) (z i)) ∪
        (fun j => algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)) '' {j | st.tauElem j ∈ q} ⊆
          maximalIdeal (Localization.AtPrime q) := by
      rintro _ (⟨i, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q _).2
          (phaseOneGen_lvlMem_le I st io₀ ep₀ hS1 hS5 heft hle q hqS (hz i).2.2)
      · exact phaseOneGen_tau_mem_maximalIdeal st q j hj
    refine span_eq_maximalIdeal_of_cotClass hT ?_
    rw [eq_top_iff, ← hspan]
    refine Submodule.span_mono ?_
    rintro _ ⟨t, rfl⟩
    cases t with
    | inl i => exact ⟨_, Or.inl ⟨i, rfl⟩, rfl⟩
    | inr j => exact ⟨_, Or.inr ⟨j.1, j.2, rfl⟩, rfl⟩
  · have h1 := finrank_span_eq_card hli
    rw [hspan, finrank_top] at h1
    rw [h1, Fintype.card_sum, Fintype.card_fin, ← Nat.card_eq_fintype_card]
    congr 1

end Setting

end LargeCharacteristic

end

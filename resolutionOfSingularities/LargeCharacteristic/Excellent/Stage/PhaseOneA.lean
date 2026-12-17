import LargeCharacteristic.Stage.PhaseOneA
import LargeCharacteristic.Excellent.Stage.PhaseOneDefs
import LargeCharacteristic.Excellent.Stage.PhaseOneTwist

noncomputable section

universe u

open scoped ENNReal

namespace LargeCharacteristic.Excellent

variable {k : Type u} [Field k] {d : ℕ} (I : ExcStageInvariant k d)
variable {R : Type u} [CommRing R] [Algebra k R] {r : ℕ} (st : AffineStage R r)

theorem phaseOne_isHomogeneous_comap_ideal [Fact (ExcellentFiniteTypeStable k)]
    (q : Ideal st.algebra) [q.IsPrime]
    (hq : IsHomogeneousIdealOf q) (hE : ExcLocal k d (Localization.AtPrime q)) {a : ℝ} (ha : 0 < a)
    (ha' : a ≤ 1) :
    IsHomogeneousIdealOf ((I.ideal (Localization.AtPrime q) a).comap
      (algebraMap st.algebra (Localization.AtPrime q))) := by
  exact phaseOneTwist_isHomogeneous_comap_ideal I st q hq hE ha ha'

theorem phaseOne_isHomogeneous_comap_centre [Fact (ExcellentFiniteTypeStable k)]
    (q : Ideal st.algebra) [q.IsPrime]
    (hq : IsHomogeneousIdealOf q) (hE : ExcLocal k d (Localization.AtPrime q)) :
    IsHomogeneousIdealOf ((I.centre (Localization.AtPrime q)).comap
        (algebraMap st.algebra (Localization.AtPrime q))) ∧
      ((I.centre (Localization.AtPrime q)).comap
        (algebraMap st.algebra (Localization.AtPrime q))).IsPrime := by
  have hP := I.centre_isPrime _ hE
  refine ⟨?_, Ideal.comap_isPrime _ _⟩
  obtain ⟨m, e, f, x, Y, u, w, hlift⟩ := I.lift _ hE
  rw [phaseOneA_centre_eq_radical hlift hP, Ideal.comap_radical]
  exact phaseOneA_isHomogeneous_radical st.algebra_isGraded
    (phaseOne_isHomogeneous_comap_ideal I st q hq hE one_pos le_rfl)

theorem phaseOne_tau_mem_ideal_iff [Fact (ExcellentFiniteTypeStable k)]
    [IsNoetherianRing R] (hS1 : st.S1) (hS5 : st.S5)
    (q : Ideal st.algebra) [q.IsPrime] (hq : st.IsPoint q)
    (hE : ExcLocal k d (Localization.AtPrime q)) (j : Fin r) (hj : st.tauElem j ∈ q) {a : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) :
    algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) ∈
        I.ideal (Localization.AtPrime q) a ↔
      algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) ∈
        I.ideal (Localization.AtPrime q) a ⊔ IsLocalRing.maximalIdeal (Localization.AtPrime q) ^ 2 := by
  classical
  have hS := st.algebra_isGraded
  refine ⟨fun h => Ideal.mem_sup_left h, fun h => ?_⟩
  have := hE.isDomain
  have hAh := phaseOne_isHomogeneous_comap_ideal I st q hq.2.1 hE ha ha'
  have hAmap : ((I.ideal (Localization.AtPrime q) a).comap
      (algebraMap st.algebra (Localization.AtPrime q))).map
      (algebraMap st.algebra (Localization.AtPrime q)) = I.ideal (Localization.AtPrime q) a :=
    IsLocalization.map_under q.primeCompl _ _
  by_cases hall : ∀ g ∈ (I.ideal (Localization.AtPrime q) a).comap
      (algebraMap st.algebra (Localization.AtPrime q)), (g : Laurent R r).IsHomogeneous → g ∈ q
  swap
  · simp only [not_forall, exists_prop] at hall
    obtain ⟨g, hgA, -, hgq⟩ := hall
    have hu : IsUnit (algebraMap st.algebra (Localization.AtPrime q) g) :=
      IsLocalization.map_units (Localization.AtPrime q) (⟨g, hgq⟩ : q.primeCompl)
    rw [Ideal.eq_top_of_isUnit_mem _ (show algebraMap st.algebra (Localization.AtPrime q) g ∈
      I.ideal (Localization.AtPrime q) a from hgA) hu]
    trivial
  let Godd : Set (Localization.AtPrime q) := algebraMap st.algebra (Localization.AtPrime q) ''
    {g | g ∈ (I.ideal (Localization.AtPrime q) a).comap (algebraMap st.algebra (Localization.AtPrime q)) ∧
      ∃ l, (g : Laurent R r).IsHomogeneousOfDegree l ∧ Odd (l j)}
  let Geven : Set (Localization.AtPrime q) := algebraMap st.algebra (Localization.AtPrime q) ''
    {g | g ∈ (I.ideal (Localization.AtPrime q) a).comap (algebraMap st.algebra (Localization.AtPrime q)) ∧
      ∃ l, (g : Laurent R r).IsHomogeneousOfDegree l ∧ Even (l j)}
  have hAspan : I.ideal (Localization.AtPrime q) a = Ideal.span Godd ⊔ Ideal.span Geven := by
    rw [← Ideal.span_union]
    apply le_antisymm
    · rw [← hAmap, Ideal.map_le_iff_le_comap]
      intro x hx
      refine phaseOneA_mem_of_comp_mem hS _ x fun l => ?_
      apply Ideal.subset_span
      rcases Int.even_or_odd (l j) with he | ho
      · exact Or.inr ⟨_, ⟨phaseOneA_comp_mem hS hAh hx l, l,
          phaseOneA_component_isHomogeneousOfDegree _ _, he⟩, rfl⟩
      · exact Or.inl ⟨_, ⟨phaseOneA_comp_mem hS hAh hx l, l,
          phaseOneA_component_isHomogeneousOfDegree _ _, ho⟩, rfl⟩
    · rw [Ideal.span_le]
      rintro _ (⟨g, ⟨hA, -⟩, rfl⟩ | ⟨g, ⟨hA, -⟩, rfl⟩) <;> exact hA
  have hGoddA : Ideal.span Godd ≤ I.ideal (Localization.AtPrime q) a := by
    rw [hAspan]
    exact le_sup_left
  have hGoddT : Ideal.span Godd ≤
      Ideal.span {algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)} := by
    rw [Ideal.span_le]
    rintro _ ⟨g, ⟨-, l, hl, ho⟩, rfl⟩
    exact hS5 q hq j hj l g hl ho
  rw [hAspan] at h
  obtain ⟨y, hy, μ, hμ, hyμ⟩ := Submodule.mem_sup.1 h
  obtain ⟨yo, hyo, ye, hye, rfl⟩ := Submodule.mem_sup.1 hy
  let c1 : (Fin r → ℤ) ⧸ phaseOneA_evenAt j := QuotientAddGroup.mk (Pi.single j 1)
  let c0 : (Fin r → ℤ) ⧸ phaseOneA_evenAt j := QuotientAddGroup.mk 0
  have hc10 : c1 ≠ c0 := phaseOneA_single_ne_zero j
  have hL : degreeGroup q ≤ phaseOneA_evenAt j := fun l hl =>
    phaseOne_degreeGroup_even st hS5 q hq j hj l hl
  let yf : (Fin r → ℤ) ⧸ phaseOneA_evenAt j → Localization.AtPrime q := fun c =>
    if c = c1 then yo - algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) else ye
  have hV : ∀ (g : st.algebra) (l : Fin r → ℤ), g ∈ q → (g : Laurent R r).IsHomogeneousOfDegree l →
      algebraMap st.algebra (Localization.AtPrime q) g ∈ Ideal.span {a | ∃ h : st.algebra, h ∈ q ∧
        ∃ l', (h : Laurent R r).IsHomogeneousOfDegree l' ∧
          (QuotientAddGroup.mk l' : (Fin r → ℤ) ⧸ phaseOneA_evenAt j) = QuotientAddGroup.mk l ∧
          algebraMap st.algebra (Localization.AtPrime q) h = a} := fun g l hg hl =>
    Ideal.subset_span ⟨g, hg, l, hl, rfl, rfl⟩
  have hyF : ∀ c ∈ ({c1, c0} : Finset _), yf c ∈ Ideal.span {a | ∃ h : st.algebra, h ∈ q ∧
      ∃ l, (h : Laurent R r).IsHomogeneousOfDegree l ∧
        (QuotientAddGroup.mk l : (Fin r → ℤ) ⧸ phaseOneA_evenAt j) = c ∧
        algebraMap st.algebra (Localization.AtPrime q) h = a} := by
    intro c hc
    rcases Finset.mem_insert.1 hc with rfl | hc
    · simp only [yf, if_pos rfl]
      refine Ideal.sub_mem _ ?_ ?_
      · refine (Ideal.span_le.2 ?_) hyo
        rintro _ ⟨g, ⟨hgA, l, hl, ho⟩, rfl⟩
        have := hV g l (hall g hgA ⟨l, hl⟩) hl
        rwa [phaseOneA_mk_eq_single j l ho] at this
      · exact hV _ _ hj (phaseOneA_tau_isHomogeneousOfDegree j)
    · rw [Finset.mem_singleton.1 hc]
      simp only [yf, if_neg hc10.symm]
      refine (Ideal.span_le.2 ?_) hye
      rintro _ ⟨g, ⟨hgA, l, hl, he⟩, rfl⟩
      have := hV g l (hall g hgA ⟨l, hl⟩) hl
      rwa [phaseOneA_mk_eq_zero j l he] at this
  have hsum : ∑ c ∈ ({c1, c0} : Finset _), yf c ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime q) ^ 2 := by
    rw [Finset.sum_pair hc10]
    simp only [yf, if_pos rfl, if_neg hc10.symm]
    have : yo - algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) + ye = -μ := by
      rw [← hyμ]
      ring
    rw [this]
    exact (Ideal.neg_mem_iff _).2 hμ
  have hodd := mem_maximalIdeal_sq_of_sum_mem hS q hq.2.1 (phaseOneA_evenAt j) hL _ yf hyF hsum c1
    (Finset.mem_insert_self _ _)
  simp only [yf, if_pos rfl] at hodd
  obtain ⟨β, hβ⟩ := Ideal.mem_span_singleton'.1 (hGoddT hyo)
  by_cases hβm : β ∈ IsLocalRing.maximalIdeal (Localization.AtPrime q)
  · exfalso
    have hu : IsUnit (β - 1) := by
      rw [← IsLocalRing.notMem_maximalIdeal]
      intro h1
      apply (IsLocalRing.maximalIdeal.isMaximal (Localization.AtPrime q)).ne_top
      rw [Ideal.eq_top_iff_one]
      simpa using Ideal.sub_mem _ hβm h1
    apply phaseOne_tau_notMem_sq st hS1 hS5 q hq j hj
    have e1 : algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) =
        ↑hu.unit⁻¹ * ((β - 1) * algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)) := by
      rw [← mul_assoc, IsUnit.val_inv_mul, one_mul]
    rw [e1]
    refine Ideal.mul_mem_left _ _ ?_
    rw [sub_mul, one_mul, hβ]
    exact hodd
  · have hu : IsUnit β := IsLocalRing.notMem_maximalIdeal.1 hβm
    have e1 : algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) = ↑hu.unit⁻¹ * yo := by
      rw [← hβ, ← mul_assoc, IsUnit.val_inv_mul, one_mul]
    rw [e1]
    exact Ideal.mul_mem_left _ _ (hGoddA hyo)

theorem phaseOne_epAt_spec [Fact (ExcellentFiniteTypeStable k)]
    [IsNoetherianRing R] (hS1 : st.S1) (hS5 : st.S5)
    (q : Ideal st.algebra) [hqp : q.IsPrime] (hq : st.IsPoint q)
    (hE : ExcLocal k d (Localization.AtPrime q)) {m e f : ℕ} (x : Fin m → Localization.AtPrime q)
    (Y : Fin e → Localization.AtPrime q) (u : Fin f → Localization.AtPrime q) (w : Fin e → ℚ)
    (hlift : IsInvariantLift (I.mu (Localization.AtPrime q)) (I.ideal (Localization.AtPrime q))
      (I.centre (Localization.AtPrime q)) x Y u w) (j : Fin r) :
    (AffineStage.epAt I st q hqp j = 0 ∨ AffineStage.epAt I st q hqp j = 1 ∨ ∃ i, AffineStage.epAt I st q hqp j = w i) ∧
      (0 < AffineStage.epAt I st q hqp j → algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) ∈
        I.ideal (Localization.AtPrime q) (AffineStage.epAt I st q hqp j)) ∧
      (st.tauElem j ∉ q → AffineStage.epAt I st q hqp j = 0) := by
  classical
  let Sset : Set ℝ := {a : ℝ | 0 < a ∧ a ≤ 1 ∧
    algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) ∈ I.ideal (Localization.AtPrime q) a}
  have hep : AffineStage.epAt I st q hqp j = sSup Sset := rfl
  have hempty : st.tauElem j ∉ q → Sset = ∅ := by
    intro hjq
    refine Set.eq_empty_iff_forall_notMem.2 fun a ha => ?_
    obtain ⟨ha0, ha1, hmem⟩ := ha
    have hu : IsUnit (algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)) :=
      IsLocalization.map_units (Localization.AtPrime q) (⟨st.tauElem j, hjq⟩ : q.primeCompl)
    have htop := Ideal.eq_top_of_isUnit_mem _ hmem hu
    have hle := phaseOneA_lift_ideal_le hlift ha0 ha1
    rw [htop] at hle
    exact (IsLocalRing.maximalIdeal.isMaximal (Localization.AtPrime q)).ne_top (top_le_iff.1 hle)
  by_cases hne : Sset.Nonempty
  · have hjq : st.tauElem j ∈ q := by
      by_contra h
      rw [hempty h] at hne
      exact Set.not_nonempty_empty hne
    have hchar : ∀ a : ℝ, 0 < a → a ≤ 1 →
        (algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) ∈
            I.ideal (Localization.AtPrime q) a ↔
          algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) ∈
            Ideal.span (Set.range x) ⊔ Ideal.span (Y '' {i | a ≤ (w i : ℝ)}) ⊔
              IsLocalRing.maximalIdeal (Localization.AtPrime q) ^ 2) := by
      intro a ha ha'
      rw [phaseOne_tau_mem_ideal_iff I st hS1 hS5 q hq hE j hjq ha ha',
        phaseOneA_lift_sup_sq hlift ha ha']
    let C : Finset ℝ := insert 1 (Finset.univ.image fun i => (w i : ℝ))
    have hCpos : ∀ c ∈ C, 0 < c ∧ c ≤ 1 := by
      intro c hc
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact ⟨one_pos, le_rfl⟩
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
        exact ⟨Rat.cast_pos.2 (hlift.1 i).1, by exact_mod_cast (hlift.1 i).2⟩
    have hround : ∀ a ∈ Sset, ∃ c ∈ C, a ≤ c ∧ c ∈ Sset := by
      rintro a ⟨ha, ha', hmem⟩
      have hne' : (C.filter (a ≤ ·)).Nonempty :=
        ⟨1, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, ha'⟩⟩
      obtain ⟨hcC, hac⟩ := Finset.mem_filter.1 (Finset.min'_mem _ hne')
      refine ⟨_, hcC, hac, (hCpos _ hcC).1, (hCpos _ hcC).2, ?_⟩
      have hsets : {i | (C.filter (a ≤ ·)).min' hne' ≤ (w i : ℝ)} = {i | a ≤ (w i : ℝ)} := by
        ext i
        constructor
        · exact fun h => hac.trans h
        · intro h
          have h' : a ≤ (w i : ℝ) := h
          exact Finset.min'_le _ _ (Finset.mem_filter.2
            ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun i => (w i : ℝ))
              (Finset.mem_univ i)), h'⟩)
      rw [hchar _ (hCpos _ hcC).1 (hCpos _ hcC).2, hsets, ← hchar a ha ha']
      exact hmem
    obtain ⟨a₀, ha₀⟩ := hne
    obtain ⟨c₀, hc₀C, -, hc₀S⟩ := hround a₀ ha₀
    have hC'ne : (C.filter (· ∈ Sset)).Nonempty := ⟨c₀, Finset.mem_filter.2 ⟨hc₀C, hc₀S⟩⟩
    obtain ⟨hMC, hMS⟩ := Finset.mem_filter.1 (Finset.max'_mem _ hC'ne)
    have hgr : IsGreatest Sset ((C.filter (· ∈ Sset)).max' hC'ne) := by
      refine ⟨hMS, fun a ha => ?_⟩
      obtain ⟨c, hcC, hac, hcS⟩ := hround a ha
      exact hac.trans (Finset.le_max' _ _ (Finset.mem_filter.2 ⟨hcC, hcS⟩))
    have hepM : AffineStage.epAt I st q hqp j = (C.filter (· ∈ Sset)).max' hC'ne := by
      rw [hep]
      exact hgr.csSup_eq
    refine ⟨?_, fun _ => ?_, fun h => absurd hjq h⟩
    · right
      rw [hepM]
      rcases Finset.mem_insert.1 hMC with h1 | h1
      · exact Or.inl h1
      · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h1
        exact Or.inr ⟨i, hi.symm⟩
    · rw [hepM]
      exact hMS.2.2
  · have hS0 : Sset = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
    have hep0 : AffineStage.epAt I st q hqp j = 0 := by rw [hep, hS0, Real.sSup_empty]
    exact ⟨Or.inl hep0, fun h => absurd (hep0 ▸ h) (lt_irrefl 0), fun _ => hep0⟩

theorem phaseOne_epAt_den [Fact (ExcellentFiniteTypeStable k)]
    [IsNoetherianRing R] (hS1 : st.S1) (hS5 : st.S5)
    (q : Ideal st.algebra) [hqp : q.IsPrime] (hq : st.IsPoint q)
    (hE : ExcLocal k d (Localization.AtPrime q)) (j : Fin r) :
    ∃ m : ℕ, m ≤ I.den (I.inv (Localization.AtPrime q)) ∧
      AffineStage.epAt I st q hqp j = m / I.den (I.inv (Localization.AtPrime q)) := by
  obtain ⟨m, e, f, x, Y, u, w, hlift⟩ := I.lift _ hE
  have hden := I.den_spec _ hE m e f x Y u w hlift
  have hpos := I.den_pos (I.inv (Localization.AtPrime q))
  have hD : (0 : ℝ) < I.den (I.inv (Localization.AtPrime q)) := by exact_mod_cast hpos
  rcases (phaseOne_epAt_spec I st hS1 hS5 q hq hE x Y u w hlift j).1 with h0 | h1 | ⟨i, hi⟩
  · exact ⟨0, Nat.zero_le _, by rw [h0]; simp⟩
  · exact ⟨_, le_rfl, by rw [h1, div_self hD.ne']⟩
  · obtain ⟨z, hz⟩ := hden i
    have hw := hlift.1 i
    have hDq : (0 : ℚ) < I.den (I.inv (Localization.AtPrime q)) := by exact_mod_cast hpos
    have hzpos : 0 ≤ z := by
      have : (0 : ℚ) ≤ (I.den (I.inv (Localization.AtPrime q)) : ℚ) * w i :=
        mul_nonneg hDq.le hw.1.le
      rw [hz] at this
      exact_mod_cast this
    have hzle : z ≤ I.den (I.inv (Localization.AtPrime q)) := by
      have : (I.den (I.inv (Localization.AtPrime q)) : ℚ) * w i ≤ I.den (I.inv (Localization.AtPrime q)) :=
        mul_le_of_le_one_right hDq.le hw.2
      rw [hz] at this
      exact_mod_cast this
    refine ⟨z.toNat, by omega, ?_⟩
    rw [hi]
    have hcast : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hzpos
    rw [hcast, eq_div_iff hD.ne']
    have := congrArg (fun t : ℚ => (t : ℝ)) hz
    push_cast at this
    linarith

theorem phaseOneA_mem_map_of_primary {O : Type u} [CommRing O] [Algebra k O] (hO : ExcLocal k d O)
    (y : Ideal O) [y.IsPrime] (hP : I.centre O ≤ y) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (x : O) :
    algebraMap O (Localization.AtPrime y) x ∈ (I.ideal O a).map (algebraMap O (Localization.AtPrime y)) ↔
      x ∈ I.ideal O a := by
  constructor
  · intro hx
    obtain ⟨⟨⟨b, hb⟩, ⟨s, hs⟩⟩, he⟩ := (IsLocalization.mem_map_algebraMap_iff y.primeCompl _).1 hx
    simp only at he
    rw [← map_mul] at he
    obtain ⟨⟨c, hc⟩, hce⟩ := (IsLocalization.eq_iff_exists y.primeCompl _).1 he
    simp only at hce
    have hcs : c * s ∉ I.centre O := fun h =>
      (Ideal.IsPrime.mem_or_mem inferInstance (hP h)).elim (fun h' => hc h') (fun h' => hs h')
    refine I.ideal_primary O hO a ha ha' (c * s) x hcs ?_
    rw [show c * s * x = c * (x * s) by ring, hce]
    exact Ideal.mul_mem_left _ _ hb
  · exact fun hx => Ideal.mem_map_of_mem _ hx

theorem phaseOne_epAt_eq_of_centre_le [IsNoetherianRing R] (hS1 : st.S1) (hS5 : st.S5)
    (y q : Ideal st.algebra) [hyp : y.IsPrime] [hqp : q.IsPrime] (hy : st.IsPoint y)
    (hq : st.IsPoint q) (hyq : y ≤ q) (hEy : ExcLocal k d (Localization.AtPrime y))
    (hEq : ExcLocal k d (Localization.AtPrime q))
    (hP : I.centre (Localization.AtPrime q) ≤ y.map (algebraMap st.algebra (Localization.AtPrime q))) :
    AffineStage.ioAt I st y hyp = AffineStage.ioAt I st q hqp ∧ AffineStage.epAt I st y hyp = AffineStage.epAt I st q hqp := by
  classical
  have hdisj : Disjoint (q.primeCompl : Set st.algebra) y :=
    Set.disjoint_left.2 fun x hx hxy => hx (hyq hxy)
  have hy'p : (y.map (algebraMap st.algebra (Localization.AtPrime q))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint q.primeCompl _ y hyp hdisj
  have hcomap : (y.map (algebraMap st.algebra (Localization.AtPrime q))).comap
      (algebraMap st.algebra (Localization.AtPrime q)) = y :=
    IsLocalization.under_map_of_isPrime_disjoint q.primeCompl _ hyp hdisj
  have hloc : IsLocalization y.primeCompl
      (Localization.AtPrime (y.map (algebraMap st.algebra (Localization.AtPrime q)))) := by
    have h0 := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization q.primeCompl
      (Localization.AtPrime (y.map (algebraMap st.algebra (Localization.AtPrime q))))
      (y.map (algebraMap st.algebra (Localization.AtPrime q)))
    have hM : ((y.map (algebraMap st.algebra (Localization.AtPrime q))).comap
        (algebraMap st.algebra (Localization.AtPrime q))).primeCompl = y.primeCompl := by
      ext x
      simp only [Ideal.mem_primeCompl_iff, hcomap]
    exact hM ▸ h0
  let φ₀ : Localization.AtPrime y ≃ₐ[st.algebra]
      Localization.AtPrime (y.map (algebraMap st.algebra (Localization.AtPrime q))) :=
    IsLocalization.algEquiv y.primeCompl _ _
  let φ := φ₀.restrictScalars k
  obtain ⟨hmu, hinv, hid, -⟩ := I.map_algEquiv _ _ φ hEy
  obtain ⟨-, hio, hmap⟩ := I.delta _ hEq (y.map (algebraMap st.algebra (Localization.AtPrime q)))
  refine ⟨?_, ?_⟩
  · have h1 := hio.2 hP
    show ioValue (I.mu (Localization.AtPrime y)) (I.inv (Localization.AtPrime y)) =
      ioValue (I.mu (Localization.AtPrime q)) (I.inv (Localization.AtPrime q))
    rw [← hmu, ← hinv]
    exact h1
  · funext j
    have key : ∀ a : ℝ, 0 < a → a ≤ 1 →
        (algebraMap st.algebra (Localization.AtPrime y) (st.tauElem j) ∈
            I.ideal (Localization.AtPrime y) a ↔
          algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) ∈
            I.ideal (Localization.AtPrime q) a) := by
      intro a ha ha'
      have e1 := phaseOneA_mem_map_of_primary I hEq
        (y.map (algebraMap st.algebra (Localization.AtPrime q))) hP ha ha'
        (algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j))
      rw [← hmap hP a ha ha', hid a ha ha'] at e1
      rw [← e1]
      have e2 : algebraMap (Localization.AtPrime q)
          (Localization.AtPrime (y.map (algebraMap st.algebra (Localization.AtPrime q))))
          (algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)) =
          φ (algebraMap st.algebra (Localization.AtPrime y) (st.tauElem j)) := by
        exact (φ₀.commutes _).symm
      rw [e2]
      constructor
      · exact fun h => Ideal.mem_map_of_mem _ h
      · intro h
        obtain ⟨x, hx, hxe⟩ := (Ideal.mem_map_of_equiv φ _).1 h
        rwa [φ.injective hxe] at hx
    simp only [AffineStage.epAt]
    congr 1
    ext a
    simp only [Set.mem_ofPred_eq]
    exact and_congr_right fun ha => and_congr_right fun ha' => key a ha ha'

theorem phaseOne_ioAt_finite [Fact (IsExcellentRing R)] [Fact (ExcellentFiniteTypeStable k)]
    (hS1 : st.S1) (hS2 : st.S2)
    (hEFT : ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q →
      ExcLocal k d (Localization.AtPrime q))
    (aa : Ideal st.algebra) (haa : IsHomogeneousIdealOf aa) (hrad : aa.IsRadical) :
    {v | ∃ (q : Ideal st.algebra) (hq : q.IsPrime), st.IsPoint q ∧ aa ≤ q ∧ AffineStage.ioAt I st q hq = v}.Finite := by
  classical
  have hS := st.algebra_isGraded
  have hexc : IsExcellentRing st.algebra := by
    have : Algebra.FiniteType R st.algebra := (Subalgebra.fg_iff_finiteType _).1 hS1
    exact (Fact.out : ExcellentFiniteTypeStable k) R st.algebra Fact.out
  have : IsNoetherianRing st.algebra := hexc.1
  clear hrad
  induction aa using WellFoundedGT.induction with
  | _ aa IH =>
  have key : ∀ n ∈ aa.minimalPrimes,
      {v | ∃ (q : Ideal st.algebra) (hq : q.IsPrime), st.IsPoint q ∧ n ≤ q ∧ AffineStage.ioAt I st q hq = v}.Finite := by
    intro n hn
    have hnp : n.IsPrime := hn.1.1
    have hcore := homogeneousCore_isPrime hS n
    have hle : aa ≤ homogeneousCore n := by
      intro x hx
      refine phaseOneA_mem_of_comp_mem hS _ x fun l => Ideal.subset_span ⟨hn.1.2 (phaseOneA_comp_mem hS haa hx l), l, ?_⟩
      exact phaseOneA_component_isHomogeneousOfDegree _ _
    have hneq : homogeneousCore n = n :=
      le_antisymm (homogeneousCore_le n) (hn.2 ⟨hcore.1, hle⟩ (homogeneousCore_le n))
    have hnh : IsHomogeneousIdealOf n := hneq ▸ hcore.2.1
    by_cases hgood : IsGoodPrime st.lam n
    · have hnpt : st.IsPoint n := ⟨hnp, hnh, hgood⟩
      obtain ⟨g, hgn, hg⟩ := I.gen st.algebra hexc n (hEFT n hnpt)
      obtain ⟨l, hl⟩ := phaseOneA_exists_comp_notMem hS n g hgn
      set gl := phaseOneA_comp hS g l
      have hbb : IsHomogeneousIdealOf (n ⊔ Ideal.span {gl}) := by
        refine phaseOneA_isHomogeneous_sup hS hnh (phaseOneA_isHomogeneous_span hS _ ?_)
        rintro _ rfl
        exact ⟨l, phaseOneA_component_isHomogeneousOfDegree _ _⟩
      have hlt : aa < n ⊔ Ideal.span {gl} := by
        refine lt_of_le_of_ne (hn.1.2.trans le_sup_left) fun h => hl ?_
        have : gl ∈ n ⊔ Ideal.span {gl} := Ideal.mem_sup_right (Ideal.subset_span rfl)
        rw [← h] at this
        exact hn.1.2 this
      refine ((IH _ hlt hbb).union (Set.finite_singleton (AffineStage.ioAt I st n hnp))).subset ?_
      rintro v ⟨q, hq, hqpt, hnq, rfl⟩
      by_cases hglq : gl ∈ q
      · left
        exact ⟨q, hq, hqpt, sup_le hnq ((Ideal.span_singleton_le_iff_mem _).2 hglq), rfl⟩
      · right
        have hgq : g ∉ q := fun h => hglq (phaseOneA_comp_mem hS hqpt.2.1 h l)
        exact hg q hnq hgq (hEFT q hqpt)
    · have : {v | ∃ (q : Ideal st.algebra) (hq : q.IsPrime), st.IsPoint q ∧ n ≤ q ∧
          AffineStage.ioAt I st q hq = v} = ∅ := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨q, hq, hqpt, hnq, -⟩
        exact hgood (degreeSet_antitone hnq hqpt.2.2)
      rw [this]
      exact Set.finite_empty
  refine (Set.Finite.biUnion (Ideal.finite_minimalPrimes_of_isNoetherianRing _ aa) key).subset ?_
  rintro v ⟨q, hq, hqpt, haq, rfl⟩
  obtain ⟨n, hn, hnq⟩ := Ideal.exists_minimalPrimes_le haq
  exact Set.mem_biUnion hn ⟨q, hq, hqpt, hnq, rfl⟩

end LargeCharacteristic.Excellent

end

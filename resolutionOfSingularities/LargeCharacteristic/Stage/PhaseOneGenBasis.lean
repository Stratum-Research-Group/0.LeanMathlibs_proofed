import LargeCharacteristic.Stage.PhaseOneCentreIdeals
import LargeCharacteristic.Stage.CotangentClasses
import LargeCharacteristic.Stage.PhaseOneEnd

noncomputable section

universe u

open scoped ENNReal
open IsLocalRing

namespace LargeCharacteristic

variable {k : Type u} [Field k] {d : ℕ} (I : StageInvariant k d)
variable {R : Type u} [CommRing R] [Algebra k R] {r : ℕ} (st : AffineStage R r)

theorem phaseOneGen_ideal_antitone (O : Type u) [CommRing O] [Algebra k O] (hE : EFTLocal k d O)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) : I.ideal O b ≤ I.ideal O a := by
  let _ := hE.isLocalRing
  obtain ⟨m, e, f, x, Y, u, w, hl⟩ := I.lift O hE
  rw [hl.2.2.2.2.1 b (ha.trans_le hab) hb, hl.2.2.2.2.1 a ha (hab.trans hb)]
  refine sup_le_sup_left (Ideal.span_mono ?_) _
  rintro g ⟨β, hβ, rfl⟩
  exact ⟨β, hab.trans hβ, rfl⟩

theorem phaseOneGen_le_epAt (q : Ideal st.algebra) [hq : q.IsPrime] (j : Fin r) {c : ℝ} (hc : 0 < c)
    (hc1 : c ≤ 1)
    (h : algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) ∈
      I.ideal (Localization.AtPrime q) c) : c ≤ st.epAt I q hq j :=
  le_csSup ⟨1, fun _ ha => ha.2.1⟩ ⟨hc, hc1, h⟩

theorem phaseOneGen_epAt_nonneg (q : Ideal st.algebra) [hq : q.IsPrime] (j : Fin r) :
    0 ≤ st.epAt I q hq j :=
  Real.sSup_nonneg fun _ ha => ha.1.le

variable (io₀ : Lex (ℕᵒᵈ × ℝ≥0∞)) (ep₀ : Fin r → ℝ)

def phaseOneGen_lvlMem (q : Ideal st.algebra) (c : ℝ) (z : st.algebra) : Prop :=
  (c ≤ 0 ∧ z ∈ q) ∨ (0 < c ∧ c ≤ 1 ∧ z ∈ st.phaseOneCentreIdeal I io₀ ep₀ c)

def phaseOneGen_even (q : Ideal st.algebra) (z : st.algebra) : Prop :=
  (z : Laurent R r).IsHomogeneous ∧
    ∀ l, (z : Laurent R r).IsHomogeneousOfDegree l → ∀ j, st.tauElem j ∈ q → Even (l j)

def phaseOneGen_G (q : Ideal st.algebra) [q.IsPrime] (c : ℝ) :
    Set (CotangentSpace (Localization.AtPrime q)) :=
  {v | ∃ z, phaseOneGen_even st q z ∧ phaseOneGen_lvlMem I st io₀ ep₀ q c z ∧
    v = cotClass (algebraMap st.algebra (Localization.AtPrime q) z)}

def phaseOneGen_T (q : Ideal st.algebra) [q.IsPrime] (c : ℝ) :
    Set (CotangentSpace (Localization.AtPrime q)) :=
  {v | ∃ j, st.tauElem j ∈ q ∧ c ≤ ep₀ j ∧
    v = cotClass (algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j))}

theorem phaseOneGen_tau_mem_maximalIdeal (q : Ideal st.algebra) [q.IsPrime] (j : Fin r)
    (hj : st.tauElem j ∈ q) :
    algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) ∈ maximalIdeal (Localization.AtPrime q) :=
  (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q _).2 hj

open Classical in

theorem phaseOneGen_parity (hS5 : st.S5) (q : Ideal st.algebra) [q.IsPrime] (hq : st.IsPoint q)
    {e : ℕ} (z : Fin e → st.algebra) (hz : ∀ i, phaseOneGen_even st q (z i) ∧ z i ∈ q)
    (c : Fin e → Localization.AtPrime q) (dd : {j // st.tauElem j ∈ q} → Localization.AtPrime q)
    (h : ∑ i, c i * algebraMap st.algebra (Localization.AtPrime q) (z i) +
      ∑ j, dd j * algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j.1) ∈
        maximalIdeal (Localization.AtPrime q) ^ 2) :
    ∑ i, c i * algebraMap st.algebra (Localization.AtPrime q) (z i) ∈
        maximalIdeal (Localization.AtPrime q) ^ 2 ∧
      ∀ j, dd j * algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j.1) ∈
        maximalIdeal (Localization.AtPrime q) ^ 2 := by
  classical
  set L := phaseOneEnd_evenGroup st q
  have hL : degreeGroup q ≤ L := fun l hl j hj => phaseOne_degreeGroup_even st hS5 q hq j hj l hl
  let cls : {j // st.tauElem j ∈ q} → (Fin r → ℤ) ⧸ L := fun j => QuotientAddGroup.mk (Pi.single j.1 1)
  have hcls0 : ∀ j, cls j ≠ 0 := by
    intro j hj
    have h1 : Pi.single j.1 (1 : ℤ) ∈ L := (QuotientAddGroup.eq_zero_iff _).1 hj
    have := h1 j.1 j.2
    simp at this
  have hclsinj : ∀ j j', cls j = cls j' → j = j' := by
    intro j j' hjj
    by_contra hne
    have hne' : j.1 ≠ j'.1 := fun h => hne (Subtype.ext h)
    have hmem : Pi.single j.1 (1 : ℤ) - Pi.single j'.1 1 ∈ L := by
      have := (QuotientAddGroup.eq (s := L)).1 hjj.symm
      simpa [sub_eq_neg_add] using this
    have := hmem j.1 j.2
    simp [hne'] at this
  set A := ∑ i, c i * algebraMap st.algebra (Localization.AtPrime q) (z i) with hA
  let F : Finset ((Fin r → ℤ) ⧸ L) := insert 0 (Finset.univ.image cls)
  let y : (Fin r → ℤ) ⧸ L → Localization.AtPrime q := fun cc => (if cc = 0 then A else 0) +
    ∑ j ∈ Finset.univ.filter (fun j => cls j = cc),
      dd j * algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j.1)
  have hsum : ∑ cc ∈ F, y cc = A + ∑ j, dd j * algebraMap st.algebra (Localization.AtPrime q)
      (st.tauElem j.1) := by
    simp only [y]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' F 0 (fun _ => A), if_pos (Finset.mem_insert_self _ _)]
    congr 1
    exact Finset.sum_fiberwise_of_maps_to
      (fun j _ => Finset.mem_insert_of_mem (Finset.mem_image_of_mem cls (Finset.mem_univ j))) _
  have hy : ∀ cc ∈ F, y cc ∈ Ideal.span {a | ∃ h : st.algebra, h ∈ q ∧ ∃ l,
      (h : Laurent R r).IsHomogeneousOfDegree l ∧
        (QuotientAddGroup.mk l : (Fin r → ℤ) ⧸ L) = cc ∧
          algebraMap st.algebra (Localization.AtPrime q) h = a} := by
    intro cc _
    refine add_mem ?_ (Ideal.sum_mem _ fun j hj => Ideal.mul_mem_left _ _ (Ideal.subset_span
      ⟨st.tauElem j.1, j.2, Pi.single j.1 1, Laurent.monomial_isHomogeneousOfDegree _ _,
        (Finset.mem_filter.1 hj).2, rfl⟩))
    split_ifs with hcc
    · subst hcc
      refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
      obtain ⟨⟨l, hl⟩, hev⟩ := (hz i).1
      exact ⟨z i, (hz i).2, l, hl, (QuotientAddGroup.eq_zero_iff l).2 fun j hj => hev l hl j hj, rfl⟩
    · exact zero_mem _
  have hall := mem_maximalIdeal_sq_of_sum_mem st.algebra_isGraded q hq.2.1 L hL F y hy
    (by rw [hsum]; exact h)
  refine ⟨?_, fun j => ?_⟩
  · have h0 := hall 0 (Finset.mem_insert_self _ _)
    have hy0 : y 0 = A := by
      have : Finset.univ.filter (fun j => cls j = 0) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun j _ => hcls0 j
      simp only [y, this, Finset.sum_empty, add_zero, if_true]
    rwa [hy0] at h0
  · have hj := hall (cls j) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have hyj : y (cls j) = dd j * algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j.1) := by
      have : Finset.univ.filter (fun j' => cls j' = cls j) = {j} := by
        ext j'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨hclsinj j' j, fun h => h ▸ rfl⟩
      simp only [y, if_neg (hcls0 j), this, Finset.sum_singleton, zero_add]
    rwa [hyj] at hj

section Setting

variable [IsNoetherianRing R] [Algebra.FiniteType k R] (hS1 : st.S1) (hS5 : st.S5)
    (heft : ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q → EFTLocal k d (Localization.AtPrime q))
    (hle : ∀ (q : Ideal st.algebra) (hq : q.IsPrime), st.IsPoint q → io₀ ≤ st.ioAt I q hq)

include hS1 hS5 heft hle

theorem phaseOneGen_centreIdeal_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    st.phaseOneCentreIdeal I io₀ ep₀ b ≤ st.phaseOneCentreIdeal I io₀ ep₀ a := by
  intro x hx
  rw [phaseOneSigma_mem_centreIdeal_iff I st io₀ ep₀ hS1 hS5 heft hle] at hx ⊢
  intro n _ hn
  have hnS := (phaseOneSigma_minimalPrimes_sigma I st io₀ ep₀ hS1 hS5 heft hle).1 hn
  exact phaseOneGen_ideal_antitone I _ (heft n hnS.2.1) ha hab hb (hx n hn)

theorem phaseOneGen_alg_mem_ideal (q : Ideal st.algebra) [q.IsPrime]
    (hqS : q ∈ st.phaseOneSigma I io₀ ep₀) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) {x : st.algebra}
    (hx : x ∈ st.phaseOneCentreIdeal I io₀ ep₀ a) :
    algebraMap st.algebra (Localization.AtPrime q) x ∈ I.ideal (Localization.AtPrime q) a := by
  rw [← (phaseOneSigma_map_centreIdeal I st io₀ ep₀ hS1 hS5 heft hle q hqS.2.1 ha ha').1 hqS]
  exact Ideal.mem_map_of_mem _ hx

theorem phaseOneGen_ideal_le_maximalIdeal (q : Ideal st.algebra) [q.IsPrime]
    (hqS : q ∈ st.phaseOneSigma I io₀ ep₀) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    I.ideal (Localization.AtPrime q) a ≤ maximalIdeal (Localization.AtPrime q) := fun _ hy =>
  IsLocalRing.le_maximalIdeal (I.centre_isPrime _ (heft q hqS.2.1)).ne_top
    ((phaseOneSigma_ideal_le_centre I _ (heft q hqS.2.1) ha ha').1 hy)

theorem phaseOneGen_centreIdeal_le (q : Ideal st.algebra) [q.IsPrime]
    (hqS : q ∈ st.phaseOneSigma I io₀ ep₀) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    st.phaseOneCentreIdeal I io₀ ep₀ a ≤ q := by
  intro x hx
  have h3 := phaseOneGen_ideal_le_maximalIdeal I st io₀ ep₀ hS1 hS5 heft hle q hqS ha ha'
    (phaseOneGen_alg_mem_ideal I st io₀ ep₀ hS1 hS5 heft hle q hqS ha ha' hx)
  rwa [IsLocalization.AtPrime.to_map_mem_maximal_iff _ q] at h3

theorem phaseOneGen_lvlMem_le (q : Ideal st.algebra) [q.IsPrime]
    (hqS : q ∈ st.phaseOneSigma I io₀ ep₀) {c : ℝ} {z : st.algebra}
    (hz : phaseOneGen_lvlMem I st io₀ ep₀ q c z) : z ∈ q := by
  rcases hz with ⟨-, h⟩ | ⟨hc, hc1, h⟩
  · exact h
  · exact phaseOneGen_centreIdeal_le I st io₀ ep₀ hS1 hS5 heft hle q hqS hc hc1 h

theorem phaseOneGen_lvlMem_mono (q : Ideal st.algebra) [q.IsPrime]
    (hqS : q ∈ st.phaseOneSigma I io₀ ep₀) {a b : ℝ} (hab : a ≤ b) {z : st.algebra}
    (hz : phaseOneGen_lvlMem I st io₀ ep₀ q b z) (ha1 : a ≤ 1) :
    phaseOneGen_lvlMem I st io₀ ep₀ q a z := by
  by_cases ha : a ≤ 0
  · exact Or.inl ⟨ha, phaseOneGen_lvlMem_le I st io₀ ep₀ hS1 hS5 heft hle q hqS hz⟩
  · push Not at ha
    rcases hz with ⟨hb, -⟩ | ⟨hb, hb1, h⟩
    · exact absurd (hab.trans hb) (not_le.2 ha)
    · exact Or.inr ⟨ha, ha1, phaseOneGen_centreIdeal_antitone I st io₀ ep₀ hS1 hS5 heft hle ha hab hb1 h⟩

theorem phaseOneGen_cot_mem (q : Ideal st.algebra) [q.IsPrime]
    (hqS : q ∈ st.phaseOneSigma I io₀ ep₀) {c : ℝ} (z : st.algebra)
    (hzh : (z : Laurent R r).IsHomogeneous) (hz : phaseOneGen_lvlMem I st io₀ ep₀ q c z) :
    cotClass (algebraMap st.algebra (Localization.AtPrime q) z) ∈
      Submodule.span (ResidueField (Localization.AtPrime q))
        (phaseOneGen_G I st io₀ ep₀ q c ∪ phaseOneGen_T st ep₀ q c) := by
  by_cases hev : ∀ l, (z : Laurent R r).IsHomogeneousOfDegree l → ∀ j, st.tauElem j ∈ q → Even (l j)
  · exact Submodule.subset_span (Or.inl ⟨z, ⟨hzh, hev⟩, hz, rfl⟩)
  · push Not at hev
    obtain ⟨l, hl, j, hj, hodd⟩ := hev
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (hS5 q hqS.2.1 j hj l z hl hodd)
    rw [← hy, cotClass_mul (phaseOneGen_tau_mem_maximalIdeal st q j hj)]
    by_cases hym : y ∈ maximalIdeal (Localization.AtPrime q)
    · rw [(residue_eq_zero_iff y).2 hym, zero_smul]
      exact zero_mem _
    · refine Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨j, hj, ?_, rfl⟩))
      obtain ⟨hqp, hqpt, hqio, hqep⟩ := hqS
      rw [← hqep]
      rcases hz with ⟨hc0, -⟩ | ⟨hc0, hc1, hzC⟩
      · exact hc0.trans (phaseOneGen_epAt_nonneg I st q j)
      · have hu : IsUnit y := (IsLocalRing.mem_maximalIdeal _ |>.not.1 hym) |> not_not.1
        have hzA := phaseOneGen_alg_mem_ideal I st io₀ ep₀ hS1 hS5 heft hle q ⟨hqp, hqpt, hqio, hqep⟩
          hc0 hc1 hzC
        obtain ⟨v, rfl⟩ := hu
        have ht : algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) =
            ↑v⁻¹ * algebraMap st.algebra (Localization.AtPrime q) z := by
          rw [← hy, ← mul_assoc, Units.inv_mul, one_mul]
        exact phaseOneGen_le_epAt I st q j hc0 hc1 (ht ▸ Ideal.mul_mem_left _ _ hzA)

theorem phaseOneGen_cot_mem_of_ideal (q : Ideal st.algebra) [q.IsPrime]
    (hqS : q ∈ st.phaseOneSigma I io₀ ep₀) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (y : Localization.AtPrime q) (hy : y ∈ I.ideal (Localization.AtPrime q) c) :
    cotClass y ∈ Submodule.span (ResidueField (Localization.AtPrime q))
        (phaseOneGen_G I st io₀ ep₀ q c ∪ phaseOneGen_T st ep₀ q c) := by
  let H : Set st.algebra := {x | x ∈ st.phaseOneCentreIdeal I io₀ ep₀ c ∧ (x : Laurent R r).IsHomogeneous}
  have hC : st.phaseOneCentreIdeal I io₀ ep₀ c ≤ Ideal.span H :=
    gradedSub_le_homogeneousCore st.algebra_isGraded _
      (phaseOneSigma_isHomogeneous_centreIdeal I st io₀ ep₀ hS1 hS5 heft hle hc hc1)
  have hA : I.ideal (Localization.AtPrime q) c ≤
      Ideal.span (algebraMap st.algebra (Localization.AtPrime q) '' H) := by
    rw [← (phaseOneSigma_map_centreIdeal I st io₀ ep₀ hS1 hS5 heft hle q hqS.2.1 hc hc1).1 hqS,
      ← Ideal.map_span]
    exact Ideal.map_mono hC
  have hHm : algebraMap st.algebra (Localization.AtPrime q) '' H ⊆ maximalIdeal (Localization.AtPrime q) := by
    rintro _ ⟨z, hz, rfl⟩
    exact phaseOneGen_ideal_le_maximalIdeal I st io₀ ep₀ hS1 hS5 heft hle q hqS hc hc1
      (phaseOneGen_alg_mem_ideal I st io₀ ep₀ hS1 hS5 heft hle q hqS hc hc1 hz.1)
  have hym := phaseOneGen_ideal_le_maximalIdeal I st io₀ ep₀ hS1 hS5 heft hle q hqS hc hc1 hy
  have h1 := (cotClass_mem_span_iff hHm hym).2 (Submodule.mem_sup_left (hA hy))
  refine (Submodule.span_le.2 ?_) h1
  rintro _ ⟨_, ⟨z, ⟨hzC, hzh⟩, rfl⟩, rfl⟩
  exact phaseOneGen_cot_mem I st io₀ ep₀ hS1 hS5 heft hle q hqS z hzh (Or.inr ⟨hc, hc1, hzC⟩)

theorem phaseOneGen_cot_mem_of_max (q : Ideal st.algebra) [q.IsPrime]
    (hqS : q ∈ st.phaseOneSigma I io₀ ep₀) {c : ℝ} (hc : c ≤ 0)
    (y : Localization.AtPrime q) (hy : y ∈ maximalIdeal (Localization.AtPrime q)) :
    cotClass y ∈ Submodule.span (ResidueField (Localization.AtPrime q))
        (phaseOneGen_G I st io₀ ep₀ q c ∪ phaseOneGen_T st ep₀ q c) := by
  let S : Set (Localization.AtPrime q) := {a | ∃ h : st.algebra, h ∈ q ∧ (h : Laurent R r).IsHomogeneous ∧
    algebraMap st.algebra (Localization.AtPrime q) h = a}
  have hS : Ideal.span S = maximalIdeal (Localization.AtPrime q) :=
    span_homogeneous_eq_maximalIdeal st.algebra_isGraded q hqS.2.1.2.1
  have hSm : S ⊆ maximalIdeal (Localization.AtPrime q) := by
    rw [← hS]; exact Ideal.subset_span
  have hy' : y ∈ Ideal.span S := by rw [hS]; exact hy
  have h1 := (cotClass_mem_span_iff hSm hy).2 (Submodule.mem_sup_left hy')
  refine (Submodule.span_le.2 ?_) h1
  rintro _ ⟨_, ⟨z, hzq, hzh, rfl⟩, rfl⟩
  exact phaseOneGen_cot_mem I st io₀ ep₀ hS1 hS5 heft hle q hqS z hzh (Or.inl ⟨hc, hzq⟩)

theorem phaseOneGen_G_antitone (q : Ideal st.algebra) [q.IsPrime]
    (hqS : q ∈ st.phaseOneSigma I io₀ ep₀) (a b : ℝ) (hab : a ≤ b) :
    phaseOneGen_G I st io₀ ep₀ q b ⊆
      Submodule.span (ResidueField (Localization.AtPrime q)) (phaseOneGen_G I st io₀ ep₀ q a) := by
  rintro v ⟨z, hze, hzl, rfl⟩
  by_cases ha1 : a ≤ 1
  · exact Submodule.subset_span
      ⟨z, hze, phaseOneGen_lvlMem_mono I st io₀ ep₀ hS1 hS5 heft hle q hqS hab hzl ha1, rfl⟩
  · exfalso
    rcases hzl with ⟨hb, -⟩ | ⟨-, hb1, -⟩ <;> linarith

open Classical in

theorem phaseOneGen_basis (q : Ideal st.algebra) [q.IsPrime]
    (hqS : q ∈ st.phaseOneSigma I io₀ ep₀) (s : Finset ℝ) (hs0 : 0 ∈ s) :
    ∃ (e : ℕ) (z : Fin e → st.algebra) (α : Fin e → ℝ),
      (∀ i, phaseOneGen_even st q (z i) ∧ α i ∈ s ∧ phaseOneGen_lvlMem I st io₀ ep₀ q (α i) (z i)) ∧
      LinearIndependent (ResidueField (Localization.AtPrime q))
        (Sum.elim (fun i => cotClass (algebraMap st.algebra (Localization.AtPrime q) (z i)))
          (fun j : {j // st.tauElem j ∈ q} =>
            cotClass (algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j.1)))) ∧
      Submodule.span (ResidueField (Localization.AtPrime q)) (Set.range
        (Sum.elim (fun i => cotClass (algebraMap st.algebra (Localization.AtPrime q) (z i)))
          (fun j : {j // st.tauElem j ∈ q} =>
            cotClass (algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j.1))))) = ⊤ ∧
      ∀ c ∈ s, 0 < c → c ≤ 1 → ∀ y ∈ I.ideal (Localization.AtPrime q) c,
        y ∈ Ideal.span ((fun i => algebraMap st.algebra (Localization.AtPrime q) (z i)) '' {i | c ≤ α i} ∪
          (fun j => algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)) ''
            {j | st.tauElem j ∈ q ∧ c ≤ ep₀ j}) ⊔ maximalIdeal (Localization.AtPrime q) ^ 2 := by
  classical
  have hE := heft q hqS.2.1
  have : IsDomain (Localization.AtPrime q) := hE.isDomain
  have := phaseOneSigma_isNoetherianRing st hS1
  have : IsNoetherianRing (Localization.AtPrime q) :=
    IsLocalization.isNoetherianRing q.primeCompl _ inferInstance
  have : IsNoetherian (ResidueField (Localization.AtPrime q)) (CotangentSpace (Localization.AtPrime q)) :=
    inferInstance
  obtain ⟨B, lev, hli, hB, hspan⟩ := flag_exists_adapted (K := ResidueField (Localization.AtPrime q))
    (phaseOneGen_G I st io₀ ep₀ q) (phaseOneGen_G_antitone I st io₀ ep₀ hS1 hS5 heft hle q hqS) s
  have hZ : ∀ v ∈ B, ∃ z, phaseOneGen_even st q z ∧ phaseOneGen_lvlMem I st io₀ ep₀ q (lev v) z ∧
      v = cotClass (algebraMap st.algebra (Localization.AtPrime q) z) := fun v hv => (hB v hv).2
  choose! Z hZ using hZ
  have hfinB : Finite B := LinearIndependent.finite_of_isNoetherian hli
  have hBfin : B.Finite := B.toFinite
  let σ : Fin hBfin.toFinset.card ≃ hBfin.toFinset := hBfin.toFinset.equivFin.symm
  have hσB : ∀ i, (σ i : CotangentSpace (Localization.AtPrime q)) ∈ B :=
    fun i => hBfin.mem_toFinset.1 (σ i).2
  have hvec : ∀ i, cotClass (algebraMap st.algebra (Localization.AtPrime q) (Z (σ i))) = σ i :=
    fun i => ((hZ _ (hσB i)).2.2).symm
  have hzq : ∀ i, Z (σ i) ∈ q := fun i =>
    phaseOneGen_lvlMem_le I st io₀ ep₀ hS1 hS5 heft hle q hqS (hZ _ (hσB i)).2.1
  have hzm : ∀ i, algebraMap st.algebra (Localization.AtPrime q) (Z (σ i)) ∈
      maximalIdeal (Localization.AtPrime q) :=
    fun i => (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q _).2 (hzq i)
  have hli_z : LinearIndependent (ResidueField (Localization.AtPrime q))
      (fun i => cotClass (algebraMap st.algebra (Localization.AtPrime q) (Z (σ i)))) := by
    simp_rw [hvec]
    have h1 : LinearIndependent (ResidueField (Localization.AtPrime q))
        (fun x : B => (x : CotangentSpace (Localization.AtPrime q))) := hli
    refine h1.comp (fun i => ⟨σ i, hσB i⟩) fun i i' h => ?_
    have h2 : (σ i : CotangentSpace (Localization.AtPrime q)) = σ i' := by
      simpa using congrArg (fun x : B => (x : CotangentSpace (Localization.AtPrime q))) h
    exact σ.injective (Subtype.ext h2)
  have hback : ∀ v ∈ B, ∃ i, (σ i : CotangentSpace (Localization.AtPrime q)) = v := fun v hv =>
    ⟨σ.symm ⟨v, hBfin.mem_toFinset.2 hv⟩, by simp⟩
  refine ⟨hBfin.toFinset.card, fun i => Z (σ i), fun i => lev (σ i), fun i =>
    ⟨(hZ _ (hσB i)).1, (hB _ (hσB i)).1, (hZ _ (hσB i)).2.1⟩, ?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    simp only [Sum.elim_inl, Sum.elim_inr] at hg
    choose c hc using fun i => residue_surjective (g (Sum.inl i))
    choose dd hdd using fun j => residue_surjective (g (Sum.inr j))
    have htm : ∀ j : {j // st.tauElem j ∈ q}, algebraMap st.algebra (Localization.AtPrime q)
        (st.tauElem j.1) ∈ maximalIdeal (Localization.AtPrime q) :=
      fun j => phaseOneGen_tau_mem_maximalIdeal st q j.1 j.2
    have hm : ∑ i, c i * algebraMap st.algebra (Localization.AtPrime q) (Z (σ i)) +
        ∑ j, dd j * algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j.1) ∈
          maximalIdeal (Localization.AtPrime q) ^ 2 := by
      rw [← cotClass_eq_zero_iff (add_mem (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hzm i))
        (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (htm j))),
        cotClass_add (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hzm i))
          (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (htm j)),
        cotClass_sum _ _ _ fun i _ => hzm i, cotClass_sum _ _ _ fun j _ => htm j]
      simp only [hc, hdd]
      exact hg
    obtain ⟨hA, hBj⟩ := phaseOneGen_parity st hS5 q hqS.2.1 (fun i => Z (σ i))
      (fun i => ⟨(hZ _ (hσB i)).1, hzq i⟩) c dd hm
    intro x
    cases x with
    | inl i =>
      rw [← hc i]
      exact (residue_eq_zero_iff _).2
        (mem_maximalIdeal_of_cotClass_linearIndependent _ hzm hli_z c hA i)
    | inr j =>
      rw [← hdd j]
      refine (residue_eq_zero_iff _).2 ?_
      by_contra hnot
      have hu : IsUnit (dd j) := (IsLocalRing.mem_maximalIdeal _ |>.not.1 hnot) |> not_not.1
      obtain ⟨v, hv⟩ := hu
      apply phaseOne_tau_notMem_sq st hS1 hS5 q hqS.2.1 j.1 j.2
      have : algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j.1) =
          (↑v⁻¹ : Localization.AtPrime q) *
            (dd j * algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j.1)) := by
        rw [← hv, ← mul_assoc, Units.inv_mul, one_mul]
      rw [this]
      exact Ideal.mul_mem_left _ _ (hBj j)
  · rw [eq_top_iff]
    intro v _
    obtain ⟨⟨y, hy⟩, rfl⟩ := (maximalIdeal (Localization.AtPrime q)).toCotangent_surjective v
    rw [← cotClass_of_mem hy]
    have h1 := phaseOneGen_cot_mem_of_max I st io₀ ep₀ hS1 hS5 heft hle q hqS le_rfl y hy
    refine (Submodule.span_le.2 ?_) h1
    rintro w (hw | ⟨j, hj, -, rfl⟩)
    · have hw' : w ∈ Submodule.span (ResidueField (Localization.AtPrime q)) {v | v ∈ B ∧ 0 ≤ lev v} := by
        rw [← hspan 0 hs0]; exact Submodule.subset_span hw
      refine (Submodule.span_le.2 ?_) hw'
      rintro v ⟨hv, -⟩
      obtain ⟨i, rfl⟩ := hback v hv
      exact Submodule.subset_span ⟨Sum.inl i, by simp [hvec]⟩
    · exact Submodule.subset_span ⟨Sum.inr ⟨j, hj⟩, rfl⟩
  · intro c hc hc0 hc1 y hy
    have hym := phaseOneGen_ideal_le_maximalIdeal I st io₀ ep₀ hS1 hS5 heft hle q hqS hc0 hc1 hy
    have hTm : (fun i => algebraMap st.algebra (Localization.AtPrime q) (Z (σ i))) '' {i | c ≤ lev (σ i)} ∪
        (fun j => algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)) ''
          {j | st.tauElem j ∈ q ∧ c ≤ ep₀ j} ⊆ maximalIdeal (Localization.AtPrime q) := by
      rintro _ (⟨i, -, rfl⟩ | ⟨j, ⟨hj, -⟩, rfl⟩)
      · exact hzm i
      · exact phaseOneGen_tau_mem_maximalIdeal st q j hj
    refine (cotClass_mem_span_iff hTm hym).1 ?_
    have h1 := phaseOneGen_cot_mem_of_ideal I st io₀ ep₀ hS1 hS5 heft hle q hqS hc0 hc1 y hy
    refine (Submodule.span_le.2 ?_) h1
    rintro w (hw | ⟨j, hj, hjc, rfl⟩)
    · have hw' : w ∈ Submodule.span (ResidueField (Localization.AtPrime q)) {v | v ∈ B ∧ c ≤ lev v} := by
        rw [← hspan c hc]; exact Submodule.subset_span hw
      refine (Submodule.span_le.2 ?_) hw'
      rintro v ⟨hv, hcv⟩
      obtain ⟨i, rfl⟩ := hback v hv
      exact Submodule.subset_span ⟨_, Or.inl ⟨i, hcv, rfl⟩, hvec i⟩
    · exact Submodule.subset_span ⟨_, Or.inr ⟨j, ⟨hj, hjc⟩, rfl⟩, rfl⟩

end Setting

end LargeCharacteristic

end

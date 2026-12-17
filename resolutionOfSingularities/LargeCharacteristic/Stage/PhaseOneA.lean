import Desingularization.MathlibCompat.RingHom
import LargeCharacteristic.Stage.PhaseOneDefs
import LargeCharacteristic.Stage.GradedLocal
import LargeCharacteristic.Stage.PhaseOneTwist

noncomputable section

universe u

open scoped ENNReal

namespace LargeCharacteristic

section PhaseOneAHelpers

variable {R : Type*} [CommRing R] {r : ℕ}

theorem phaseOneA_sum_component (x : Laurent R r) :
    ∑ l ∈ x.coeff.support, Laurent.component x l = x := by
  simp only [Laurent.component, Laurent.monomial]
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single x]
  rfl

theorem phaseOneA_component_add (x y : Laurent R r) (l : Fin r → ℤ) :
    Laurent.component (x + y) l = Laurent.component x l + Laurent.component y l := by
  simp [Laurent.component, Laurent.monomial, AddMonoidAlgebra.single_add]

theorem phaseOneA_component_zero (l : Fin r → ℤ) :
    Laurent.component (0 : Laurent R r) l = 0 := by
  simp [Laurent.component, Laurent.monomial]

theorem phaseOneA_component_of_isHomogeneousOfDegree {x : Laurent R r} {m : Fin r → ℤ}
    (hx : x.IsHomogeneousOfDegree m) (l : Fin r → ℤ) :
    Laurent.component x l = if l = m then x else 0 := by
  split_ifs with h
  · subst h
    exact (eq_monomial_of_isHomogeneousOfDegree hx).symm
  · simp [Laurent.component, Laurent.monomial, hx l h]

theorem phaseOneA_component_isHomogeneousOfDegree (x : Laurent R r) (l : Fin r → ℤ) :
    (Laurent.component x l).IsHomogeneousOfDegree l :=
  Laurent.monomial_isHomogeneousOfDegree _ _

theorem phaseOneA_component_mul (a x : Laurent R r) (l : Fin r → ℤ) :
    Laurent.component (a * x) l =
      ∑ m ∈ a.coeff.support, Laurent.component a m * Laurent.component x (l - m) := by
  classical
  simp only [Laurent.component, Laurent.monomial, AddMonoidAlgebra.single_mul_single,
    add_sub_cancel]
  ext n
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · subst h
    rw [AddMonoidAlgebra.coeff_mul_apply_left]
    simp [Finsupp.sum, sub_eq_neg_add]
  · simp

def phaseOneA_comp {S : Subalgebra R (Laurent R r)} (hS : IsGradedSubalgebra S) (x : S)
    (l : Fin r → ℤ) : S :=
  ⟨Laurent.component (x : Laurent R r) l, hS x x.2 l⟩

theorem phaseOneA_sum_comp {S : Subalgebra R (Laurent R r)} (hS : IsGradedSubalgebra S) (x : S) :
    ∑ l ∈ (x : Laurent R r).coeff.support, phaseOneA_comp hS x l = x := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  exact phaseOneA_sum_component _

theorem phaseOneA_mem_of_comp_mem {S : Subalgebra R (Laurent R r)} (hS : IsGradedSubalgebra S)
    (I : Ideal S) (x : S) (h : ∀ l, phaseOneA_comp hS x l ∈ I) : x ∈ I := by
  rw [← phaseOneA_sum_comp hS x]
  exact Ideal.sum_mem _ fun l _ => h l

theorem phaseOneA_exists_comp_notMem {S : Subalgebra R (Laurent R r)} (hS : IsGradedSubalgebra S)
    (I : Ideal S) (x : S) (hx : x ∉ I) : ∃ l, phaseOneA_comp hS x l ∉ I := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact hx (phaseOneA_mem_of_comp_mem hS I x h)

theorem phaseOneA_comp_mem {S : Subalgebra R (Laurent R r)} (hS : IsGradedSubalgebra S)
    {I : Ideal S} (hI : IsHomogeneousIdealOf I) {x : S} (hx : x ∈ I) (l : Fin r → ℤ) :
    phaseOneA_comp hS x l ∈ I :=
  hI x hx l (hS x x.2 l)

theorem phaseOneA_isHomogeneous_of_comp_mem {S : Subalgebra R (Laurent R r)}
    (hS : IsGradedSubalgebra S) (I : Ideal S) (h : ∀ x ∈ I, ∀ l, phaseOneA_comp hS x l ∈ I) :
    IsHomogeneousIdealOf I :=
  fun x hx l _ => h x hx l

theorem phaseOneA_isHomogeneous_span {S : Subalgebra R (Laurent R r)} (hS : IsGradedSubalgebra S)
    (G : Set S) (hG : ∀ g ∈ G, (g : Laurent R r).IsHomogeneous) :
    IsHomogeneousIdealOf (Ideal.span G) := by
  refine phaseOneA_isHomogeneous_of_comp_mem hS _ fun x hx => ?_
  induction hx using Submodule.span_induction with
  | mem g hg =>
    intro l
    obtain ⟨m, hm⟩ := hG g hg
    by_cases hl : l = m
    · have : phaseOneA_comp hS g l = g := by
        apply Subtype.ext
        simp [phaseOneA_comp, phaseOneA_component_of_isHomogeneousOfDegree hm, hl]
      rw [this]
      exact Ideal.subset_span hg
    · have : phaseOneA_comp hS g l = 0 := by
        apply Subtype.ext
        simp [phaseOneA_comp, phaseOneA_component_of_isHomogeneousOfDegree hm, hl]
      rw [this]
      exact Ideal.zero_mem _
  | zero =>
    intro l
    have : phaseOneA_comp hS (0 : S) l = 0 := by
      apply Subtype.ext
      simp [phaseOneA_comp, phaseOneA_component_zero]
    rw [this]
    exact Ideal.zero_mem _
  | add x y _ _ hx hy =>
    intro l
    have : phaseOneA_comp hS (x + y) l = phaseOneA_comp hS x l + phaseOneA_comp hS y l := by
      apply Subtype.ext
      simp [phaseOneA_comp, phaseOneA_component_add]
    rw [this]
    exact Ideal.add_mem _ (hx l) (hy l)
  | smul a x _ hx =>
    intro l
    have : phaseOneA_comp hS (a • x) l =
        ∑ m ∈ (a : Laurent R r).coeff.support, phaseOneA_comp hS a m * phaseOneA_comp hS x (l - m) := by
      apply Subtype.ext
      simp only [phaseOneA_comp, smul_eq_mul, Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum]
      exact phaseOneA_component_mul _ _ _
    rw [this]
    exact Ideal.sum_mem _ fun m _ => Ideal.mul_mem_left _ _ (hx (l - m))

theorem phaseOneA_isHomogeneous_sup {S : Subalgebra R (Laurent R r)} (hS : IsGradedSubalgebra S)
    {I J : Ideal S} (hI : IsHomogeneousIdealOf I) (hJ : IsHomogeneousIdealOf J) :
    IsHomogeneousIdealOf (I ⊔ J) := by
  refine phaseOneA_isHomogeneous_of_comp_mem hS _ fun x hx l => ?_
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  have : phaseOneA_comp hS (y + z) l = phaseOneA_comp hS y l + phaseOneA_comp hS z l := by
    apply Subtype.ext
    simp [phaseOneA_comp, phaseOneA_component_add]
  rw [this]
  exact Ideal.add_mem _ (Ideal.mem_sup_left (phaseOneA_comp_mem hS hI hy l))
    (Ideal.mem_sup_right (phaseOneA_comp_mem hS hJ hz l))

end PhaseOneAHelpers

section PhaseOneARadical

variable {R : Type*} [CommRing R] {r : ℕ}

theorem phaseOneA_coeff_mul_top (p x : Laurent R r) (a b : Fin r → ℤ)
    (hp : ∀ l ∈ p.coeff.support, toLex l ≤ toLex a) (hx : ∀ l ∈ x.coeff.support, toLex l ≤ toLex b) :
    (p * x).coeff (a + b) = p.coeff a * x.coeff b ∧
      ∀ l ∈ (p * x).coeff.support, toLex l ≤ toLex (a + b) := by
  classical
  constructor
  · simp_rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b, if_pos rfl]
    · intro l hl hne
      refine if_neg fun he => ?_
      have h1 : toLex l < toLex b := lt_of_le_of_ne (hx l hl) (fun h => hne (toLex.injective h))
      have h2 := add_lt_add_of_le_of_lt (le_refl (toLex a)) h1
      rw [← toLex_add, ← toLex_add, he] at h2
      exact lt_irrefl _ h2
    · intro h
      rw [if_pos rfl, Finsupp.notMem_support_iff.1 h, mul_zero]
    · intro l hl hne
      refine Finset.sum_eq_zero fun l' hl' => if_neg fun he => ?_
      have h1 : toLex l < toLex a := lt_of_le_of_ne (hp l hl) (fun h => hne (toLex.injective h))
      have h2 := add_lt_add_of_lt_of_le h1 (hx l' hl')
      rw [← toLex_add, ← toLex_add, he] at h2
      exact lt_irrefl _ h2
    · intro h
      exact Finset.sum_eq_zero fun l' _ => by rw [Finsupp.notMem_support_iff.1 h, zero_mul, ite_self]
  · intro l hl
    obtain ⟨l1, hl1, l2, hl2, rfl⟩ :=
      Finset.mem_add.1 (AddMonoidAlgebra.support_coeff_mul_subset p x hl)
    rw [toLex_add, toLex_add]
    exact add_le_add (hp _ hl1) (hx _ hl2)

theorem phaseOneA_pow_top (x : Laurent R r) (l₀ : Fin r → ℤ)
    (h : ∀ l ∈ x.coeff.support, toLex l ≤ toLex l₀) (m : ℕ) :
    (∀ l ∈ (x ^ m).coeff.support, toLex l ≤ toLex (m • l₀)) ∧
      (x ^ m).coeff (m • l₀) = x.coeff l₀ ^ m := by
  classical
  induction m with
  | zero =>
    refine ⟨fun l hl => ?_, ?_⟩
    · rw [pow_zero, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at hl
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hl), zero_smul]
    · simp [AddMonoidAlgebra.one_def]
  | succ m ih =>
    have := phaseOneA_coeff_mul_top (x ^ m) x (m • l₀) l₀ ih.1 h
    rw [pow_succ, succ_nsmul]
    exact ⟨this.2, by rw [this.1, ih.2, pow_succ]⟩

theorem phaseOneA_isHomogeneous_radical {S : Subalgebra R (Laurent R r)} (hS : IsGradedSubalgebra S)
    {J : Ideal S} (hJ : IsHomogeneousIdealOf J) : IsHomogeneousIdealOf J.radical := by
  classical
  refine phaseOneA_isHomogeneous_of_comp_mem hS _ ?_
  suffices H : ∀ n : ℕ, ∀ x : S, (x : Laurent R r).coeff.support.card = n → x ∈ J.radical →
      ∀ l, phaseOneA_comp hS x l ∈ J.radical from fun x hx l => H _ x rfl hx l
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro x hcard hx l
  by_cases hsupp : (x : Laurent R r).coeff.support.Nonempty
  · obtain ⟨l₀, hl₀, hmax⟩ :=
      Finset.exists_max_image _ (fun l => (toLex l : Lex (Fin r → ℤ))) hsupp
    have htop : phaseOneA_comp hS x l₀ ∈ J.radical := by
      obtain ⟨m, hm⟩ := hx
      refine ⟨m, ?_⟩
      have h1 := phaseOneA_comp_mem hS hJ hm (m • l₀)
      have h2 : phaseOneA_comp hS (x ^ m) (m • l₀) = phaseOneA_comp hS x l₀ ^ m := by
        apply Subtype.ext
        simp only [phaseOneA_comp, SubmonoidClass.coe_pow, Laurent.component, Laurent.monomial,
          AddMonoidAlgebra.single_pow]
        rw [(phaseOneA_pow_top _ l₀ hmax m).2]
      rwa [h2] at h1
    by_cases hl : l = l₀
    · subst hl
      exact htop
    · have hycoe : ((x - phaseOneA_comp hS x l₀ : S) : Laurent R r) =
          (x : Laurent R r).erase l₀ := by
        rw [Subalgebra.coe_sub]
        simp only [phaseOneA_comp, Laurent.component, Laurent.monomial]
        exact (eq_sub_of_add_eq' (AddMonoidAlgebra.single_add_erase l₀ (x : Laurent R r))).symm
      have hycard : ((x - phaseOneA_comp hS x l₀ : S) : Laurent R r).coeff.support.card < n := by
        rw [hycoe, AddMonoidAlgebra.coeff_erase, Finsupp.support_erase,
          Finset.card_erase_of_mem hl₀, ← hcard]
        exact Nat.sub_lt (Finset.card_pos.2 hsupp) one_pos
      have hyr : x - phaseOneA_comp hS x l₀ ∈ J.radical := J.radical.sub_mem hx htop
      have hcomp : phaseOneA_comp hS (x - phaseOneA_comp hS x l₀) l = phaseOneA_comp hS x l := by
        apply Subtype.ext
        show Laurent.component ((x - phaseOneA_comp hS x l₀ : S) : Laurent R r) l =
          Laurent.component (x : Laurent R r) l
        rw [hycoe]
        simp only [Laurent.component, AddMonoidAlgebra.coeff_erase, Finsupp.erase_ne hl]
      rw [← hcomp]
      exact IH _ hycard _ rfl hyr l
  · have hx0 : phaseOneA_comp hS x l = 0 := by
      apply Subtype.ext
      rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hsupp
      simp [phaseOneA_comp, Laurent.component, Laurent.monomial, hsupp]
    rw [hx0]
    exact J.radical.zero_mem

end PhaseOneARadical

theorem phaseOneA_centre_eq_radical {O : Type*} [CommRing O] [IsLocalRing O] {μ : ℕ}
    {ideal : ℝ → Ideal O} {centre : Ideal O} {m e f : ℕ} {x : Fin m → O} {Y : Fin e → O}
    {u : Fin f → O} {w : Fin e → ℚ} (hl : IsInvariantLift μ ideal centre x Y u w)
    (hP : centre.IsPrime) : centre = (ideal 1).radical := by
  classical
  obtain ⟨hw, -, -, -, hid, hc, -⟩ := hl
  have h1 := hid 1 one_pos le_rfl
  apply le_antisymm
  · rw [hc, Ideal.span_le]
    rintro z (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact Ideal.le_radical (h1 ▸ Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
    · have hwi : (0 : ℝ) < (w i : ℝ) := Rat.cast_pos.2 (hw i).1
      obtain ⟨n, hn⟩ := exists_nat_ge (1 / (w i : ℝ))
      refine ⟨n, ?_⟩
      rw [h1]
      apply Ideal.mem_sup_right
      apply Ideal.subset_span
      refine ⟨Finsupp.single i n, ?_, ?_⟩
      · rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj])
          (by simp)]
        simp only [Finsupp.single_eq_same]
        exact (div_le_iff₀ hwi).1 hn
      · rw [Finset.prod_eq_single i (fun j _ hj => by simp [Ne.symm hj])
          (by simp)]
        simp
  · rw [Ideal.IsPrime.radical_le_iff hP, h1, hc]
    refine sup_le (Ideal.span_mono Set.subset_union_left) ?_
    rw [weightedMonomialIdeal, Ideal.span_le]
    rintro z ⟨b, hb, rfl⟩
    have : ∃ j, b j ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      simp [h] at hb
      linarith
    obtain ⟨j, hj⟩ := this
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    apply Ideal.mul_mem_right
    rw [← Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hj), pow_succ]
    apply Ideal.mul_mem_left
    exact Ideal.subset_span (Or.inr ⟨j, rfl⟩)

def phaseOneA_evenAt {r : ℕ} (j : Fin r) : AddSubgroup (Fin r → ℤ) where
  carrier := {l | Even (l j)}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢
    exact ha.add hb
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by
    simp only [Set.mem_ofPred_eq, Pi.neg_apply] at ha ⊢
    exact ha.neg

theorem phaseOneA_mem_evenAt {r : ℕ} (j : Fin r) (l : Fin r → ℤ) :
    l ∈ phaseOneA_evenAt j ↔ Even (l j) :=
  Iff.rfl

theorem phaseOneA_mk_eq_single {r : ℕ} (j : Fin r) (l : Fin r → ℤ) (hl : Odd (l j)) :
    (QuotientAddGroup.mk l : (Fin r → ℤ) ⧸ phaseOneA_evenAt j) = QuotientAddGroup.mk (Pi.single j 1) := by
  rw [QuotientAddGroup.eq, phaseOneA_mem_evenAt]
  simp only [Pi.add_apply, Pi.neg_apply, Pi.single_eq_same]
  exact hl.neg.add_one

theorem phaseOneA_mk_eq_zero {r : ℕ} (j : Fin r) (l : Fin r → ℤ) (hl : Even (l j)) :
    (QuotientAddGroup.mk l : (Fin r → ℤ) ⧸ phaseOneA_evenAt j) = QuotientAddGroup.mk 0 := by
  rw [QuotientAddGroup.eq, phaseOneA_mem_evenAt]
  simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, add_zero]
  exact hl.neg

theorem phaseOneA_single_ne_zero {r : ℕ} (j : Fin r) :
    (QuotientAddGroup.mk (Pi.single j 1) : (Fin r → ℤ) ⧸ phaseOneA_evenAt j) ≠ QuotientAddGroup.mk 0 := by
  rw [Ne, QuotientAddGroup.eq, phaseOneA_mem_evenAt]
  simp

theorem phaseOneA_prod_mem_pow {O : Type*} [CommRing O] (M : Ideal O) {e : ℕ} (Y : Fin e → O)
    (hY : ∀ i, Y i ∈ M) (b : Fin e →₀ ℕ) : ∏ i, Y i ^ b i ∈ M ^ (∑ i, b i) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (hY i) _

theorem phaseOneA_lift_sup_sq {O : Type*} [CommRing O] [IsLocalRing O] {μ : ℕ}
    {ideal : ℝ → Ideal O} {centre : Ideal O} {m e f : ℕ} {x : Fin m → O} {Y : Fin e → O}
    {u : Fin f → O} {w : Fin e → ℚ} (hl : IsInvariantLift μ ideal centre x Y u w) {a : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) :
    ideal a ⊔ IsLocalRing.maximalIdeal O ^ 2 = Ideal.span (Set.range x) ⊔
      Ideal.span (Y '' {i | a ≤ (w i : ℝ)}) ⊔ IsLocalRing.maximalIdeal O ^ 2 := by
  classical
  obtain ⟨-, hspan, -, -, hid, -, -⟩ := hl
  have hY : ∀ i, Y i ∈ IsLocalRing.maximalIdeal O := fun i => hspan ▸ Ideal.subset_span (Or.inl (Or.inr ⟨i, rfl⟩))
  rw [hid a ha ha', sup_assoc, sup_assoc]
  congr 1
  apply le_antisymm
  · refine sup_le ?_ le_sup_right
    rw [weightedMonomialIdeal, Ideal.span_le]
    rintro z ⟨b, hb, rfl⟩
    have hne : ∃ j, b j ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      simp [h] at hb
      linarith
    obtain ⟨j, hj⟩ := hne
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    by_cases hbj : 2 ≤ b j
    · apply Ideal.mem_sup_right
      apply Ideal.mul_mem_right
      exact Ideal.pow_le_pow_right hbj (Ideal.pow_mem_pow (hY j) _)
    · have hbj1 : b j = 1 := by omega
      by_cases hrest : ∃ i, i ≠ j ∧ b i ≠ 0
      · obtain ⟨i, hij, hbi⟩ := hrest
        apply Ideal.mem_sup_right
        rw [sq, hbj1, pow_one]
        refine Ideal.mul_mem_mul (hY j) ?_
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩)]
        apply Ideal.mul_mem_right
        rw [← Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hbi), pow_succ]
        exact Ideal.mul_mem_left _ _ (hY i)
      · simp only [not_exists, not_and, not_not] at hrest
        apply Ideal.mem_sup_left
        have hprod : ∏ i ∈ Finset.univ.erase j, Y i ^ b i = 1 :=
          Finset.prod_eq_one fun i hi => by rw [hrest i (Finset.ne_of_mem_erase hi), pow_zero]
        rw [hprod, mul_one, hbj1, pow_one]
        apply Ideal.subset_span
        refine ⟨j, ?_, rfl⟩
        have hsum : ∑ i, (b i : ℝ) * (w i : ℝ) = (w j : ℝ) := by
          rw [Finset.sum_eq_single j (fun i _ hi => by rw [hrest i hi]; simp) (by simp), hbj1]
          simp
        show a ≤ (w j : ℝ)
        rw [← hsum]
        exact hb
  · refine sup_le ?_ le_sup_right
    rw [Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    apply Ideal.mem_sup_left
    apply Ideal.subset_span
    refine ⟨Finsupp.single i 1, ?_, ?_⟩
    · rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
      simpa using hi
    · rw [Finset.prod_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
      simp

theorem phaseOneA_lift_ideal_le {O : Type*} [CommRing O] [IsLocalRing O] {μ : ℕ}
    {ideal : ℝ → Ideal O} {centre : Ideal O} {m e f : ℕ} {x : Fin m → O} {Y : Fin e → O}
    {u : Fin f → O} {w : Fin e → ℚ} (hl : IsInvariantLift μ ideal centre x Y u w) {a : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) : ideal a ≤ IsLocalRing.maximalIdeal O := by
  classical
  obtain ⟨-, hspan, -, -, hid, -, -⟩ := hl
  have hY : ∀ i, Y i ∈ IsLocalRing.maximalIdeal O := fun i => hspan ▸ Ideal.subset_span (Or.inl (Or.inr ⟨i, rfl⟩))
  have hx : ∀ i, x i ∈ IsLocalRing.maximalIdeal O := fun i => hspan ▸ Ideal.subset_span (Or.inl (Or.inl ⟨i, rfl⟩))
  rw [hid a ha ha']
  refine sup_le (Ideal.span_le.2 ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact hx i
  · rw [weightedMonomialIdeal, Ideal.span_le]
    rintro z ⟨b, hb, rfl⟩
    have hne : ∃ j, b j ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      simp [h] at hb
      linarith
    obtain ⟨j, hj⟩ := hne
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    apply Ideal.mul_mem_right
    rw [← Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hj), pow_succ]
    exact Ideal.mul_mem_left _ _ (hY j)

section PhaseOneAHelpersTwo

variable {R : Type*} [CommRing R] {r : ℕ}

theorem phaseOneA_component_mul_homogeneous (f g : Laurent R r) {m : Fin r → ℤ}
    (hg : g.IsHomogeneousOfDegree m) (n : Fin r → ℤ) :
    Laurent.component (f * g) n = Laurent.component f (n - m) * g := by
  classical
  rw [phaseOneA_component_mul]
  simp only [phaseOneA_component_of_isHomogeneousOfDegree hg]
  by_cases hmem : n - m ∈ f.coeff.support
  · rw [Finset.sum_eq_single (n - m)]
    · simp
    · intro l _ hl
      have : n - l ≠ m := fun h => hl (by rw [← h]; abel)
      simp [this]
    · intro h
      exact absurd hmem h
  · rw [Finset.sum_eq_zero]
    · have : f.coeff (n - m) = 0 := Finsupp.notMem_support_iff.1 hmem
      simp [Laurent.component, Laurent.monomial, this]
    · intro l hl
      have : n - l ≠ m := fun h => hmem (by rw [show n - m = l by rw [← h]; abel]; exact hl)
      simp [this]

theorem phaseOneA_tau_mul_eq_zero {S : Subalgebra R (Laurent R r)} (c : S) (j : Fin r)
    (h : (c : Laurent R r) * Laurent.tau j = 0) : c = 0 := by
  apply Subtype.ext
  have hinv : (Laurent.tau j : Laurent R r) * Laurent.monomial (-Pi.single j 1) 1 = 1 := by
    simp only [Laurent.tau, Laurent.monomial, AddMonoidAlgebra.single_mul_single, add_neg_cancel,
      mul_one, AddMonoidAlgebra.one_def]
  have : (c : Laurent R r) = (c : Laurent R r) * Laurent.tau j * Laurent.monomial (-Pi.single j 1) 1 := by
    rw [mul_assoc, hinv, mul_one]
  rw [this, h, zero_mul]
  rfl

theorem phaseOneA_tau_isHomogeneousOfDegree (j : Fin r) :
    (Laurent.tau j : Laurent R r).IsHomogeneousOfDegree (Pi.single j 1) :=
  Laurent.monomial_isHomogeneousOfDegree _ _

end PhaseOneAHelpersTwo

variable {k : Type u} [Field k] {d : ℕ} (I : StageInvariant k d)
variable {R : Type u} [CommRing R] [Algebra k R] {r : ℕ} (st : AffineStage R r)

theorem phaseOne_isHomogeneous_comap_ideal (q : Ideal st.algebra) [q.IsPrime]
    (hq : IsHomogeneousIdealOf q) (hE : EFTLocal k d (Localization.AtPrime q)) {a : ℝ} (ha : 0 < a)
    (ha' : a ≤ 1) :
    IsHomogeneousIdealOf ((I.ideal (Localization.AtPrime q) a).comap
      (algebraMap st.algebra (Localization.AtPrime q))) := by
  exact phaseOneTwist_isHomogeneous_comap_ideal I st q hq hE ha ha'

theorem phaseOne_isHomogeneous_comap_centre (q : Ideal st.algebra) [q.IsPrime]
    (hq : IsHomogeneousIdealOf q) (hE : EFTLocal k d (Localization.AtPrime q)) :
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

theorem phaseOne_degreeGroup_even (hS5 : st.S5) (q : Ideal st.algebra) [q.IsPrime]
    (hq : st.IsPoint q) (j : Fin r) (hj : st.tauElem j ∈ q) :
    ∀ l ∈ degreeGroup q, Even (l j) := by
  intro l hl
  let H : AddSubgroup (Fin r → ℤ) :=
    { carrier := {l | Even (l j)}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, Pi.add_apply] at ha hb ⊢
        exact ha.add hb
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq, Pi.neg_apply] at ha ⊢
        exact ha.neg }
  have hsub : degreeSet q ⊆ H := by
    rintro m ⟨x, hx, hxq⟩
    by_contra hodd
    have hodd' : Odd (m j) := Int.not_even_iff_odd.1 hodd
    have h5 := hS5 q hq j hj m x hx hodd'
    apply hxq
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q x]
    have : algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime q) :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q _).2 hj
    exact (Ideal.span_singleton_le_iff_mem _).2 this h5
  exact (AddSubgroup.closure_le H).2 hsub hl

open scoped Pointwise in

theorem phaseOne_tau_notMem_sq [IsNoetherianRing R] (hS1 : st.S1) (hS5 : st.S5)
    (q : Ideal st.algebra) [q.IsPrime] (hq : st.IsPoint q) [IsDomain (Localization.AtPrime q)]
    (j : Fin r) (hj : st.tauElem j ∈ q) :
    algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) ∉
      IsLocalRing.maximalIdeal (Localization.AtPrime q) ^ 2 := by
  classical
  have hS := st.algebra_isGraded
  intro hmem
  let H : Set st.algebra := {h | h ∈ q ∧ (h : Laurent R r).IsHomogeneous}
  have hm : IsLocalRing.maximalIdeal (Localization.AtPrime q) =
      (Ideal.span H).map (algebraMap st.algebra (Localization.AtPrime q)) := by
    rw [← span_homogeneous_eq_maximalIdeal hS q hq.2.1, Ideal.map_span]
    congr 1
    ext a
    simp only [Set.mem_image, Set.mem_ofPred_eq, H, and_assoc]
  have hKh : IsHomogeneousIdealOf (Ideal.span (H * H)) := by
    refine phaseOneA_isHomogeneous_span hS _ ?_
    rintro _ ⟨b, ⟨-, ⟨lb, hb⟩⟩, c, ⟨-, ⟨lc, hc⟩⟩, rfl⟩
    exact ⟨lb + lc, isHomogeneousOfDegree_mul hb hc⟩
  rw [hm, ← Ideal.map_pow, sq, Ideal.span_mul_span'] at hmem
  obtain ⟨⟨⟨x, hx⟩, ⟨s, hs⟩⟩, he⟩ := (IsLocalization.mem_map_algebraMap_iff q.primeCompl _).1 hmem
  simp only at he
  rw [← map_mul] at he
  obtain ⟨⟨c, hc⟩, hce⟩ := (IsLocalization.eq_iff_exists q.primeCompl _).1 he
  simp only at hce
  have hcs : c * s ∉ q := fun h =>
    (Ideal.IsPrime.mem_or_mem inferInstance h).elim (fun h' => hc h') (fun h' => hs h')
  have hcsK : c * s * st.tauElem j ∈ Ideal.span (H * H) := by
    rw [show c * s * st.tauElem j = c * (st.tauElem j * s) by ring, hce]
    exact Ideal.mul_mem_left _ _ hx
  obtain ⟨t, ⟨mt, hmt⟩, htq, htK⟩ :=
    exists_homogeneous_mul_mem_of_mul_mem hS q hq.2.1 _ hKh hcs hcsK
  have hmt_even : Even (mt j) :=
    phaseOne_degreeGroup_even st hS5 q hq j hj mt (AddSubgroup.subset_closure ⟨t, hmt, htq⟩)
  set n := mt + Pi.single j 1 with hn
  have hnodd : Odd (n j) := by
    simp only [hn, Pi.add_apply, Pi.single_eq_same]
    exact hmt_even.add_one
  have htt : (t * st.tauElem j : st.algebra).1.IsHomogeneousOfDegree n :=
    isHomogeneousOfDegree_mul hmt (phaseOneA_tau_isHomogeneousOfDegree j)
  have hmq : ∀ b ∈ q, algebraMap st.algebra (Localization.AtPrime q) b ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime q) := fun b hb =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q _).2 hb
  have htau : algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) ∈
      Ideal.span {algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)} :=
    Ideal.mem_span_singleton_self _
  have hTM : Ideal.span {algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)} *
      IsLocalRing.maximalIdeal (Localization.AtPrime q) ≤
      IsLocalRing.maximalIdeal (Localization.AtPrime q) := Ideal.mul_le_right
  have hS5' : ∀ (x : st.algebra) (l : Fin r → ℤ), Odd (l j) →
      algebraMap st.algebra (Localization.AtPrime q) (phaseOneA_comp hS x l) ∈
        Ideal.span {algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)} :=
    fun x l hl => hS5 q hq j hj l _ (phaseOneA_component_isHomogeneousOfDegree _ _) hl
  have hP : ∀ x ∈ Ideal.span (H * H), ∀ n : Fin r → ℤ,
      (Even (n j) → algebraMap st.algebra (Localization.AtPrime q) (phaseOneA_comp hS x n) ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime q) ^ 2) ∧
      (Odd (n j) → algebraMap st.algebra (Localization.AtPrime q) (phaseOneA_comp hS x n) ∈
        Ideal.span {algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)} *
          IsLocalRing.maximalIdeal (Localization.AtPrime q)) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, ⟨hbq, lb, hb⟩, c, ⟨hcq, lc, hc⟩, rfl⟩ := hx
      intro n
      by_cases hn : n = lb + lc
      · have hbc : phaseOneA_comp hS (b * c) n = b * c := by
          apply Subtype.ext
          simp [phaseOneA_comp,
            phaseOneA_component_of_isHomogeneousOfDegree (isHomogeneousOfDegree_mul hb hc), hn]
        rw [hbc, map_mul]
        refine ⟨fun _ => ?_, fun hodd => ?_⟩
        · rw [sq]
          exact Ideal.mul_mem_mul (hmq b hbq) (hmq c hcq)
        · rw [hn, Pi.add_apply] at hodd
          rcases Int.even_or_odd (lb j) with heb | hob
          · have hoc : Odd (lc j) := by
              rcases Int.even_or_odd (lc j) with hec | hoc
              · exact absurd hodd (Int.not_odd_iff_even.2 (heb.add hec))
              · exact hoc
            obtain ⟨γ, hγ⟩ := Ideal.mem_span_singleton'.1 (hS5 q hq j hj lc c hc hoc)
            rw [← hγ, show algebraMap st.algebra (Localization.AtPrime q) b *
                (γ * algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)) =
                algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) *
                  (γ * algebraMap st.algebra (Localization.AtPrime q) b) by ring]
            exact Ideal.mul_mem_mul htau (Ideal.mul_mem_left _ _ (hmq b hbq))
          · obtain ⟨β, hβ⟩ := Ideal.mem_span_singleton'.1 (hS5 q hq j hj lb b hb hob)
            rw [← hβ, show β * algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) *
                algebraMap st.algebra (Localization.AtPrime q) c =
                algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) *
                  (β * algebraMap st.algebra (Localization.AtPrime q) c) by ring]
            exact Ideal.mul_mem_mul htau (Ideal.mul_mem_left _ _ (hmq c hcq))
      · have hbc : phaseOneA_comp hS (b * c) n = 0 := by
          apply Subtype.ext
          simp [phaseOneA_comp,
            phaseOneA_component_of_isHomogeneousOfDegree (isHomogeneousOfDegree_mul hb hc), hn]
        rw [hbc, map_zero]
        exact ⟨fun _ => Ideal.zero_mem _, fun _ => Ideal.zero_mem _⟩
    | zero =>
      intro n
      have h0 : phaseOneA_comp hS (0 : st.algebra) n = 0 := by
        apply Subtype.ext
        simp [phaseOneA_comp, phaseOneA_component_zero]
      rw [h0, map_zero]
      exact ⟨fun _ => Ideal.zero_mem _, fun _ => Ideal.zero_mem _⟩
    | add x y _ _ hx hy =>
      intro n
      have hxy : phaseOneA_comp hS (x + y) n = phaseOneA_comp hS x n + phaseOneA_comp hS y n := by
        apply Subtype.ext
        simp [phaseOneA_comp, phaseOneA_component_add]
      rw [hxy, RingHom.map_add]
      exact ⟨fun h => Ideal.add_mem _ ((hx n).1 h) ((hy n).1 h),
        fun h => Ideal.add_mem _ ((hx n).2 h) ((hy n).2 h)⟩
    | smul a x _ hx =>
      intro n
      have hsum : phaseOneA_comp hS (a • x) n = ∑ l ∈ (a : Laurent R r).coeff.support,
          phaseOneA_comp hS a l * phaseOneA_comp hS x (n - l) := by
        apply Subtype.ext
        simp only [phaseOneA_comp, smul_eq_mul, Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum]
        exact phaseOneA_component_mul _ _ _
      rw [hsum, RingHom.map_finsetSum]
      refine ⟨fun hev => Ideal.sum_mem _ fun l _ => ?_, fun hodd => Ideal.sum_mem _ fun l _ => ?_⟩
      · rw [map_mul]
        rcases Int.even_or_odd (l j) with hel | hol
        · exact Ideal.mul_mem_left _ _ ((hx (n - l)).1 (by rw [Pi.sub_apply]; exact hev.sub hel))
        · have h1 := (hx (n - l)).2 (by rw [Pi.sub_apply]; exact hev.sub_odd hol)
          have h2 : algebraMap st.algebra (Localization.AtPrime q) (phaseOneA_comp hS a l) ∈
              IsLocalRing.maximalIdeal (Localization.AtPrime q) := by
            obtain ⟨α, hα⟩ := Ideal.mem_span_singleton'.1 (hS5' a l hol)
            rw [← hα]
            exact Ideal.mul_mem_left _ _ (hmq _ hj)
          rw [sq]
          exact Ideal.mul_mem_mul h2 (hTM h1)
      · rw [map_mul]
        rcases Int.even_or_odd (l j) with hel | hol
        · exact Ideal.mul_mem_left _ _ ((hx (n - l)).2 (by rw [Pi.sub_apply]; exact hodd.sub_even hel))
        · obtain ⟨α, hα⟩ := Ideal.mem_span_singleton'.1 (hS5' a l hol)
          have h1 := (hx (n - l)).1 (by rw [Pi.sub_apply]; exact hodd.sub_odd hol)
          rw [← hα, mul_comm α, mul_assoc]
          exact Ideal.mul_mem_mul htau
            (Ideal.mul_mem_left _ _ (Ideal.pow_le_self two_ne_zero h1))
  have hT := (hP _ htK n).2 hnodd
  have htt' : phaseOneA_comp hS (t * st.tauElem j) n = t * st.tauElem j := by
    apply Subtype.ext
    show Laurent.component ((t * st.tauElem j : st.algebra) : Laurent R r) n = _
    rw [phaseOneA_component_of_isHomogeneousOfDegree htt, if_pos rfl]
  rw [htt'] at hT
  obtain ⟨μ, hμ, hμe⟩ := Ideal.mem_span_singleton_mul.1 hT
  have hunit : IsUnit (algebraMap st.algebra (Localization.AtPrime q) t - μ) := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro h
    apply htq
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q t]
    have e : algebraMap st.algebra (Localization.AtPrime q) t =
        (algebraMap st.algebra (Localization.AtPrime q) t - μ) + μ := by ring
    rw [e]
    exact Ideal.add_mem _ h hμ
  have hzero : algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) *
      (algebraMap st.algebra (Localization.AtPrime q) t - μ) = 0 := by
    rw [mul_sub, hμe, map_mul]
    ring
  have hτ0 := (hunit.mul_left_eq_zero).1 hzero
  obtain ⟨⟨c', hc'⟩, hc'0⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl _ _).1 hτ0
  have : c' = 0 := phaseOneA_tau_mul_eq_zero c' j (by
    have := congrArg Subtype.val hc'0
    simpa [AffineStage.tauElem] using this)
  exact hc' (this ▸ q.zero_mem)

theorem phaseOne_tau_mem_ideal_iff [IsNoetherianRing R] (hS1 : st.S1) (hS5 : st.S5)
    (q : Ideal st.algebra) [q.IsPrime] (hq : st.IsPoint q)
    (hE : EFTLocal k d (Localization.AtPrime q)) (j : Fin r) (hj : st.tauElem j ∈ q) {a : ℝ}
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

theorem phaseOne_epAt_spec [IsNoetherianRing R] (hS1 : st.S1) (hS5 : st.S5)
    (q : Ideal st.algebra) [hqp : q.IsPrime] (hq : st.IsPoint q)
    (hE : EFTLocal k d (Localization.AtPrime q)) {m e f : ℕ} (x : Fin m → Localization.AtPrime q)
    (Y : Fin e → Localization.AtPrime q) (u : Fin f → Localization.AtPrime q) (w : Fin e → ℚ)
    (hlift : IsInvariantLift (I.mu (Localization.AtPrime q)) (I.ideal (Localization.AtPrime q))
      (I.centre (Localization.AtPrime q)) x Y u w) (j : Fin r) :
    (st.epAt I q hqp j = 0 ∨ st.epAt I q hqp j = 1 ∨ ∃ i, st.epAt I q hqp j = w i) ∧
      (0 < st.epAt I q hqp j → algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) ∈
        I.ideal (Localization.AtPrime q) (st.epAt I q hqp j)) ∧
      (st.tauElem j ∉ q → st.epAt I q hqp j = 0) := by
  classical
  let Sset : Set ℝ := {a : ℝ | 0 < a ∧ a ≤ 1 ∧
    algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j) ∈ I.ideal (Localization.AtPrime q) a}
  have hep : st.epAt I q hqp j = sSup Sset := rfl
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
    have hepM : st.epAt I q hqp j = (C.filter (· ∈ Sset)).max' hC'ne := by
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
    have hep0 : st.epAt I q hqp j = 0 := by rw [hep, hS0, Real.sSup_empty]
    exact ⟨Or.inl hep0, fun h => absurd (hep0 ▸ h) (lt_irrefl 0), fun _ => hep0⟩

theorem phaseOne_epAt_den [IsNoetherianRing R] (hS1 : st.S1) (hS5 : st.S5)
    (q : Ideal st.algebra) [hqp : q.IsPrime] (hq : st.IsPoint q)
    (hE : EFTLocal k d (Localization.AtPrime q)) (j : Fin r) :
    ∃ m : ℕ, m ≤ I.den (I.inv (Localization.AtPrime q)) ∧
      st.epAt I q hqp j = m / I.den (I.inv (Localization.AtPrime q)) := by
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

theorem phaseOneA_mem_map_of_primary {O : Type u} [CommRing O] [Algebra k O] (hO : EFTLocal k d O)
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
    (hq : st.IsPoint q) (hyq : y ≤ q) (hEy : EFTLocal k d (Localization.AtPrime y))
    (hEq : EFTLocal k d (Localization.AtPrime q))
    (hP : I.centre (Localization.AtPrime q) ≤ y.map (algebraMap st.algebra (Localization.AtPrime q))) :
    st.ioAt I y hyp = st.ioAt I q hqp ∧ st.epAt I y hyp = st.epAt I q hqp := by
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

theorem phaseOne_ioAt_finite [Algebra.FiniteType k R] (hS1 : st.S1) (hS2 : st.S2)
    (hEFT : ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q →
      EFTLocal k d (Localization.AtPrime q))
    (aa : Ideal st.algebra) (haa : IsHomogeneousIdealOf aa) (hrad : aa.IsRadical) :
    {v | ∃ (q : Ideal st.algebra) (hq : q.IsPrime), st.IsPoint q ∧ aa ≤ q ∧ st.ioAt I q hq = v}.Finite := by
  classical
  have hS := st.algebra_isGraded
  have hRS : Algebra.FiniteType R st.algebra := (Subalgebra.fg_iff_finiteType _).1 hS1
  have hkS : Algebra.FiniteType k st.algebra := Algebra.FiniteType.trans (S := R) inferInstance hRS
  have : IsNoetherianRing st.algebra := Algebra.FiniteType.isNoetherianRing k st.algebra
  clear hrad
  induction aa using WellFoundedGT.induction with
  | _ aa IH =>
  have key : ∀ n ∈ aa.minimalPrimes,
      {v | ∃ (q : Ideal st.algebra) (hq : q.IsPrime), st.IsPoint q ∧ n ≤ q ∧ st.ioAt I q hq = v}.Finite := by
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
      obtain ⟨g, hgn, hg⟩ := I.gen st.algebra hkS n (hEFT n hnpt)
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
      refine ((IH _ hlt hbb).union (Set.finite_singleton (st.ioAt I n hnp))).subset ?_
      rintro v ⟨q, hq, hqpt, hnq, rfl⟩
      by_cases hglq : gl ∈ q
      · left
        exact ⟨q, hq, hqpt, sup_le hnq ((Ideal.span_singleton_le_iff_mem _).2 hglq), rfl⟩
      · right
        have hgq : g ∉ q := fun h => hglq (phaseOneA_comp_mem hS hqpt.2.1 h l)
        exact hg q hnq hgq (hEFT q hqpt)
    · have : {v | ∃ (q : Ideal st.algebra) (hq : q.IsPrime), st.IsPoint q ∧ n ≤ q ∧
          st.ioAt I q hq = v} = ∅ := by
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

end LargeCharacteristic

end

import Foliation.AllRanks.Global.Stages.PresentationDatum
import Foliation.AllRanks.Resolution.InvariantChartStatementsAnyUniverse
import Foliation.AllRanks.Resolution.ActionAndReesIdealsTypeZero

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace Foliation.AllRanks.Global.Stages.PresentationInvariant

open Resolution TypeZero Presentation MvPolynomial

variable {M : Type v} [CommRing M]

def contactList (fl : ℕ → M) : ℕ → List M
  | 0 => []
  | j + 1 => fl j :: contactList fl j

lemma mem_contactList (fl : ℕ → M) (j : ℕ) (x : M) : x ∈ contactList fl j ↔ ∃ l < j, x = fl l := by
  induction j with
  | zero => simp [contactList]
  | succ j ih =>
    simp only [contactList, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨l, hl, h⟩)
      · exact ⟨j, Nat.lt_succ_self j, h⟩
      · exact ⟨l, Nat.lt_succ_of_lt hl, h⟩
    · rintro ⟨l, hl, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
      · exact Or.inr ⟨l, hl, h⟩
      · exact Or.inl h

def unitWeightGenerators (Δ : DerivationDatum M) : Set (M × ℚ) := {p | p.1 ∈ Δ.ideal ∧ p.2 = 1}

lemma recipWithTop_one : recipWithTop (1 : WithTop ℚ) = 1 := by
  show recipWithTop ((1 : ℚ) : WithTop ℚ) = 1
  simp [recipWithTop]

lemma coeffGens_unitWeightGenerators (Δ : DerivationDatum M) (G : Set (Fin Δ.rank → M)) : Δ.coeffGens G (unitWeightGenerators Δ) 1 = unitWeightGenerators Δ := by
  ext ⟨y, e⟩
  simp only [DerivationDatum.coeffGens, unitWeightGenerators, Set.mem_setOf_eq]
  constructor
  · rintro ⟨g, b, m, ⟨hg, hb⟩, hy, he, hpos⟩
    subst hb
    have hm : m = 0 := by
      by_contra hm
      have : (1 : ℚ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
      linarith
    subst hm
    simp only [DerivationDatum.iteratedActions, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨hg, by simpa using he⟩
  · rintro ⟨hy, he⟩
    exact ⟨y, 1, 0, ⟨hy, rfl⟩, by simp [DerivationDatum.iteratedActions], by simp [he], by simp [he]⟩

lemma nextInvariant_of_isLeast (Δ : DerivationDatum M) (G : Set (Fin Δ.rank → M)) (S : Set (M × ℚ)) (q : Ideal M)
    (r : ℚ) (h : IsLeast (Δ.orderRatios G S q) r) : Δ.nextInvariant G S q = r := by
  classical
  unfold DerivationDatum.nextInvariant
  rw [dif_pos ⟨r, h⟩]
  congr 1
  exact IsLeast.unique (Classical.choose_spec (⟨r, h⟩ : ∃ ρ, IsLeast (Δ.orderRatios G S q) ρ)) h

lemma nextInvariant_of_empty (Δ : DerivationDatum M) (G : Set (Fin Δ.rank → M)) (S : Set (M × ℚ)) (q : Ideal M)
    (h : ∀ r, r ∉ Δ.orderRatios G S q) : Δ.nextInvariant G S q = ⊤ := by
  classical
  unfold DerivationDatum.nextInvariant
  rw [dif_neg]
  rintro ⟨r, hr⟩
  exact h r hr.1

lemma mem_rees_of_mem (S : Set (M × ℚ)) (g : M) (e : ℚ) (hg : (g, e) ∈ S) : g ∈ reesOfGens S e :=
  Ideal.subset_span ⟨[(g, e)], by simpa using hg, by simp, by simp⟩

end Foliation.AllRanks.Global.Stages.PresentationInvariant

namespace Foliation.AllRanks.Global.Stages

open Resolution TypeZero Presentation PresentationInvariant MvPolynomial

theorem inv_eq_replicate_of_contacts (hRL2 : AnyUniverse.InvariantIndependentOfContacts.{v}) {M : Type v} [CommRing M] (Δ : DerivationDatum M)
    (hdat : Δ.IsLieDatum) (q : Ideal M) (hqp : q.IsPrime) (hR : Δ.ideal ≤ q) (n : ℕ) (x : Fin n → M)
    (hx : ∀ i, x i ∈ Δ.ideal) (η : Fin n → Fin Δ.rank → M)
    (hη0 : ∀ i l, l ≠ i → Δ.action (η i) (x l) = 0) (hη1 : ∀ i, Δ.action (η i) (x i) ∉ q)
    (hgen : ∀ y ∈ q, ∃ u ∉ q, u * y ∈ Ideal.span (Set.range x)) :
    Δ.invariantAt q = List.replicate n 1 := by
  let fl : ℕ → M := fun j => if h : j < n then x ⟨j, h⟩ else 0
  have hfl : ∀ j (h : j < n), fl j = x ⟨j, h⟩ := fun j h => dif_pos h
  have hflR : ∀ j, j < n → fl j ∈ Δ.ideal := fun j h => by rw [hfl j h]; exact hx _
  have hηG : ∀ j (h : j < n), η ⟨j, h⟩ ∈ Δ.fieldsVanishingOn (contactList fl j) := by
    intro j h y hy
    obtain ⟨l, hl, rfl⟩ := (mem_contactList fl j y).mp hy
    rw [hfl l (lt_trans hl h)]
    apply hη0
    intro he
    have := congrArg Fin.val he
    simp at this
    omega
  have hηdet : ∀ j (h : j < n), Δ.action (η ⟨j, h⟩) (fl j) ∉ q := by
    intro j h
    rw [hfl j h]
    exact hη1 _
  have haN1 : ∀ j, j < n → Δ.nextInvariant (Δ.fieldsVanishingOn (contactList fl j)) (unitWeightGenerators Δ) q = 1 := by
    intro j hj
    rw [nextInvariant_of_isLeast Δ _ _ q 1]
    · rfl
    constructor
    · refine ⟨fl j, 1, 1, ⟨hflR j hj, rfl⟩, ⟨Δ.action (η ⟨j, hj⟩) (fl j), ?_, hηdet j hj⟩, by simp⟩
      exact ⟨η ⟨j, hj⟩, hηG j hj, fl j, rfl, rfl⟩
    · rintro r ⟨g, e, m, ⟨hg, he⟩, ⟨y, hy, hyq⟩, rfl⟩
      simp only at hg he
      subst he
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        simp only [DerivationDatum.iteratedActions, Set.mem_singleton_iff] at hy
        subst hy
        exact absurd (hR hg) hyq
      · have : (1 : ℚ) ≤ m := by exact_mod_cast hm
        simpa using this
  have hspan : Ideal.span (Set.range x) ≤ q := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact hR (hx i)
  have hstab : ∀ θ ∈ Δ.fieldsVanishingOn (contactList fl n), ∀ z ∈ q, Δ.action θ z ∈ q := by
    intro θ hθ z hz
    have hθf : ∀ i, Δ.action θ (x i) = 0 := fun i =>
      hθ _ ((mem_contactList fl n _).mpr ⟨i, i.2, (hfl i i.2).symm⟩)
    have hsp : ∀ w ∈ Ideal.span (Set.range x), Δ.action θ w ∈ Ideal.span (Set.range x) := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem y hy => obtain ⟨i, rfl⟩ := hy; rw [hθf]; exact Ideal.zero_mem _
      | zero => rw [TypeZero.act_zero_right]; exact Ideal.zero_mem _
      | add y z _ _ hy hz => rw [TypeZero.act_add_right]; exact Ideal.add_mem _ hy hz
      | smul c y hy' hy =>
        rw [smul_eq_mul, TypeZero.act_mul_right]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy) (Ideal.mul_mem_right _ _ hy')
    obtain ⟨u, hu, huz⟩ := hgen z hz
    have h1 : Δ.action θ (u * z) ∈ q := hspan (hsp _ huz)
    rw [TypeZero.act_mul_right] at h1
    have h2 : u * Δ.action θ z ∈ q := by
      have := Ideal.sub_mem q h1 (Ideal.mul_mem_right (Δ.action θ u) q hz)
      simpa using this
    exact (hqp.mem_or_mem h2).resolve_left hu
  have haNtop : Δ.nextInvariant (Δ.fieldsVanishingOn (contactList fl n)) (unitWeightGenerators Δ) q = ⊤ := by
    apply nextInvariant_of_empty
    rintro r ⟨g, e, m, ⟨hg, _⟩, ⟨y, hy, hyq⟩, _⟩
    apply hyq
    have : ∀ m' : ℕ, ∀ y' ∈ Δ.iteratedActions (Δ.fieldsVanishingOn (contactList fl n)) g m', y' ∈ q := by
      intro m'
      induction m' with
      | zero =>
        intro y' hy'; simp only [DerivationDatum.iteratedActions, Set.mem_singleton_iff] at hy'; subst hy'; exact hR hg
      | succ m' ih =>
        rintro y' ⟨θ, hθ, z, hz, rfl⟩
        exact hstab θ hθ z (ih z hz)
    exact this m y hy
  have hst : ∀ j, j ≤ n → Δ.stageGens q (contactList fl j) = unitWeightGenerators Δ ∧ Δ.IsContactSystem q (contactList fl j) ∧
      Δ.invariantList q (contactList fl j) = List.replicate j 1 := by
    intro j
    induction j with
    | zero => intro _; exact ⟨rfl, trivial, rfl⟩
    | succ j ih =>
      intro hj
      have hjn : j < n := hj
      obtain ⟨hS, hC, hL⟩ := ih (le_of_lt hjn)
      have haN : Δ.nextStageInvariant q (contactList fl j) = 1 := by
        show Δ.nextInvariant (Δ.fieldsVanishingOn (contactList fl j)) (Δ.stageGens q (contactList fl j)) q = 1
        rw [hS]; exact haN1 j hjn
      refine ⟨?_, ?_, ?_⟩
      · show Δ.coeffGens (Δ.fieldsVanishingOn (contactList fl j)) (Δ.stageGens q (contactList fl j))
          (recipWithTop (Δ.nextInvariant (Δ.fieldsVanishingOn (contactList fl j)) (Δ.stageGens q (contactList fl j)) q)) = unitWeightGenerators Δ
        rw [hS, haN1 j hjn, recipWithTop_one, coeffGens_unitWeightGenerators]
      · refine ⟨hC, by rw [haN]; exact WithTop.one_ne_top, ?_, η ⟨j, hjn⟩, hηG j hjn, hηdet j hjn⟩
        show fl j ∈ reesOfGens (Δ.coeffGens (Δ.fieldsVanishingOn (contactList fl j)) (Δ.stageGens q (contactList fl j)) (recipWithTop (Δ.nextStageInvariant q (contactList fl j))))
          (recipWithTop (Δ.nextStageInvariant q (contactList fl j)))
        rw [haN, hS, recipWithTop_one, coeffGens_unitWeightGenerators]
        exact mem_rees_of_mem _ _ _ ⟨hflR j hjn, rfl⟩
      · show Δ.invariantList q (contactList fl j) ++ [untopOrZero (Δ.nextStageInvariant q (contactList fl j))] = List.replicate (j + 1) 1
        rw [hL, haN, List.replicate_succ']
        rfl
  obtain ⟨hSn, hCn, hLn⟩ := hst n le_rfl
  have hrun : Δ.IsCompleteContactSystem q (contactList fl n) := by
    refine ⟨hCn, ?_⟩
    show Δ.nextInvariant (Δ.fieldsVanishingOn (contactList fl n)) (Δ.stageGens q (contactList fl n)) q = ⊤
    rw [hSn]; exact haNtop
  have := ((hRL2 Δ q hdat hqp hR).2 _ hrun).1
  rw [this, hLn]

theorem presentationInvAllOnes_of_invariantIndependentOfContacts (hRL2 : AnyUniverse.InvariantIndependentOfContacts.{v}) : PresentationInvAllOnes.{v} := by
  intro A B _ _ _ ρ n δ cT pi b hP D0 hD f hf hdet hgen
  haveI := hP.isDomain_target
  have hqp : (presentationKer (A := A) b).IsPrime := RingHom.ker_isPrime _
  have hdat := presentationDatum_isLieDatum hP hD

  have hpd : ∀ k g, D0 (Fin.natAdd ρ k) g = pderiv k g := by
    intro k g
    have := mvPolynomial_derivation_eq_zero (D0 (Fin.natAdd ρ k) - (pderiv k).restrictScalars ℤ)
      (fun x => by simp [hD.2.2.1]) (fun j => by
        rw [Derivation.sub_apply, hD.2.2.2, Derivation.coe_restrictScalars, pderiv_X, Pi.single_apply]
        by_cases h : k = j
        · subst h; simp
        · simp [h, Ne.symm h]) g
    rw [Derivation.sub_apply, sub_eq_zero] at this
    exact this
  let J : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) A) := Matrix.of fun i j => pderiv j (f i)
  let η : Fin n → Fin (presentationDatum cT D0 b).rank → MvPolynomial (Fin n) A := fun i =>
    Fin.addCases (fun _ => 0) (fun k => J.adjugate k i)
  have hact : ∀ i g, (presentationDatum cT D0 b).action (η i) g = ∑ k, J.adjugate k i * pderiv k g := by
    intro i g
    show ∑ l : Fin (ρ + n), η i l * D0 l g = _
    rw [Fin.sum_univ_add]
    simp only [η, Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero, zero_add,
      hpd]
  have hηf : ∀ i l, (presentationDatum cT D0 b).action (η i) (f l) = if l = i then J.det else 0 := by
    intro i l
    rw [hact]
    have h := congrFun (congrFun (Matrix.mul_adjugate J) l) i
    rw [Matrix.mul_apply] at h
    simp only [J, Matrix.of_apply] at h
    rw [show (∑ k, J.adjugate k i * pderiv k (f l)) = ∑ k, pderiv k (f l) * J.adjugate k i from
      Finset.sum_congr rfl (fun k _ => mul_comm _ _), h]
    rw [Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp [J]
  refine inv_eq_replicate_of_contacts hRL2 (presentationDatum cT D0 b) hdat (presentationKer b) hqp le_rfl n f hf η
    (fun i l hl => by rw [hηf, if_neg hl]) (fun i => by rw [hηf, if_pos rfl]; exact hdet) hgen

end Foliation.AllRanks.Global.Stages

end

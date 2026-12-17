import Foliation.Curves.Local.Derivations.LocalDerivationStatements
import Foliation.Curves.Local.BoundedCase.CotangentBlockForm

universe u

namespace Foliation.Curves.Local.BoundedCase

open Derivations IsLocalRing

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {F : MonomialFrame K}

section General

lemma subset_henselizationIn (C : Set Ω) : C ⊆ (henselizationIn k C : Set Ω) := by
  intro x hx
  simp only [henselizationIn, SetLike.mem_coe, Algebra.mem_sInf]
  rintro H ⟨hC, -⟩
  exact hC hx

lemma henselizationIn_le_of_subset_henselizationIn {C C' : Set Ω} (h : C ⊆ (henselizationIn k C' : Set Ω)) : henselizationIn k C ≤ henselizationIn k C' := by
  intro x hx
  have hle : ∀ H ∈ {H : Subalgebra k Ω | C' ⊆ H ∧ IsDominatedHenselianSubring H}, henselizationIn k C' ≤ H :=
    fun H hH => sInf_le hH
  simp only [henselizationIn, Algebra.mem_sInf] at hx ⊢
  rintro H ⟨hC', hH⟩
  exact hx H ⟨h.trans (hle H ⟨hC', hH⟩), hH⟩

lemma mem_maximalIdeal_iff_norm_lt_one_of_isDominatedHenselianSubring {R : Subalgebra k Ω} [IsLocalRing R] (hH : IsDominatedHenselianSubring R) (s : R) :
    s ∈ maximalIdeal R ↔ ‖(s : Ω)‖ < 1 := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hs
    by_contra hn
    have h1 : ‖(s : Ω)‖ = 1 := le_antisymm (hH.1.1 _ s.2) (not_lt.mp hn)
    apply hs
    have hs0 : (s : Ω) ≠ 0 := by
      intro h; rw [h, norm_zero] at h1; exact zero_ne_one h1
    refine IsUnit.of_mul_eq_one (⟨(s : Ω)⁻¹, hH.1.2 _ s.2 h1⟩ : R) ?_
    apply Subtype.ext
    simp [hs0]
  · rintro hs ⟨v, hv⟩
    have h1 := congrArg (fun z : R => ‖(z : Ω)‖) v.mul_inv
    simp only [Subalgebra.coe_mul, norm_mul, OneMemClass.coe_one, norm_one] at h1
    rw [hv] at h1
    have h2 := hH.1.1 _ ((v⁻¹ : Rˣ) : R).2
    nlinarith [norm_nonneg (s : Ω), norm_nonneg (((v⁻¹ : Rˣ) : R) : Ω)]

lemma add_mem_normLtOneInSubalgebra {R : Subalgebra k Ω} [IsLocalRing R] (hH : IsDominatedHenselianSubring R) {a b : Ω}
    (ha : a ∈ normLtOneInSubalgebra R) (hb : b ∈ normLtOneInSubalgebra R) : a + b ∈ normLtOneInSubalgebra R := by
  refine ⟨R.add_mem ha.1 hb.1, ?_⟩
  have := (maximalIdeal R).add_mem ((mem_maximalIdeal_iff_norm_lt_one_of_isDominatedHenselianSubring hH ⟨a, ha.1⟩).mpr ha.2)
    ((mem_maximalIdeal_iff_norm_lt_one_of_isDominatedHenselianSubring hH ⟨b, hb.1⟩).mpr hb.2)
  exact (mem_maximalIdeal_iff_norm_lt_one_of_isDominatedHenselianSubring hH _).mp this

lemma mul_mem_normLtOneInSubalgebra {R : Subalgebra k Ω} (hH : IsDominatedHenselianSubring R) {a b : Ω} (ha : a ∈ R)
    (hb : b ∈ normLtOneInSubalgebra R) : a * b ∈ normLtOneInSubalgebra R :=
  ⟨R.mul_mem ha hb.1, by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hH.1.1 a ha)) hb.2⟩

lemma sum_mem_normLtOneInSubalgebra {R : Subalgebra k Ω} [IsLocalRing R] (hH : IsDominatedHenselianSubring R) {ι : Type*}
    (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, f i ∈ normLtOneInSubalgebra R) : ∑ i ∈ s, f i ∈ normLtOneInSubalgebra R :=
  Finset.sum_induction _ (· ∈ normLtOneInSubalgebra R) (fun _ _ => add_mem_normLtOneInSubalgebra hH) ⟨R.zero_mem, by simp⟩ h

section Restr
variable (R : Subalgebra k Ω) (L : IntermediateField k Ω) (hRL : ∀ s ∈ R, s ∈ L)
  (θ : Derivation k L L) (hθ : ∀ s : L, (s : Ω) ∈ R → ((θ s : L) : Ω) ∈ R)

noncomputable def restrictDerivationToSubring : Derivation k R R :=
  Derivation.mk'
    { toFun := fun s => ⟨((θ ⟨s, hRL s s.2⟩ : L) : Ω), hθ _ s.2⟩
      map_add' := fun a b => by
        apply Subtype.ext
        simp only [Subalgebra.coe_add]
        rw [← IntermediateField.coe_add, ← map_add]
        rfl
      map_smul' := fun r a => by
        apply Subtype.ext
        simp only [Subalgebra.coe_smul, RingHom.id_apply]
        rw [← IntermediateField.coe_smul, ← Derivation.map_smul]
        rfl }
    (fun a b => by
      apply Subtype.ext
      show ((θ (⟨a, hRL _ a.2⟩ * ⟨b, hRL _ b.2⟩) : L) : Ω) =
        (a : Ω) * ((θ ⟨b, hRL _ b.2⟩ : L) : Ω) + (b : Ω) * ((θ ⟨a, hRL _ a.2⟩ : L) : Ω)
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, IntermediateField.coe_add, IntermediateField.coe_mul])

lemma restrictDerivation_apply' (s : R) :
    ((restrictDerivationToSubring R L hRL θ hθ s : R) : Ω) = ((θ ⟨s, hRL s s.2⟩ : L) : Ω) := rfl

lemma restrictDerivation_iterate_apply (n : ℕ) (s : R) :
    ((((⇑(restrictDerivationToSubring R L hRL θ hθ))^[n] s : R)) : Ω) = ((((⇑θ)^[n] ⟨s, hRL s s.2⟩ : L)) : Ω) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', restrictDerivation_apply']
    congr 2
    exact Subtype.ext ih

end Restr

lemma derivation_pow_eq_of_eq_mul {A : Type*} [CommRing A] [Algebra k A] (E : Derivation k A A) (y w : A)
    (h : E y = w * y) (n : ℕ) : E (y ^ n) = ((n : A) * w) * y ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Derivation.leibniz, ih, h, smul_eq_mul, smul_eq_mul]
    push_cast
    ring

lemma derivation_prod_pow_eq_of_eq_mul {A : Type*} [CommRing A] [Algebra k A] (E : Derivation k A A) {ι : Type*}
    (s : Finset ι) (y w : ι → A) (n : ι → ℕ) (hE : ∀ i ∈ s, E (y i) = w i * y i) :
    E (∏ i ∈ s, y i ^ n i) = (∑ i ∈ s, (n i : A) * w i) * ∏ i ∈ s, y i ^ n i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz,
      ih (fun i hi => hE i (Finset.mem_insert_of_mem hi)),
      derivation_pow_eq_of_eq_mul E (y a) (w a) (hE a (Finset.mem_insert_self a s)), smul_eq_mul, smul_eq_mul]
    ring

lemma sum_smul_derivation_apply {A : Type*} [CommRing A] [Algebra k A] {ι : Type*} (s : Finset ι)
    (g : ι → A) (E : ι → Derivation k A A) (a : A) :
    (∑ i ∈ s, g i • E i) a = ∑ i ∈ s, g i * E i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, Derivation.add_apply, Derivation.smul_apply,
      ih, smul_eq_mul]

end General

section Charts
variable {T : BlockTower Ω}

lemma R_succ_eq_henselizationIn (c : TowerChart F T) (j : ℕ) : c.stageRing (j + 1) = if h : j < T.numBlocks then
    henselizationIn k ((c.stageRing j : Set Ω) ∪ Set.range (fun t => c.normalizedCoord ⟨⟨j, h⟩, t⟩)) else c.stageRing j := rfl

lemma R_le_R_succ (c : TowerChart F T) (j : ℕ) : c.stageRing j ≤ c.stageRing (j + 1) := by
  rw [R_succ_eq_henselizationIn]
  split_ifs
  · exact fun x hx => subset_henselizationIn _ (Or.inl hx)
  · exact le_rfl

lemma monotone_R (c : TowerChart F T) : Monotone c.stageRing := monotone_nat_of_le_succ (R_le_R_succ c)

lemma xp_mem_R (c : TowerChart F T) (i : Fin F.valueRank) (j : ℕ) : c.monomial i ∈ c.stageRing j :=
  monotone_R c (Nat.zero_le j) (subset_henselizationIn _ (Or.inr ⟨i, rfl⟩))

lemma u_mem_R_top (c : TowerChart F T) (p : T.Index) : c.normalizedCoord p ∈ c.stageRing T.numBlocks := by
  have h1 : c.normalizedCoord p ∈ c.stageRing (p.1.val + 1) := by
    rw [R_succ_eq_henselizationIn, dif_pos p.1.isLt]
    exact subset_henselizationIn _ (Or.inr ⟨p.2, rfl⟩)
  exact monotone_R c (Nat.succ_le_of_lt p.1.isLt) h1

lemma xpow_zero (hF : F.IsMonomialFrame) : F.valuePow 0 = 1 := by
  have h := hF.valuePow_add 0 (zero_mem _) 0 (zero_mem _)
  rw [add_zero] at h
  exact mul_left_cancel₀ (hF.valuePow_ne_zero 0 (zero_mem _)) (h.symm.trans (mul_one _).symm)

lemma natCast_mul_mem_divisibleValueGroup {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) (n : ℕ) : (n : ℝ) * γ ∈ divisibleValueGroup K := by
  rw [← nsmul_eq_mul]; exact nsmul_mem hγ n

lemma xpow_natCast_mul (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) (n : ℕ) :
    F.valuePow ((n : ℝ) * γ) = F.valuePow γ ^ n := by
  induction n with
  | zero => simp [xpow_zero hF]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, hF.valuePow_add _ (natCast_mul_mem_divisibleValueGroup hγ n) _ hγ, ih, pow_succ]

lemma xpow_sum_natCast_mul (hF : F.IsMonomialFrame) {ι : Type*} (s : Finset ι) (n : ι → ℕ) (γ : ι → ℝ)
    (hγ : ∀ i, γ i ∈ divisibleValueGroup K) :
    F.valuePow (∑ i ∈ s, (n i : ℝ) * γ i) = ∏ i ∈ s, F.valuePow (γ i) ^ n i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [xpow_zero hF]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      hF.valuePow_add _ (natCast_mul_mem_divisibleValueGroup (hγ a) _) _ (Submodule.sum_mem _ fun i _ => natCast_mul_mem_divisibleValueGroup (hγ i) _),
      ih, xpow_natCast_mul hF (hγ a)]

lemma u_eq_of_a_eq_of_rho_eq {c c' : TowerChart F T} (ha : c.center = c'.center) (hrho : c.radius = c'.radius) : c.normalizedCoord = c'.normalizedCoord := by
  funext p; simp only [TowerChart.normalizedCoord, ha, hrho]

lemma coord_inr_eq_of_a_eq_of_rho_eq {c c' : TowerChart F T} (ha : c.center = c'.center) (hrho : c.radius = c'.radius)
    (e : Fin F.residueTrdeg ⊕ T.Index) : c.coord (.inr e) = c'.coord (.inr e) := by
  cases e with
  | inl t => rfl
  | inr p => simp only [TowerChart.coord, u_eq_of_a_eq_of_rho_eq ha hrho]

lemma xp_eq_prod_pow_of_gam_eq_sum (hF : F.IsMonomialFrame) {c c' : TowerChart F T} (hc' : c'.IsTowerChart)
    {M : Matrix (Fin F.valueRank) (Fin F.valueRank) ℕ} (hgam : ∀ j, c.exponent j = ∑ i, (M j i : ℝ) * c'.exponent i)
    (j : Fin F.valueRank) : c.monomial j = ∏ i, c'.monomial i ^ M j i := by
  show F.valuePow (c.exponent j) = ∏ i, F.valuePow (c'.exponent i) ^ M j i
  rw [hgam j]
  exact xpow_sum_natCast_mul hF _ _ _ hc'.isBaseChart.exponent_mem

structure TopLevelRegularity (c : TowerChart F T) : Prop where
  subset_normLeOneIn : (c.stageRing T.numBlocks : Set Ω) ⊆ normLeOneIn (T.stageField F T.numBlocks)
  isHensIn : IsDominatedHenselianSubring (c.stageRing T.numBlocks)
  isNoetherianRing : IsNoetherianRing (c.stageRing T.numBlocks)
  isLocalRing : IsLocalRing (c.stageRing T.numBlocks)
  norm_lt_one_iff_mem_span_xp_u : ∀ s : c.stageRing T.numBlocks, ‖(s : Ω)‖ < 1 ↔ s ∈ Ideal.span {s' : c.stageRing T.numBlocks | (∃ i, (s' : Ω) = c.monomial i) ∨
                                    ∃ p : T.Index, p.1.val < T.numBlocks ∧ (s' : Ω) = c.normalizedCoord p}
  ringKrullDim_eq : ringKrullDim (c.stageRing T.numBlocks) =
    ((F.valueRank + Fintype.card {p : T.Index // p.1.val < T.numBlocks} : ℕ) : WithBot ℕ∞)
  kap_subset : (c.residueField : Set Ω) ⊆ c.stageRing T.numBlocks
  exists_mem_kap_norm_sub_lt_one : ∀ h ∈ c.stageRing T.numBlocks, ∃ κ ∈ c.residueField, ‖h - κ‖ < 1

lemma topLevelRegularity_of_isChart (h7 : ChartRingsRegularHenselisation K F) (hT : T.IsBlockTower F) (c : TowerChart F T) (hc : c.IsTowerChart) :
    TopLevelRegularity c := by
  obtain ⟨-, h⟩ := h7 T hT c hc
  obtain ⟨h1, h2, -, h4, h5, -, -, h8, h9, h10, h11, -, -⟩ := h T.numBlocks le_rfl
  exact ⟨h1, h2, h4, h5, h8, h9, h10, h11⟩

lemma isBasisDerivation_basisDerivation (h10 : ChartDerivationLatticeBasis K F) (hT : T.IsBlockTower F) (c : TowerChart F T) (hc : c.IsTowerChart)
    (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) : c.IsBasisDerivation e (c.basisDerivation e) := by
  have hex : ∃ θ, c.IsBasisDerivation e θ := ((h10 T hT c hc).1 e).exists
  unfold TowerChart.basisDerivation
  rw [dif_pos hex]
  exact hex.choose_spec

lemma eq_basisDerivation_of_isBasisDerivation (h10 : ChartDerivationLatticeBasis K F) (hT : T.IsBlockTower F) (c : TowerChart F T) (hc : c.IsTowerChart)
    (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) {θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)}
    (h : c.IsBasisDerivation e θ) : θ = c.basisDerivation e :=
  ((h10 T hT c hc).1 e).unique h (isBasisDerivation_basisDerivation h10 hT c hc e)

lemma basisDerivation_mem_Lam (h10 : ChartDerivationLatticeBasis K F) (hT : T.IsBlockTower F) (c : TowerChart F T) (hc : c.IsTowerChart)
    (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) : c.basisDerivation e ∈ c.logDerivations := (h10 T hT c hc).2.1 e

lemma zero_mem_Lam (c : TowerChart F T) : (0 : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) ∈ c.logDerivations :=
  ⟨fun s _ => by simp, fun i s _ => ⟨0, zero_mem _, by simp⟩⟩

lemma add_mem_Lam (c : TowerChart F T) {θ θ' : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)} (h : θ ∈ c.logDerivations)
    (h' : θ' ∈ c.logDerivations) : θ + θ' ∈ c.logDerivations := by
  refine ⟨fun s hs => ?_, fun i s hs => ?_⟩
  · simp only [Derivation.add_apply, IntermediateField.coe_add]
    exact add_mem (h.1 s hs) (h'.1 s hs)
  · obtain ⟨g, hg, e⟩ := h.2 i s hs
    obtain ⟨g', hg', e'⟩ := h'.2 i s hs
    exact ⟨g + g', add_mem hg hg', by
      simp only [Derivation.add_apply, IntermediateField.coe_add, e, e']; ring⟩

lemma smul_mem_Lam (c : TowerChart F T) {θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)} (g : T.stageField F T.numBlocks)
    (hg : (g : Ω) ∈ c.stageRing T.numBlocks) (h : θ ∈ c.logDerivations) : g • θ ∈ c.logDerivations := by
  refine ⟨fun s hs => ?_, fun i s hs => ?_⟩
  · simp only [Derivation.smul_apply, smul_eq_mul, IntermediateField.coe_mul]
    exact mul_mem hg (h.1 s hs)
  · obtain ⟨g', hg', e⟩ := h.2 i s hs
    exact ⟨g * g', mul_mem hg hg', by
      simp only [Derivation.smul_apply, smul_eq_mul, IntermediateField.coe_mul, e]; ring⟩

lemma sum_smul_mem_Lam (c : TowerChart F T) {ι : Type*} (s : Finset ι) (g : ι → T.stageField F T.numBlocks)
    (W : ι → Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) (hg : ∀ i ∈ s, (g i : Ω) ∈ c.stageRing T.numBlocks)
    (hW : ∀ i ∈ s, W i ∈ c.logDerivations) : ∑ i ∈ s, g i • W i ∈ c.logDerivations := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_Lam c
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_mem_Lam c (smul_mem_Lam c _ (hg a (Finset.mem_insert_self a s)) (hW a (Finset.mem_insert_self a s)))
      (ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)) (fun i hi => hW i (Finset.mem_insert_of_mem hi)))

end Charts

section Refine
variable {T : BlockTower Ω}

theorem R_le_R_of_baseRefinement (hS : IsStandardFramedSetup K F) (c c' : TowerChart F T) (hc' : c'.IsTowerChart)
    (ha : c.center = c'.center) (hrho : c.radius = c'.radius) (hkap : c.residueField = c'.residueField)
    (M : Matrix (Fin F.valueRank) (Fin F.valueRank) ℕ) (hgam : ∀ j, c.exponent j = ∑ i, (M j i : ℝ) * c'.exponent i) :
    ∀ j, c.stageRing j ≤ c'.stageRing j := by
  intro j
  induction j with
  | zero =>
    show henselizationIn k ((c.residueField : Set Ω) ∪ Set.range c.toBaseChart.monomial) ≤
      henselizationIn k ((c'.residueField : Set Ω) ∪ Set.range c'.toBaseChart.monomial)
    apply henselizationIn_le_of_subset_henselizationIn
    rintro x (hx | ⟨j, rfl⟩)
    · exact subset_henselizationIn _ (Or.inl (hkap ▸ hx))
    · show c.monomial j ∈ c'.stageRing 0
      rw [xp_eq_prod_pow_of_gam_eq_sum hS.2 hc' hgam j]
      exact Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (xp_mem_R c' i 0) _
  | succ j ih =>
    rw [R_succ_eq_henselizationIn, R_succ_eq_henselizationIn]
    split_ifs with h
    · apply henselizationIn_le_of_subset_henselizationIn
      rintro x (hx | ⟨t, rfl⟩)
      · exact subset_henselizationIn _ (Or.inl (ih hx))
      · exact subset_henselizationIn _ (Or.inr ⟨t, by rw [u_eq_of_a_eq_of_rho_eq ha hrho]⟩)
    · exact ih

lemma Lat_le_Lat_of_gam_eq_sum {c c' : TowerChart F T} {M : Matrix (Fin F.valueRank) (Fin F.valueRank) ℕ}
    (hgam : ∀ j, c.exponent j = ∑ i, (M j i : ℝ) * c'.exponent i) : c.lattice ≤ c'.lattice := by
  show AddSubgroup.closure (Set.range c.toBaseChart.exponent) ≤ AddSubgroup.closure (Set.range c'.toBaseChart.exponent)
  rw [AddSubgroup.closure_le]
  rintro _ ⟨j, rfl⟩
  show c.exponent j ∈ _
  rw [hgam j]
  exact AddSubgroup.sum_mem _ fun i _ => by
    rw [← nsmul_eq_mul]; exact AddSubgroup.nsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) _

noncomputable abbrev natMatrixInvRat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  (M.map (Nat.cast : ℕ → ℚ))⁻¹

lemma sum_mul_natMatrixInvRat_eq_ite {A : Type*} [CommRing A] [Algebra k A] [CharZero k] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℕ} (hM : (M.map (Nat.cast : ℕ → ℚ)).det ≠ 0) (l j : Fin n) :
    ∑ i, (M l i : A) * algebraMap k A ((natMatrixInvRat M i j : ℚ) : k) = if l = j then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM)) l) j
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply] at h
  have h2 := congrArg (fun q : ℚ => algebraMap k A (q : k)) h
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, map_sum, map_mul, map_natCast] at h2
  rw [h2]
  split_ifs <;> simp

lemma sum_natMatrixInvRat_mul_eq_ite {A : Type*} [CommRing A] [Algebra k A] [CharZero k] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℕ} (hM : (M.map (Nat.cast : ℕ → ℚ)).det ≠ 0) (i l : Fin n) :
    ∑ j, algebraMap k A ((natMatrixInvRat M i j : ℚ) : k) * (M j l : A) = if i = l then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM)) i) l
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply] at h
  have h2 := congrArg (fun q : ℚ => algebraMap k A (q : k)) h
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, map_sum, map_mul, map_natCast] at h2
  rw [h2]
  split_ifs <;> simp

lemma det_map_rat_ne_zero_of_isUnit_det_int {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ)
    (hM : IsUnit (M.map (Nat.cast : ℕ → ℤ)).det) : (M.map (Nat.cast : ℕ → ℚ)).det ≠ 0 := by
  have h : M.map (Nat.cast : ℕ → ℚ) = (Int.castRingHom ℚ).mapMatrix (M.map (Nat.cast : ℕ → ℤ)) := by
    ext i j; simp
  rw [h, ← RingHom.map_det]
  rcases Int.isUnit_iff.mp hM with h1 | h1 <;> simp [h1]

lemma isUnit_of_isUnit_inclusion_of_isDominatedHenselianSubring {R R' : Subalgebra k Ω} (hR : IsDominatedHenselianSubring R) (hR' : IsDominatedHenselianSubring R') (hle : R ≤ R')
    (a : R) (h : IsUnit (Subalgebra.inclusion hle a)) : IsUnit a := by
  obtain ⟨v, hv⟩ := h
  have h1 := congrArg (fun z : R' => ‖(z : Ω)‖) v.mul_inv
  simp only [Subalgebra.coe_mul, norm_mul, OneMemClass.coe_one, norm_one] at h1
  rw [hv, Subalgebra.coe_inclusion] at h1
  have h2 := hR'.1.1 _ ((v⁻¹ : R'ˣ) : R').2
  have h3 := hR.1.1 _ a.2
  have ha1 : ‖(a : Ω)‖ = 1 :=
    le_antisymm h3 (by nlinarith [norm_nonneg (a : Ω), norm_nonneg (((v⁻¹ : R'ˣ) : R') : Ω)])
  have ha0 : (a : Ω) ≠ 0 := by
    intro h; rw [h, norm_zero] at ha1; exact zero_ne_one ha1
  refine IsUnit.of_mul_eq_one (⟨(a : Ω)⁻¹, hR.1.2 _ a.2 ha1⟩ : R) ?_
  apply Subtype.ext
  simp [ha0]

structure IsBaseRefinement (K : IntermediateField k Ω) (F : MonomialFrame K) (T : BlockTower Ω) (c c' : TowerChart F T)
    (M : Matrix (Fin F.valueRank) (Fin F.valueRank) ℕ) : Prop where
  isStandardFramedSetup_holds : IsStandardFramedSetup K F
  chartRingsRegularHenselisation_holds : ChartRingsRegularHenselisation K F
  chartDerivationLatticeBasis_holds : ChartDerivationLatticeBasis K F
  isTower : T.IsBlockTower F
  isChart_left : c.IsTowerChart
  isChart_right : c'.IsTowerChart
  a_eq : c.center = c'.center
  rho_eq : c.radius = c'.radius
  kap_eq : c.residueField = c'.residueField
  det_map_rat_ne_zero : (M.map (Nat.cast : ℕ → ℚ)).det ≠ 0
  gam_eq_sum : ∀ j, c.exponent j = ∑ i, (M j i : ℝ) * c'.exponent i

end Refine

namespace IsBaseRefinement
variable {T : BlockTower Ω} {c c' : TowerChart F T} {M : Matrix (Fin F.valueRank) (Fin F.valueRank) ℕ}
  (H : IsBaseRefinement K F T c c' M)
include H

lemma R_le_R : ∀ j, c.stageRing j ≤ c'.stageRing j := R_le_R_of_baseRefinement H.isStandardFramedSetup_holds c c' H.isChart_right H.a_eq H.rho_eq H.kap_eq M H.gam_eq_sum

lemma xp_right_mem_L (i : Fin F.valueRank) : c'.monomial i ∈ T.stageField F T.numBlocks :=
  ((topLevelRegularity_of_isChart H.chartRingsRegularHenselisation_holds H.isTower c' H.isChart_right).subset_normLeOneIn (xp_mem_R c' i T.numBlocks)).1

noncomputable def xpRight (i : Fin F.valueRank) : T.stageField F T.numBlocks := ⟨c'.monomial i, H.xp_right_mem_L i⟩

lemma eq_prod_xpRight_pow (l : Fin F.valueRank) (s : T.stageField F T.numBlocks) (hs : (s : Ω) = c.monomial l) :
    s = ∏ i, H.xpRight i ^ M l i := by
  apply Subtype.ext
  rw [hs, xp_eq_prod_pow_of_gam_eq_sum H.isStandardFramedSetup_holds.2 H.isChart_right H.gam_eq_sum l,
    show ((∏ i, H.xpRight i ^ M l i : T.stageField F T.numBlocks) : Ω) = (T.stageField F T.numBlocks).val (∏ i, H.xpRight i ^ M l i) from rfl,
    map_prod]
  simp only [map_pow]
  rfl

lemma basisDerivation_right_xpRight (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) (m : Fin F.valueRank) :
    c'.basisDerivation e (H.xpRight m) = (if e = .inl m then 1 else 0) * H.xpRight m := by
  apply Subtype.ext
  rw [isBasisDerivation_basisDerivation H.chartDerivationLatticeBasis_holds H.isTower c' H.isChart_right e (.inl m) (H.xpRight m) rfl]
  by_cases h : e = .inl m
  · subst h; simp [xpRight, TowerChart.coord]
  · simp [h]

lemma basisDerivation_right_of_eq_xp_left (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) (l : Fin F.valueRank) (s : T.stageField F T.numBlocks)
    (hs : (s : Ω) = c.monomial l) :
    c'.basisDerivation e s = (∑ i, (M l i : T.stageField F T.numBlocks) * (if e = .inl i then 1 else 0)) * s := by
  rw [H.eq_prod_xpRight_pow l s hs]
  exact derivation_prod_pow_eq_of_eq_mul _ _ _ _ _ (fun m _ => H.basisDerivation_right_xpRight e m)

lemma basisDerivation_left_inl_eq_sum (j : Fin F.valueRank) : c.basisDerivation (.inl j) =
    ∑ i, algebraMap k (T.stageField F T.numBlocks) ((natMatrixInvRat M i j : ℚ) : k) • c'.basisDerivation (.inl i) := by
  have : CharZero k := H.isStandardFramedSetup_holds.1.1
  symm
  apply eq_basisDerivation_of_isBasisDerivation H.chartDerivationLatticeBasis_holds H.isTower c H.isChart_left
  intro e' s hs
  rw [sum_smul_derivation_apply]
  cases e' with
  | inl l =>
    have hE : ∀ i, c'.basisDerivation (.inl i) s = (M l i : T.stageField F T.numBlocks) * s := by
      intro i
      rw [H.basisDerivation_right_of_eq_xp_left (.inl i) l s hs]
      congr 1
      simp
    simp_rw [hE]
    have hsum : ∑ i, algebraMap k (T.stageField F T.numBlocks) ((natMatrixInvRat M i j : ℚ) : k) * ((M l i : T.stageField F T.numBlocks) * s) =
        (if l = j then 1 else 0) * s := by
      rw [← sum_mul_natMatrixInvRat_eq_ite (k := k) (A := T.stageField F T.numBlocks) H.det_map_rat_ne_zero l j, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum]
    by_cases hlj : l = j
    · subst hlj; simp [hs, TowerChart.coord]
    · have hne : (Sum.inl j : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) ≠ Sum.inl l :=
        fun h => hlj (Sum.inl_injective h).symm
      simp [hlj, hne]
  | inr e2 =>
    have hE : ∀ i, c'.basisDerivation (.inl i) s = 0 := by
      intro i
      apply Subtype.ext
      rw [isBasisDerivation_basisDerivation H.chartDerivationLatticeBasis_holds H.isTower c' H.isChart_right (.inl i) (.inr e2) s
        (hs.trans (coord_inr_eq_of_a_eq_of_rho_eq H.a_eq H.rho_eq e2))]
      simp
    simp [hE]

lemma basisDerivation_left_inr_eq (e : Fin F.residueTrdeg ⊕ T.Index) : c.basisDerivation (.inr e) = c'.basisDerivation (.inr e) := by
  symm
  apply eq_basisDerivation_of_isBasisDerivation H.chartDerivationLatticeBasis_holds H.isTower c H.isChart_left
  intro e' s hs
  cases e' with
  | inl l =>
    rw [H.basisDerivation_right_of_eq_xp_left (.inr e) l s hs]
    simp
  | inr e2 =>
    rw [isBasisDerivation_basisDerivation H.chartDerivationLatticeBasis_holds H.isTower c' H.isChart_right (.inr e) (.inr e2) s
      (hs.trans (coord_inr_eq_of_a_eq_of_rho_eq H.a_eq H.rho_eq e2))]
    simp

lemma basisDerivation_right_inl_eq_sum (i : Fin F.valueRank) : c'.basisDerivation (.inl i) = ∑ j, (M j i : T.stageField F T.numBlocks) • c.basisDerivation (.inl j) := by
  have : CharZero k := H.isStandardFramedSetup_holds.1.1
  simp_rw [H.basisDerivation_left_inl_eq_sum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have hc : ∀ l, ∑ j, (M j i : T.stageField F T.numBlocks) * algebraMap k (T.stageField F T.numBlocks) ((natMatrixInvRat M l j : ℚ) : k) =
      if l = i then 1 else 0 := by
    intro l
    rw [← sum_natMatrixInvRat_mul_eq_ite (k := k) (A := T.stageField F T.numBlocks) H.det_map_rat_ne_zero l i]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  simp_rw [hc, ite_smul, one_smul, zero_smul]
  simp

end IsBaseRefinement

namespace IsBaseRefinement
variable {T : BlockTower Ω} {c c' : TowerChart F T} {M : Matrix (Fin F.valueRank) (Fin F.valueRank) ℕ}
  (H : IsBaseRefinement K F T c c' M)
include H

lemma Lam_left_subset_Lam_right : c.logDerivations ⊆ c'.logDerivations := by
  intro V hV
  obtain ⟨g, hg, rfl⟩ := (H.chartDerivationLatticeBasis_holds T H.isTower c H.isChart_left).2.2.1 V hV
  refine sum_smul_mem_Lam c' _ _ _ (fun e _ => H.R_le_R T.numBlocks (hg e)) (fun e _ => ?_)
  cases e with
  | inl j =>
    rw [H.basisDerivation_left_inl_eq_sum j]
    exact sum_smul_mem_Lam c' _ _ _ (fun i _ => Subalgebra.algebraMap_mem _ _)
      (fun i _ => basisDerivation_mem_Lam H.chartDerivationLatticeBasis_holds H.isTower c' H.isChart_right _)
  | inr e =>
    rw [H.basisDerivation_left_inr_eq e]
    exact basisDerivation_mem_Lam H.chartDerivationLatticeBasis_holds H.isTower c' H.isChart_right _

lemma exists_sum_basisDerivation_left_of_mem_Lam_right (θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) (hθ : θ ∈ c'.logDerivations) :
    ∃ g : (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) → T.stageField F T.numBlocks, (∀ e, (g e : Ω) ∈ c'.stageRing T.numBlocks) ∧
      θ = ∑ e, g e • c.basisDerivation e := by
  obtain ⟨g', hg', rfl⟩ := (H.chartDerivationLatticeBasis_holds T H.isTower c' H.isChart_right).2.2.1 θ hθ
  refine ⟨Sum.elim (fun j => ∑ i, g' (.inl i) * (M j i : T.stageField F T.numBlocks)) (fun e => g' (.inr e)),
    fun e => ?_, ?_⟩
  · cases e with
    | inl j =>
      show ((∑ i, g' (.inl i) * (M j i : T.stageField F T.numBlocks) : T.stageField F T.numBlocks) : Ω) ∈ c'.stageRing T.numBlocks
      rw [show ((∑ i, g' (.inl i) * (M j i : T.stageField F T.numBlocks) : T.stageField F T.numBlocks) : Ω) =
        (T.stageField F T.numBlocks).val (∑ i, g' (.inl i) * (M j i : T.stageField F T.numBlocks)) from rfl, map_sum]
      refine Subalgebra.sum_mem _ fun i _ => ?_
      rw [map_mul, map_natCast]
      exact Subalgebra.mul_mem _ (hg' _) (Subalgebra.natCast_mem _ _)
    | inr e => exact hg' _
  · have e1 : ∑ e, g' e • c'.basisDerivation e = ∑ i, g' (.inl i) • c'.basisDerivation (.inl i) +
        ∑ e, g' (.inr e) • c'.basisDerivation (.inr e) := Fintype.sum_sum_type _
    have e2 : ∑ e, (Sum.elim (fun j => ∑ i, g' (.inl i) * (M j i : T.stageField F T.numBlocks))
        (fun e => g' (.inr e)) e) • c.basisDerivation e =
        ∑ j, (∑ i, g' (.inl i) * (M j i : T.stageField F T.numBlocks)) • c.basisDerivation (.inl j) +
        ∑ e, g' (.inr e) • c.basisDerivation (.inr e) := Fintype.sum_sum_type _
    rw [e1, e2]
    congr 1
    · simp only [H.basisDerivation_right_inl_eq_sum, Finset.smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm
    · exact Finset.sum_congr rfl fun e _ => by rw [H.basisDerivation_left_inr_eq]

end IsBaseRefinement

section Good
variable {T : BlockTower Ω}

def IsNilpotentOnCotangent (c : TowerChart F T) (θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) : Prop :=
  ∃ n : ℕ, ∀ s : T.stageField F T.numBlocks, (s : Ω) ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks) →
    ((((⇑θ)^[n] s : T.stageField F T.numBlocks)) : Ω) ∈ idealSpanNormLtOneSq (c.stageRing T.numBlocks)

lemma good_iff_or_not_isNilpotentOnCotangent (c : TowerChart F T) (θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) :
    c.IsGoodDerivation θ ↔ (∃ s : T.stageField F T.numBlocks, (s : Ω) ∈ c.stageRing T.numBlocks ∧ ¬ ‖((θ s : T.stageField F T.numBlocks) : Ω)‖ < 1) ∨
      ¬ IsNilpotentOnCotangent c θ := by
  unfold TowerChart.IsGoodDerivation IsNilpotentOnCotangent
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right
      rintro ⟨n, hn⟩
      obtain ⟨s, hs, hs'⟩ := h n
      exact hs' (hn s hs)
  · rintro (h | h)
    · exact Or.inl h
    · right
      intro n
      by_contra hc
      push Not at hc
      exact h ⟨n, hc⟩

noncomputable def coordJacobianMatrix (c : TowerChart F T) (θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) :
    Matrix T.Index T.Index Ω :=
  Matrix.of fun p q => derivationToFun (c.basisDerivation (.inr (.inr q))) (derivationToFun θ (c.normalizedCoord p))

lemma derivationToFun_coe {L : IntermediateField k Ω} (θ : Derivation k L L) (s : L) :
    derivationToFun θ (s : Ω) = ((θ s : L) : Ω) := by
  unfold derivationToFun
  rw [dif_pos s.2]

lemma idealSpanNormLtOne_eq_maximalIdeal {R : Subalgebra k Ω} [IsLocalRing R] (hH : IsDominatedHenselianSubring R) :
    idealSpanNormLtOne R = maximalIdeal R := by
  unfold idealSpanNormLtOne
  have : {a : R | ‖(a : Ω)‖ < 1} = (maximalIdeal R : Set R) := by
    ext a; exact (mem_maximalIdeal_iff_norm_lt_one_of_isDominatedHenselianSubring hH a).symm
  rw [this, Ideal.span_eq]

noncomputable def xpInR (c : TowerChart F T) (i : Fin F.valueRank) : c.stageRing T.numBlocks := ⟨c.monomial i, xp_mem_R c i T.numBlocks⟩
noncomputable def uInR (c : TowerChart F T) (p : T.Index) : c.stageRing T.numBlocks := ⟨c.normalizedCoord p, u_mem_R_top c p⟩

lemma span_xpInR_uInR_eq_maximalIdeal (c : TowerChart F T) [IsLocalRing (c.stageRing T.numBlocks)] (ft : TopLevelRegularity c) :
    Ideal.span (Set.range (Sum.elim (xpInR c) (uInR c))) = maximalIdeal (c.stageRing T.numBlocks) := by
  have hset : {s' : c.stageRing T.numBlocks | (∃ i, (s' : Ω) = c.monomial i) ∨
      ∃ p : T.Index, p.1.val < T.numBlocks ∧ (s' : Ω) = c.normalizedCoord p} = Set.range (Sum.elim (xpInR c) (uInR c)) := by
    ext s'
    constructor
    · rintro (⟨i, hi⟩ | ⟨p, -, hp⟩)
      · exact ⟨.inl i, Subtype.ext hi.symm⟩
      · exact ⟨.inr p, Subtype.ext hp.symm⟩
    · rintro ⟨e | p, rfl⟩
      · exact Or.inl ⟨e, rfl⟩
      · exact Or.inr ⟨p, p.1.isLt, rfl⟩
  ext s
  rw [mem_maximalIdeal_iff_norm_lt_one_of_isDominatedHenselianSubring ft.isHensIn, ft.norm_lt_one_iff_mem_span_xp_u, hset]

lemma exists_coeff_xp_of_mem_Lam (c : TowerChart F T) (ft : TopLevelRegularity c) (θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks))
    (hθ : θ ∈ c.logDerivations) : ∃ α : Fin F.valueRank → Ω, (∀ i, α i ∈ c.stageRing T.numBlocks) ∧
      ∀ i (s : T.stageField F T.numBlocks), (s : Ω) = c.monomial i → ((θ s : T.stageField F T.numBlocks) : Ω) = α i * c.monomial i := by
  choose g hg he using fun i => hθ.2 i ⟨c.monomial i, (ft.subset_normLeOneIn (xp_mem_R c i T.numBlocks)).1⟩ rfl
  refine ⟨g, hg, fun i s hs => ?_⟩
  have : s = ⟨c.monomial i, (ft.subset_normLeOneIn (xp_mem_R c i T.numBlocks)).1⟩ := Subtype.ext hs
  rw [this, he i, mul_comm]

end Good

section Good2
variable {T : BlockTower Ω}

lemma map_normLtOneInSubalgebra_subset_normLtOneInSubalgebra_of_mem_Lam (c : TowerChart F T) [IsLocalRing (c.stageRing T.numBlocks)] (ft : TopLevelRegularity c)
    (θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) (hθ : θ ∈ c.logDerivations)
    (hu : ∀ p (s : T.stageField F T.numBlocks), (s : Ω) = c.normalizedCoord p → ‖((θ s : T.stageField F T.numBlocks) : Ω)‖ < 1) :
    ∀ s : T.stageField F T.numBlocks, (s : Ω) ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks) → ((θ s : T.stageField F T.numBlocks) : Ω) ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks) := by
  intro s hs
  have hRL : ∀ z ∈ c.stageRing T.numBlocks, z ∈ T.stageField F T.numBlocks := fun z hz => (ft.subset_normLeOneIn hz).1
  set D := restrictDerivationToSubring (c.stageRing T.numBlocks) (T.stageField F T.numBlocks) hRL θ hθ.1 with hD
  suffices h : ∀ z : c.stageRing T.numBlocks, z ∈ maximalIdeal (c.stageRing T.numBlocks) → D z ∈ maximalIdeal (c.stageRing T.numBlocks) by
    have := h ⟨s, hs.1⟩ ((mem_maximalIdeal_iff_norm_lt_one_of_isDominatedHenselianSubring ft.isHensIn _).mpr hs.2)
    exact ⟨hθ.1 s hs.1, (mem_maximalIdeal_iff_norm_lt_one_of_isDominatedHenselianSubring ft.isHensIn _).mp this⟩
  intro z hz
  have hspan := span_xpInR_uInR_eq_maximalIdeal c ft
  rw [← hspan] at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e | p, rfl⟩ := hx
    · obtain ⟨g, hg, he⟩ := hθ.2 e ⟨c.monomial e, hRL _ (xp_mem_R c e T.numBlocks)⟩ rfl
      rw [mem_maximalIdeal_iff_norm_lt_one_of_isDominatedHenselianSubring ft.isHensIn, restrictDerivation_apply']
      have h1 : ‖c.monomial e‖ < 1 :=
        (mem_maximalIdeal_iff_norm_lt_one_of_isDominatedHenselianSubring ft.isHensIn (xpInR c e)).mp (hspan ▸ Ideal.subset_span ⟨.inl e, rfl⟩)
      have he' : ((θ ⟨c.monomial e, hRL _ (xp_mem_R c e T.numBlocks)⟩ : T.stageField F T.numBlocks) : Ω) = c.monomial e * g := he
      show ‖((θ ⟨c.monomial e, hRL _ (xp_mem_R c e T.numBlocks)⟩ : T.stageField F T.numBlocks) : Ω)‖ < 1
      rw [he', norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (ft.isHensIn.1.1 g hg)) h1
    · rw [mem_maximalIdeal_iff_norm_lt_one_of_isDominatedHenselianSubring ft.isHensIn, restrictDerivation_apply']
      exact hu p _ rfl
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x hxm hx =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ (hspan ▸ hxm))

end Good2

section Good3
variable {T : BlockTower Ω}

lemma isNilpotentOnCotangent_iff_coeff_xp_and_coordJacobianMatrix (h10 : ChartDerivationLatticeBasis K F) (hT : T.IsBlockTower F) (c : TowerChart F T) (hc : c.IsTowerChart)
    (ft : TopLevelRegularity c) (θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) (hθ : θ ∈ c.logDerivations)
    (hV : ∀ s : T.stageField F T.numBlocks, (s : Ω) ∈ c.stageRing T.numBlocks → ‖((θ s : T.stageField F T.numBlocks) : Ω)‖ < 1)
    (α : Fin F.valueRank → Ω) (hαR : ∀ i, α i ∈ c.stageRing T.numBlocks)
    (hα : ∀ i (s : T.stageField F T.numBlocks), (s : Ω) = c.monomial i → ((θ s : T.stageField F T.numBlocks) : Ω) = α i * c.monomial i) :
    IsNilpotentOnCotangent c θ ↔ (∀ i, ‖α i‖ < 1) ∧ ∃ n : ℕ, ∀ p q, ‖(coordJacobianMatrix c θ ^ n) p q‖ < 1 := by
  classical
  have := ft.isLocalRing
  have := ft.isNoetherianRing
  have hRL : ∀ z ∈ c.stageRing T.numBlocks, z ∈ T.stageField F T.numBlocks := fun z hz => (ft.subset_normLeOneIn hz).1
  set D := restrictDerivationToSubring (c.stageRing T.numBlocks) (T.stageField F T.numBlocks) hRL θ hθ.1 with hDdef
  have hD : ∀ s, D s ∈ maximalIdeal (c.stageRing T.numBlocks) := fun s => (mem_maximalIdeal_iff_norm_lt_one_of_isDominatedHenselianSubring ft.isHensIn _).mpr (hV _ s.2)
  have e1 : IsNilpotentOnCotangent c θ ↔ IsNilpotent (Uniformization.derivationLinearPart D hD) := by
    rw [Uniformization.isNilpotent_derivationLinearPart_iff]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, fun z hz => ?_⟩
      obtain ⟨a, ha, ha2⟩ := hn ⟨z, hRL z z.2⟩ ⟨z.2, (mem_maximalIdeal_iff_norm_lt_one_of_isDominatedHenselianSubring ft.isHensIn z).mp hz⟩
      rw [idealSpanNormLtOne_eq_maximalIdeal ft.isHensIn] at ha2
      have : a = (⇑D)^[n] z := Subtype.ext (ha.trans (restrictDerivation_iterate_apply _ _ hRL θ hθ.1 n z).symm)
      rwa [← this]
    · rintro ⟨n, hn⟩
      refine ⟨n, fun s hs => ⟨(⇑D)^[n] ⟨s, hs.1⟩, restrictDerivation_iterate_apply _ _ hRL θ hθ.1 n _, ?_⟩⟩
      rw [idealSpanNormLtOne_eq_maximalIdeal ft.isHensIn]
      exact hn _ ((mem_maximalIdeal_iff_norm_lt_one_of_isDominatedHenselianSubring ft.isHensIn _).mpr hs.2)
  have hspan := span_xpInR_uInR_eq_maximalIdeal c ft
  have hx : ∀ i, xpInR c i ∈ maximalIdeal (c.stageRing T.numBlocks) :=
    fun i => hspan ▸ Ideal.subset_span ⟨.inl i, rfl⟩
  have hu : ∀ p, uInR c p ∈ maximalIdeal (c.stageRing T.numBlocks) :=
    fun p => hspan ▸ Ideal.subset_span ⟨.inr p, rfl⟩
  have hdim : ringKrullDim (c.stageRing T.numBlocks) =
      ((Fintype.card (Fin F.valueRank) + Fintype.card T.Index : ℕ) : WithBot ℕ∞) := by
    rw [ft.ringKrullDim_eq, Fintype.card_fin,
      Fintype.card_congr (Equiv.subtypeUnivEquiv fun p : T.Index => p.1.isLt)]
  let αS : Fin F.valueRank → c.stageRing T.numBlocks := fun i => ⟨α i, hαR i⟩
  have hαS : ∀ i, D (xpInR c i) = αS i * xpInR c i := by
    intro i
    apply Subtype.ext
    rw [restrictDerivation_apply', hα i _ rfl]
    rfl
  let δ : T.Index → Derivation k (c.stageRing T.numBlocks) (c.stageRing T.numBlocks) := fun q =>
    restrictDerivationToSubring (c.stageRing T.numBlocks) (T.stageField F T.numBlocks) hRL (c.basisDerivation (.inr (.inr q))) (basisDerivation_mem_Lam h10 hT c hc _).1
  have hδx : ∀ q i, δ q (xpInR c i) = 0 := by
    intro q i
    apply Subtype.ext
    rw [restrictDerivation_apply', isBasisDerivation_basisDerivation h10 hT c hc (.inr (.inr q)) (.inl i) _ rfl]
    simp
  have hδu : ∀ q p, δ q (uInR c p) = if p = q then 1 else 0 := by
    intro q p
    apply Subtype.ext
    rw [restrictDerivation_apply', isBasisDerivation_basisDerivation h10 hT c hc (.inr (.inr q)) (.inr (.inr p)) _ rfl]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hne : (Sum.inr (Sum.inr q) : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) ≠ Sum.inr (Sum.inr p) :=
        fun h => hpq (by simpa using h.symm)
      simp [hpq, hne]
  have key := isNilpotent_lin_iff_block D hD (xpInR c) (uInR c) hx hu hspan hdim αS hαS
    δ hδx hδu
  have hmap : (Matrix.of fun p q => δ q (D (uInR c p))).map (algebraMap (c.stageRing T.numBlocks) Ω) =
      coordJacobianMatrix c θ := by
    ext p q
    simp only [Matrix.map_apply, Matrix.of_apply, coordJacobianMatrix]
    have e2 : derivationToFun θ (c.normalizedCoord p) = ((D (uInR c p) : c.stageRing T.numBlocks) : Ω) :=
      derivationToFun_coe θ ⟨c.normalizedCoord p, hRL _ (u_mem_R_top c p)⟩
    rw [e2]
    exact (derivationToFun_coe _ ⟨_, hRL _ (D (uInR c p)).2⟩).symm
  have hpow : ∀ n, ((Matrix.of fun p q => δ q (D (uInR c p))) ^ n).map (algebraMap (c.stageRing T.numBlocks) Ω) =
      coordJacobianMatrix c θ ^ n := by
    intro n
    rw [← hmap]
    simp only [← RingHom.mapMatrix_apply, map_pow]
  rw [e1, key]
  refine and_congr (forall_congr' fun i => mem_maximalIdeal_iff_norm_lt_one_of_isDominatedHenselianSubring ft.isHensIn _)
    (exists_congr fun n => forall_congr' fun p => forall_congr' fun q => ?_)
  rw [mem_maximalIdeal_iff_norm_lt_one_of_isDominatedHenselianSubring ft.isHensIn, ← hpow n, Matrix.map_apply]
  rfl

end Good3

namespace IsBaseRefinement
variable {T : BlockTower Ω} {c c' : TowerChart F T} {M : Matrix (Fin F.valueRank) (Fin F.valueRank) ℕ}
  (H : IsBaseRefinement K F T c c' M)
include H

lemma coordJacobianMatrix_right_eq (θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) : coordJacobianMatrix c' θ = coordJacobianMatrix c θ := by
  ext p q
  simp only [coordJacobianMatrix, Matrix.of_apply, ← H.basisDerivation_left_inr_eq, u_eq_of_a_eq_of_rho_eq H.a_eq H.rho_eq]

lemma coeff_xp_left_norm_lt_one_iff_right (θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) (α β : Fin F.valueRank → Ω)
    (hαR : ∀ i, α i ∈ c.stageRing T.numBlocks) (hβR : ∀ i, β i ∈ c'.stageRing T.numBlocks)
    (hα : ∀ i (s : T.stageField F T.numBlocks), (s : Ω) = c.monomial i → ((θ s : T.stageField F T.numBlocks) : Ω) = α i * c.monomial i)
    (hβ : ∀ i (s : T.stageField F T.numBlocks), (s : Ω) = c'.monomial i → ((θ s : T.stageField F T.numBlocks) : Ω) = β i * c'.monomial i) :
    (∀ i, ‖α i‖ < 1) ↔ (∀ i, ‖β i‖ < 1) := by
  have : CharZero k := H.isStandardFramedSetup_holds.1.1
  have ft' := topLevelRegularity_of_isChart H.chartRingsRegularHenselisation_holds H.isTower c' H.isChart_right
  have := ft'.isLocalRing
  have hβL : ∀ i, β i ∈ T.stageField F T.numBlocks := fun i => (ft'.subset_normLeOneIn (hβR i)).1
  have hrel : ∀ j, α j = ∑ i, (M j i : Ω) * β i := by
    intro j
    have hxL : c.monomial j ∈ T.stageField F T.numBlocks := ((topLevelRegularity_of_isChart H.chartRingsRegularHenselisation_holds H.isTower c H.isChart_left).subset_normLeOneIn (xp_mem_R c j T.numBlocks)).1
    have h1 := hα j ⟨c.monomial j, hxL⟩ rfl
    have hs := H.eq_prod_xpRight_pow j ⟨c.monomial j, hxL⟩ rfl
    have hE : ∀ i ∈ Finset.univ, θ (H.xpRight i) = (⟨β i, hβL i⟩ : T.stageField F T.numBlocks) * H.xpRight i := by
      intro i _
      apply Subtype.ext
      rw [hβ i (H.xpRight i) rfl]
      rfl
    rw [hs, derivation_prod_pow_eq_of_eq_mul θ _ _ _ _ hE, ← hs] at h1
    have h2 : ((∑ i, (M j i : T.stageField F T.numBlocks) * (⟨β i, hβL i⟩ : T.stageField F T.numBlocks)) * ⟨c.monomial j, hxL⟩ :
        T.stageField F T.numBlocks) = (T.stageField F T.numBlocks).val
          ((∑ i, (M j i : T.stageField F T.numBlocks) * (⟨β i, hβL i⟩ : T.stageField F T.numBlocks)) * ⟨c.monomial j, hxL⟩) := rfl
    rw [h2, map_mul, map_sum] at h1
    simp only [map_mul, map_natCast] at h1
    have hne : c.monomial j ≠ 0 := H.isStandardFramedSetup_holds.2.valuePow_ne_zero _ (H.isChart_left.isBaseChart.exponent_mem j)
    exact mul_right_cancel₀ hne (h1.symm.trans rfl)
  have hrel' : ∀ i, β i = ∑ j, algebraMap k Ω ((natMatrixInvRat M i j : ℚ) : k) * α j := by
    intro i
    simp_rw [hrel, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sum_natMatrixInvRat_mul_eq_ite (k := k) (A := Ω) H.det_map_rat_ne_zero]
    simp
  constructor
  · intro h i
    rw [hrel' i]
    exact (sum_mem_normLtOneInSubalgebra ft'.isHensIn _ _ fun j _ =>
      mul_mem_normLtOneInSubalgebra ft'.isHensIn (Subalgebra.algebraMap_mem _ _) ⟨H.R_le_R T.numBlocks (hαR j), h j⟩).2
  · intro h j
    rw [hrel j]
    exact (sum_mem_normLtOneInSubalgebra ft'.isHensIn _ _ fun i _ =>
      mul_mem_normLtOneInSubalgebra ft'.isHensIn (Subalgebra.natCast_mem _ _) ⟨hβR i, h i⟩).2

lemma good_left_iff_good_right (θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) (hθ : θ ∈ c.logDerivations) :
    c.IsGoodDerivation θ ↔ c'.IsGoodDerivation θ := by
  classical
  have ft := topLevelRegularity_of_isChart H.chartRingsRegularHenselisation_holds H.isTower c H.isChart_left
  have ft' := topLevelRegularity_of_isChart H.chartRingsRegularHenselisation_holds H.isTower c' H.isChart_right
  have := ft.isLocalRing
  have := ft'.isLocalRing
  have hθ' := H.Lam_left_subset_Lam_right hθ
  have RR := H.R_le_R T.numBlocks
  have hu := u_eq_of_a_eq_of_rho_eq H.a_eq H.rho_eq
  have hA : (∃ s : T.stageField F T.numBlocks, (s : Ω) ∈ c.stageRing T.numBlocks ∧ ¬ ‖((θ s : T.stageField F T.numBlocks) : Ω)‖ < 1) ↔
      (∃ s : T.stageField F T.numBlocks, (s : Ω) ∈ c'.stageRing T.numBlocks ∧ ¬ ‖((θ s : T.stageField F T.numBlocks) : Ω)‖ < 1) := by
    constructor
    · rintro ⟨s, hs, hn⟩
      exact ⟨s, RR hs, hn⟩
    · rintro ⟨s, hs, hn⟩
      by_contra hnA
      push Not at hnA
      apply hn
      obtain ⟨κ, hκ, hsκ⟩ := ft'.exists_mem_kap_norm_sub_lt_one _ hs
      have hκR : κ ∈ c.stageRing T.numBlocks := ft.kap_subset (H.kap_eq ▸ hκ)
      set κL : T.stageField F T.numBlocks := ⟨κ, (ft.subset_normLeOneIn hκR).1⟩ with hκL
      have h1 : ((θ κL : T.stageField F T.numBlocks) : Ω) ∈ normLtOneInSubalgebra (c'.stageRing T.numBlocks) := ⟨RR (hθ.1 κL hκR), hnA κL hκR⟩
      have h2 : ((θ (s - κL) : T.stageField F T.numBlocks) : Ω) ∈ normLtOneInSubalgebra (c'.stageRing T.numBlocks) := by
        refine map_normLtOneInSubalgebra_subset_normLtOneInSubalgebra_of_mem_Lam c' ft' θ hθ' (fun p s' hs' => ?_) (s - κL) ⟨sub_mem hs (RR hκR), hsκ⟩
        have : s' = ⟨c.normalizedCoord p, (ft.subset_normLeOneIn (u_mem_R_top c p)).1⟩ := Subtype.ext (hs'.trans (congrFun hu p).symm)
        rw [this]
        exact hnA _ (u_mem_R_top c p)
      have h3 := add_mem_normLtOneInSubalgebra ft'.isHensIn h1 h2
      rw [← IntermediateField.coe_add, ← map_add, add_sub_cancel] at h3
      exact h3.2
  by_cases hAc : ∃ s : T.stageField F T.numBlocks, (s : Ω) ∈ c.stageRing T.numBlocks ∧ ¬ ‖((θ s : T.stageField F T.numBlocks) : Ω)‖ < 1
  · exact ⟨fun _ => (good_iff_or_not_isNilpotentOnCotangent c' θ).mpr (Or.inl (hA.mp hAc)),
      fun _ => (good_iff_or_not_isNilpotentOnCotangent c θ).mpr (Or.inl hAc)⟩
  · have hAc' : ¬ ∃ s : T.stageField F T.numBlocks, (s : Ω) ∈ c'.stageRing T.numBlocks ∧ ¬ ‖((θ s : T.stageField F T.numBlocks) : Ω)‖ < 1 :=
      fun h => hAc (hA.mpr h)
    have hV : ∀ s : T.stageField F T.numBlocks, (s : Ω) ∈ c.stageRing T.numBlocks → ‖((θ s : T.stageField F T.numBlocks) : Ω)‖ < 1 := by
      push Not at hAc; exact hAc
    have hV' : ∀ s : T.stageField F T.numBlocks, (s : Ω) ∈ c'.stageRing T.numBlocks → ‖((θ s : T.stageField F T.numBlocks) : Ω)‖ < 1 := by
      push Not at hAc'; exact hAc'
    rw [good_iff_or_not_isNilpotentOnCotangent, good_iff_or_not_isNilpotentOnCotangent, or_iff_right hAc, or_iff_right hAc']
    apply not_congr
    obtain ⟨α, hαR, hα⟩ := exists_coeff_xp_of_mem_Lam c ft θ hθ
    obtain ⟨β, hβR, hβ⟩ := exists_coeff_xp_of_mem_Lam c' ft' θ hθ'
    rw [isNilpotentOnCotangent_iff_coeff_xp_and_coordJacobianMatrix H.chartDerivationLatticeBasis_holds H.isTower c H.isChart_left ft θ hθ hV α hαR hα,
      isNilpotentOnCotangent_iff_coeff_xp_and_coordJacobianMatrix H.chartDerivationLatticeBasis_holds H.isTower c' H.isChart_right ft' θ hθ' hV' β hβR hβ, H.coordJacobianMatrix_right_eq θ]
    exact and_congr_left' (H.coeff_xp_left_norm_lt_one_iff_right θ α β hαR hβR hα hβ)

end IsBaseRefinement

section Main
variable {T : BlockTower Ω}

theorem goodness_preserved_of_baseRefinement (hS : IsStandardFramedSetup K F) (h7 : ChartRingsRegularHenselisation K F) (h10 : ChartDerivationLatticeBasis K F) (T : BlockTower Ω)
    (hT : T.IsBlockTower F) (c c' : TowerChart F T) (hc : c.IsTowerChart) (hc' : c'.IsTowerChart)
    (ha : c.center = c'.center) (hrho : c.radius = c'.radius) (hkap : c.residueField = c'.residueField)
    (M : Matrix (Fin F.valueRank) (Fin F.valueRank) ℕ) (hM : (M.map (Nat.cast : ℕ → ℚ)).det ≠ 0)
    (hgam : ∀ j, c.exponent j = ∑ i, (M j i : ℝ) * c'.exponent i) :
    (∃ hle : ∀ j, c.stageRing j ≤ c'.stageRing j, ∀ j ≤ T.numBlocks, IsLocalHom (Subalgebra.inclusion (hle j))) ∧
    c.lattice ≤ c'.lattice ∧
    (∀ N : ℝ, F.valuePow N ∈ normLtOneInSubalgebra (c.stageRing 0) → F.valuePow N ∈ normLtOneInSubalgebra (c'.stageRing 0)) ∧
    c.logDerivations ⊆ c'.logDerivations ∧
    ∀ V ∈ c.logDerivations, (c.IsGoodDerivation V ↔ c'.IsGoodDerivation V) := by
  have H : IsBaseRefinement K F T c c' M := ⟨hS, h7, h10, hT, hc, hc', ha, hrho, hkap, hM, hgam⟩
  refine ⟨⟨H.R_le_R, fun j hj => ⟨fun a ha => ?_⟩⟩, Lat_le_Lat_of_gam_eq_sum hgam,
    fun N hN => ⟨H.R_le_R 0 hN.1, hN.2⟩, H.Lam_left_subset_Lam_right, fun V hV => H.good_left_iff_good_right V hV⟩
  exact isUnit_of_isUnit_inclusion_of_isDominatedHenselianSubring ((h7 T hT c hc).2 j hj).2.1 ((h7 T hT c' hc').2 j hj).2.1 _ a ha

theorem Lam_subset_of_baseRefinement (hS : IsStandardFramedSetup K F) (h7 : ChartRingsRegularHenselisation K F) (h10 : ChartDerivationLatticeBasis K F) (T : BlockTower Ω)
    (hT : T.IsBlockTower F) (c c' : TowerChart F T) (hc : c.IsTowerChart) (hc' : c'.IsTowerChart)
    (ha : c.center = c'.center) (hrho : c.radius = c'.radius) (hkap : c.residueField = c'.residueField)
    (M : Matrix (Fin F.valueRank) (Fin F.valueRank) ℕ) (hM : (M.map (Nat.cast : ℕ → ℚ)).det ≠ 0)
    (hgam : ∀ j, c.exponent j = ∑ i, (M j i : ℝ) * c'.exponent i) :
    c.logDerivations ⊆ c'.logDerivations :=
  IsBaseRefinement.Lam_left_subset_Lam_right ⟨hS, h7, h10, hT, hc, hc', ha, hrho, hkap, hM, hgam⟩

theorem exists_sum_basisDerivation_of_mem_Lam_of_baseRefinement (hS : IsStandardFramedSetup K F) (h7 : ChartRingsRegularHenselisation K F) (h10 : ChartDerivationLatticeBasis K F) (T : BlockTower Ω)
    (hT : T.IsBlockTower F) (c c' : TowerChart F T) (hc : c.IsTowerChart) (hc' : c'.IsTowerChart)
    (ha : c.center = c'.center) (hrho : c.radius = c'.radius) (hkap : c.residueField = c'.residueField)
    (M : Matrix (Fin F.valueRank) (Fin F.valueRank) ℕ) (hM : (M.map (Nat.cast : ℕ → ℚ)).det ≠ 0)
    (hgam : ∀ j, c.exponent j = ∑ i, (M j i : ℝ) * c'.exponent i) :
    ∀ θ ∈ c'.logDerivations, ∃ g : (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) → T.stageField F T.numBlocks, (∀ e, (g e : Ω) ∈ c'.stageRing T.numBlocks) ∧
      θ = ∑ e, g e • c.basisDerivation e :=
  IsBaseRefinement.exists_sum_basisDerivation_left_of_mem_Lam_right ⟨hS, h7, h10, hT, hc, hc', ha, hrho, hkap, hM, hgam⟩

theorem Lam_eq_span_Lam_of_baseRefinement (hS : IsStandardFramedSetup K F) (h7 : ChartRingsRegularHenselisation K F) (h10 : ChartDerivationLatticeBasis K F) (T : BlockTower Ω)
    (hT : T.IsBlockTower F) (c c' : TowerChart F T) (hc : c.IsTowerChart) (hc' : c'.IsTowerChart)
    (ha : c.center = c'.center) (hrho : c.radius = c'.radius) (hkap : c.residueField = c'.residueField)
    (M : Matrix (Fin F.valueRank) (Fin F.valueRank) ℕ) (hM : (M.map (Nat.cast : ℕ → ℚ)).det ≠ 0)
    (hgam : ∀ j, c.exponent j = ∑ i, (M j i : ℝ) * c'.exponent i) :
    c'.logDerivations = {θ | ∃ (n : ℕ) (g : Fin n → T.stageField F T.numBlocks)
      (W : Fin n → Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)),
      (∀ i, (g i : Ω) ∈ c'.stageRing T.numBlocks) ∧ (∀ i, W i ∈ c.logDerivations) ∧ θ = ∑ i, g i • W i} := by
  have H : IsBaseRefinement K F T c c' M := ⟨hS, h7, h10, hT, hc, hc', ha, hrho, hkap, hM, hgam⟩
  ext θ
  constructor
  · intro hθ
    obtain ⟨g, hg, rfl⟩ := H.exists_sum_basisDerivation_left_of_mem_Lam_right θ hθ
    let e := Fintype.equivFin (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index)
    exact ⟨_, fun i => g (e.symm i), fun i => c.basisDerivation (e.symm i), fun i => hg _,
      fun i => basisDerivation_mem_Lam h10 hT c hc _, (Equiv.sum_comp e.symm (fun x => g x • c.basisDerivation x)).symm⟩
  · rintro ⟨n, g, W, hg, hW, rfl⟩
    exact sum_smul_mem_Lam c' _ _ _ (fun i _ => hg i) (fun i _ => H.Lam_left_subset_Lam_right (hW i))

theorem good_of_unimodular_baseRefinement (hS : IsStandardFramedSetup K F) (h7 : ChartRingsRegularHenselisation K F) (h10 : ChartDerivationLatticeBasis K F) (T : BlockTower Ω)
    (hT : T.IsBlockTower F) (c c' : TowerChart F T) (hc : c.IsTowerChart) (hc' : c'.IsTowerChart)
    (ha : c.center = c'.center) (hrho : c.radius = c'.radius) (hkap : c.residueField = c'.residueField)
    (M : Matrix (Fin F.valueRank) (Fin F.valueRank) ℕ) (hM : IsUnit (M.map (Nat.cast : ℕ → ℤ)).det)
    (hgam : ∀ j, c.exponent j = ∑ i, (M j i : ℝ) * c'.exponent i) :
    ∀ V ∈ c.logDerivations, c.IsGoodDerivation V → V ∈ c'.logDerivations ∧ c'.IsGoodDerivation V := by
  have H : IsBaseRefinement K F T c c' M :=
    ⟨hS, h7, h10, hT, hc, hc', ha, hrho, hkap, det_map_rat_ne_zero_of_isUnit_det_int M hM, hgam⟩
  intro V hV hG
  exact ⟨H.Lam_left_subset_Lam_right hV, (H.good_left_iff_good_right V hV).mp hG⟩

example (c : TowerChart F T) :
    c.center = c.center ∧ c.radius = c.radius ∧ c.residueField = c.residueField ∧
      ((1 : Matrix (Fin F.valueRank) (Fin F.valueRank) ℕ).map (Nat.cast : ℕ → ℚ)).det ≠ 0 ∧
      IsUnit ((1 : Matrix (Fin F.valueRank) (Fin F.valueRank) ℕ).map (Nat.cast : ℕ → ℤ)).det ∧
      ∀ j, c.exponent j = ∑ i, ((1 : Matrix (Fin F.valueRank) (Fin F.valueRank) ℕ) j i : ℝ) * c.exponent i := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, fun j => ?_⟩
  · simp
  · simp
  · simp [Matrix.one_apply]

example : ((Matrix.of fun _ _ => (2 : ℕ) : Matrix (Fin 1) (Fin 1) ℕ).map (Nat.cast : ℕ → ℚ)).det ≠ 0 := by
  simp [Matrix.det_unique]

end Main

end Foliation.Curves.Local.BoundedCase

import Foliation.AllRanks.Local.TerminalCase.SharpResidueMap
import Foliation.AllRanks.Local.Slicing.FirstGrading
import Foliation.Curves.Local.Derivations.HenselizationInCompletion
import Foliation.Compat.Regularity.IntegrallyClosedOfRegular

universe u

namespace Foliation.AllRanks.Local.TerminalCase

set_option linter.style.haveILetI false

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing LieAlgebroid Matrix

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {n ρ : ℕ}

theorem nu_gt_of_norm_lt_exp_neg {a : Ω} {Λ : ℝ} (h : ‖a‖ < Real.exp (-Λ)) : (Λ : EReal) < addVal a := by
  classical
  unfold addVal
  by_cases ha : a = 0
  · rw [if_pos ha]; exact EReal.coe_lt_top Λ
  · rw [if_neg ha]
    have := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 ha)).2 h
    exact EReal.coe_lt_coe_iff.2 (by linarith)

theorem laurentMonomial_add_eq_mul (hn0 : ∀ i, D.n i ≠ 0) (a b : Fin D.numBoundary → ℤ) : laurentMonomial D.n (a + b) = laurentMonomial D.n a * laurentMonomial D.n b := by
  unfold laurentMonomial
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [Pi.add_apply, zpow_add₀ (hn0 i)]

theorem laurentMonomial_neg_eq_inv (a : Fin D.numBoundary → ℤ) : laurentMonomial D.n (-a) = (laurentMonomial D.n a)⁻¹ := by
  unfold laurentMonomial
  rw [← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [Pi.neg_apply, _root_.zpow_neg]

theorem laurentMonomial_zero_eq_one : laurentMonomial D.n 0 = 1 := by unfold laurentMonomial; simp

def baseMonomialExponents (hn0 : ∀ i, D.n i ≠ 0) : AddSubgroup (Fin D.numBoundary → ℤ) where
  carrier := {β | laurentMonomial D.n β ∈ D.K}
  zero_mem' := by show laurentMonomial D.n 0 ∈ D.K; rw [laurentMonomial_zero_eq_one]; exact D.K.one_mem
  add_mem' := fun {a b} ha hb => by
    show laurentMonomial D.n (a + b) ∈ D.K
    rw [laurentMonomial_add_eq_mul hn0]; exact D.K.mul_mem ha hb
  neg_mem' := fun {a} ha => by
    show laurentMonomial D.n (-a) ∈ D.K
    rw [laurentMonomial_neg_eq_inv]; exact D.K.inv_mem ha

theorem laurentMonomial_sub_mem_K_of_gradingDegree_eq (hn0 : ∀ i, D.n i ≠ 0) {a b : Fin D.numBoundary → ℤ} (h : gradingDegree D a = gradingDegree D b) :
    laurentMonomial D.n (a - b) ∈ D.K := by
  have h1 : -a + b ∈ rationalExponents D := QuotientAddGroup.eq.1 h
  have hle : rationalExponents D ≤ baseMonomialExponents hn0 := (AddSubgroup.closure_le (baseMonomialExponents hn0)).2 fun β hβ => hβ
  have h2 : laurentMonomial D.n (-a + b) ∈ D.K := hle h1
  have : a - b = -(-a + b) := by abel
  rw [this, laurentMonomial_neg_eq_inv]; exact D.K.inv_mem h2

section Res

variable [IsLocalRing D.boundaryNormalization]

noncomputable def residueRingHom (hV : D.IsValidWithoutGoodOrDensity n ρ) : D.boundaryNormalization →+* Ω where
  toFun x := sharpResidue D x
  map_one' := by
    have := (sharpResidue_isResidueMap hV).2.2.2.2.1 1
    simpa using this
  map_mul' x y := (sharpResidue_isResidueMap hV).2.2.2.1 x x.2 y y.2
  map_zero' := by
    have := (sharpResidue_isResidueMap hV).2.2.2.2.1 0
    simpa using this
  map_add' x y := (sharpResidue_isResidueMap hV).2.2.1 x x.2 y y.2

theorem residueRingHom_apply (hV : D.IsValidWithoutGoodOrDensity n ρ) (x : D.boundaryNormalization) : residueRingHom hV x = sharpResidue D x := rfl

theorem isUnit_of_residueRingHom_ne_zero (hV : D.IsValidWithoutGoodOrDensity n ρ) {x : D.boundaryNormalization} (h : residueRingHom hV x ≠ 0) : IsUnit x := by
  by_contra hu
  apply h
  rw [residueRingHom_apply]
  exact ((sharpResidue_isResidueMap hV).2.2.2.2.2 x).2 ((mem_maximalIdeal x).2 hu)

end Res

theorem exists_newBoundaryCompletion [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) {F : MonomialFrame D.residueField} (hStd : IsStandardFramedSetup D.residueField F) {e' : ℕ}
    {nl : Fin e' → E} {bl : Fin e' → Fin D.numBoundary → ℤ} (hP : IsHomogeneousParameterCompletion D nl bl)
    (T₂ : Matrix (Fin e') (Fin e') Ω) (hTKh : ∀ i l, T₂ i l ∈ henselizationField D.residueField) (hTu : IsUnit T₂.det)
    (degV : Fin e' → KummerGradingGroup D) (hTdeg : ∀ i l, T₂ i l ≠ 0 → gradingDegree D (bl l) = degV i) (Λ : ℝ) :
    ∃ (Q₂ ep : Matrix (Fin e') (Fin e') Ω) (nnew : Fin e' → E) (bnew : Fin e' → Fin D.numBoundary → ℤ),
      (∀ i l, Q₂ i l ∈ D.residueField) ∧ (∀ i l, Q₂ i l ≠ 0 → gradingDegree D (bl l) = degV i) ∧
      (∀ i j, (Λ : EReal) < addVal (ep i j)) ∧ Q₂ = (1 + ep) * T₂ ∧
      IsHomogeneousParameterCompletion D nnew bnew ∧ (∀ l, gradingDegree D (bnew l) = degV l) ∧
      ∀ i, ∃ b : Fin e' → E, (∀ l, b l ∈ D.boundaryNormalization) ∧ MemMaxSqAddBoundary D (nnew i - ∑ l, b l * nl l) ∧
        ∀ l, IsResidue D (b l) (Q₂ i l) := by
  classical
  obtain ⟨hreg, nb, lb, hnb, hlb, hspan, hdim⟩ := hP.isRegularSystem
  haveI := hreg
  haveI : IsLocalRing D.boundaryNormalization := inferInstance
  have hn0 : ∀ i, D.n i ≠ 0 := fun i h0 => by
    have hne := isPartOfRegularSystem_apply_ne_zero nb ⟨e', lb, hspan, by rw [Fintype.card_fin]; exact hdim⟩ i
    exact hne (Subtype.ext (by rw [hnb i, h0]; rfl))

  set Λ' : ℝ := max Λ 0 with hΛ'
  set C : ℝ := ∑ m, ∑ j, ‖T₂⁻¹ m j‖ with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  have hCle : ∀ m j, ‖T₂⁻¹ m j‖ ≤ C := by
    intro m j
    calc ‖T₂⁻¹ m j‖ ≤ ∑ j', ‖T₂⁻¹ m j'‖ :=
          Finset.single_le_sum (f := fun j' => ‖T₂⁻¹ m j'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
      _ ≤ C := Finset.single_le_sum (f := fun m' => ∑ j', ‖T₂⁻¹ m' j'‖)
            (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ m)
  set ε : ℝ := Real.exp (-Λ') / (C + 1) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; positivity
  have hCε : C * ε < Real.exp (-Λ') := by
    rw [hε]
    have hx := Real.exp_pos (-Λ')
    have h1 : C * (Real.exp (-Λ') / (C + 1) / 2) = Real.exp (-Λ') * (C / (C + 1) / 2) := by ring
    rw [h1]
    have h2 : C / (C + 1) / 2 < 1 := by
      rw [div_div, div_lt_one (by positivity)]; linarith
    calc Real.exp (-Λ') * (C / (C + 1) / 2) < Real.exp (-Λ') * 1 := mul_lt_mul_of_pos_left h2 hx
      _ = Real.exp (-Λ') := _root_.mul_one _
  have hKhat : ∀ i l, T₂ i l ∈ closure (D.residueField : Set Ω) := fun i l => Kh_subset_completionIn D.residueField hStd.1 (hTKh i l)
  have happrox : ∀ i l, ∃ q ∈ D.residueField, (T₂ i l = 0 → q = 0) ∧ ‖q - T₂ i l‖ ≤ ε := by
    intro i l
    by_cases h : T₂ i l = 0
    · exact ⟨0, zero_mem _, fun _ => rfl, by rw [h, sub_zero, norm_zero]; exact hεpos.le⟩
    · obtain ⟨q, hqK, hq⟩ := Metric.mem_closure_iff.mp (hKhat i l) ε hεpos
      refine ⟨q, hqK, fun h' => absurd h' h, ?_⟩
      rw [dist_eq_norm] at hq; rw [norm_sub_rev]; exact hq.le
  choose q hqK hq0 hqε using happrox
  set Q₂ : Matrix (Fin e') (Fin e') Ω := Matrix.of q with hQ₂
  set ep : Matrix (Fin e') (Fin e') Ω := (Q₂ - T₂) * T₂⁻¹ with hep
  have hepn : ∀ i j, ‖ep i j‖ < Real.exp (-Λ') := by
    intro i j
    rw [hep, Matrix.mul_apply]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg hC0 hεpos.le) fun m _ => ?_) hCε
    rw [norm_mul]
    have h2 : ‖(Q₂ - T₂) i m‖ ≤ ε := by simp only [Matrix.sub_apply, hQ₂, Matrix.of_apply]; exact hqε i m
    calc ‖(Q₂ - T₂) i m‖ * ‖T₂⁻¹ m j‖ ≤ ε * C := mul_le_mul h2 (hCle m j) (norm_nonneg _) hεpos.le
      _ = C * ε := mul_comm _ _
  have hepΛ' : ∀ i j, ((Λ' : ℝ) : EReal) < addVal (ep i j) := fun i j => nu_gt_of_norm_lt_exp_neg (hepn i j)
  have hepΛ : ∀ i j, (Λ : EReal) < addVal (ep i j) := fun i j =>
    lt_of_le_of_lt (EReal.coe_le_coe_iff.2 (le_max_left Λ 0)) (hepΛ' i j)
  have hQeq : Q₂ = (1 + ep) * T₂ := by
    rw [Matrix.add_mul, Matrix.one_mul, hep, Matrix.nonsing_inv_mul_cancel_right _ _ hTu]; abel
  have hpos : 0 < Curves.Local.NormalModule.minEntryVal ep := by
    unfold Curves.Local.NormalModule.minEntryVal
    rw [Finset.lt_inf_iff EReal.zero_lt_top]
    intro qq _
    have h1 := lt_of_le_of_lt (EReal.coe_le_coe_iff.2 (le_max_right Λ 0)) (hepΛ' qq.1 qq.2)
    simpa using h1
  have hQu : IsUnit Q₂.det := by
    rw [hQeq, Matrix.det_mul]
    exact IsUnit.mul (Foliation.Curves.Local.NormalModule.isUnit_det_one_add hpos) hTu
  have hQdeg : ∀ i l, Q₂ i l ≠ 0 → gradingDegree D (bl l) = degV i := fun i l h =>
    hTdeg i l (fun h0 => h (by simp only [hQ₂, Matrix.of_apply]; exact hq0 i l h0))
  have hone : (1 : D.A) ∉ D.supportPrime := fun h => hV.supportPrime_isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)

  have hlift : ∀ i l, ∃ c : E, c ∈ D.localRing ∧ IsResidue D c (Q₂ i l) ∧ (Q₂ i l = 0 → c = 0) := by
    intro i l
    by_cases h0 : Q₂ i l = 0
    · refine ⟨0, D.localRing.zero_mem, ?_, fun _ => rfl⟩
      rw [h0]
      have := isResidue_frac hV 0 1 hone
      simpa using this
    · obtain ⟨x, y, hy, hxy⟩ := exists_frac_of_mem_KT hV (hqK i l)
      refine ⟨(x : E) / (y : E), frac_mem_O hV x y hy, ?_, fun h => absurd h h0⟩
      rw [show Q₂ i l = q i l from rfl, hxy]
      exact isResidue_frac hV x y hy
  choose b hbO hbres hb0 using hlift
  have hbs : ∀ i l, b i l ∈ D.boundaryNormalization := fun i l => TowerCharts.mem_boundaryNormalization_of_mem_O hV (hbO i l)
  set nnew : Fin e' → E := fun i => ∑ l, b i l * nl l with hnnew
  have hrow : ∀ i, ∃ l, Q₂ i l ≠ 0 := by
    intro i; by_contra h; push Not at h
    exact hQu.ne_zero (Matrix.det_eq_zero_of_row_eq_zero i (fun l => h l))
  choose l0 hl0 using hrow
  set bnew : Fin e' → Fin D.numBoundary → ℤ := fun i => bl (l0 i) with hbnew
  have hbdeg : ∀ i, gradingDegree D (bnew i) = degV i := fun i => hQdeg i (l0 i) (hl0 i)
  choose kk hkk hnl using fun l => hP.isHomogeneous l
  have hhom : ∀ i, IsHomogeneousOfDegree D (bnew i) (nnew i) := by
    intro i
    refine ⟨∑ l, b i l * kk l * laurentMonomial D.n (bl l - bnew i), D.K.sum_mem fun l _ => ?_, ?_⟩
    · by_cases h : b i l = 0
      · rw [h, MulZeroClass.zero_mul, MulZeroClass.zero_mul]; exact D.K.zero_mem
      · have hQ : Q₂ i l ≠ 0 := fun h' => h (hb0 i l h')
        have hz := laurentMonomial_sub_mem_K_of_gradingDegree_eq hn0 ((hQdeg i l hQ).trans (hbdeg i).symm)
        exact D.K.mul_mem (D.K.mul_mem (TowerCharts.mem_K_of_mem_O hV (hbO i l)) (hkk l)) hz
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hnl l, _root_.mul_assoc (b i l * kk l), ← laurentMonomial_add_eq_mul hn0, sub_add_cancel, _root_.mul_assoc]
  have hmem : ∀ i, IsInMaximalIdeal D.boundaryNormalization (nnew i) := by
    intro i
    exact Finset.sum_induction _ (IsInMaximalIdeal D.boundaryNormalization) (fun a c ha hc => isInMaximalIdeal_add ha hc)
      isInMaximalIdeal_zero fun l _ => isInMaximalIdeal_mul_left (hbs i l) (hP.mem_maxIdeal l)
  refine ⟨Q₂, ep, nnew, bnew, hqK, hQdeg, hepΛ, hQeq, ⟨hhom, hmem, ?_⟩, hbdeg,
    fun i => ⟨b i, hbs i, ⟨0, (maxSqAddBoundaryIdeal D).zero_mem, by simp [hnnew]⟩, hbres i⟩⟩
  set lb' : Fin e' → D.boundaryNormalization := fun i => ⟨nnew i, (hmem i).1⟩ with hlb'def
  refine ⟨hreg, nb, lb', hnb, fun i => rfl, ?_, hdim⟩
  set bM : Matrix (Fin e') (Fin e') D.boundaryNormalization := fun i l => ⟨b i l, hbs i l⟩ with hbM
  have hlb' : lb' = bM *ᵥ lb := by
    funext i
    apply Subtype.ext
    show nnew i = ((bM *ᵥ lb) i : E)
    rw [Matrix.mulVec, dotProduct, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [MulMemClass.coe_mul, hlb]
  have hdet : IsUnit bM.det := by
    apply isUnit_of_residueRingHom_ne_zero hV
    rw [RingHom.map_det]
    have : (residueRingHom hV).mapMatrix bM = Q₂ := by
      ext i l
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, residueRingHom_apply]
      exact sharpResidue_eq hV (hbs i l) (hbres i l)
    rw [this]; exact hQu.ne_zero
  have hlb_eq : lb = bM⁻¹ *ᵥ lb' := by
    rw [hlb', Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · rw [← hspan]; exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)
    · obtain ⟨hz, hm⟩ := isInMaximalIdeal_iff.1 (hmem i)
      exact hm
  · rw [← hspan, Ideal.span_le]
    rintro x (⟨i, rfl⟩ | ⟨l, rfl⟩)
    · exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)
    · rw [hlb_eq]
      show (bM⁻¹ *ᵥ lb') l ∈ _
      rw [Matrix.mulVec, dotProduct]
      exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr ⟨j, rfl⟩))

end Foliation.AllRanks.Local.TerminalCase

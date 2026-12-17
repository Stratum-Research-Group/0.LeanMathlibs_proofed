import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.FrobeniusApproximation
import Desingularization.LogResolution.UniformizationStates.DistanceViaDerivation
import Desingularization.LogResolution.UniformizationStates.ValuationDistanceBounds
import Desingularization.LogResolution.ThickLocalUniformization.FrobeniusEvaluation
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFiniteEquivalences
open IntermediateField Polynomial
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.OrthogonalPBasis


open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.LogResolution.AlgClosedValuedFields.OrthogonalPBasisTaylor Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

variable (p : ℕ) [hp : Fact p.Prime]

def PolyTermBoundByInfDist : Prop :=
  ∀ (H : Type u) [Field H] [CharP H p] (v : Valuation H ℝ≥0) (E : Subfield H) (z : H), z ^ p ∈ E →
    0 < infDist v z (E : Set H) → ∀ c' : ℝ≥0, 1 ≤ c' → v z ≤ c' * infDist v z (E : Set H) →
    ∀ b : Fin p → H, (∀ j, b j ∈ E) →
      ∀ j, v (b j) * v z ^ (j : ℕ) ≤ c' ^ (p - 1) * v (∑ i, b i * z ^ (i : ℕ))

section
variable {p}
variable {H : Type u} [Field H] [CharP H p]

def kerDerivation (d : Derivation ℤ H H) : IntermediateField (frobeniusFieldRange p H) H where
  carrier := {x | d x = 0}
  mul_mem' {a b} ha hb := by simp_all [Derivation.leibniz]
  add_mem' {a b} ha hb := by simp_all
  algebraMap_mem' c := by
    obtain ⟨y, hy⟩ := exists_pow_eq_of_mem_frobeniusFieldRange p c.2
    show d (c : H) = 0
    rw [← hy, Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  inv_mem' x hx := by
    by_cases h0 : x = 0
    · simp [h0]
    have h1 : d (x * x⁻¹) = 0 := by rw [mul_inv_cancel₀ h0, Derivation.map_one_eq_zero]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [hx, mul_zero, add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left h0

lemma distToIntermediateField_pos_of_derivation (v : Valuation H ℝ≥0) (E : IntermediateField (frobeniusFieldRange p H) H) (x : H)
    (D : Derivation ℤ H H) (C : ℝ≥0) (hC : ∀ g, v (D g) ≤ C * v g) (hE : ∀ h ∈ E, D h = 0)
    (hx : D x = 1) : 0 < distToIntermediateField v E x := by
  have hC0 : 0 < C := by
    by_contra h0; push Not at h0
    have := hC x; rw [hx, map_one] at this
    have : (1 : ℝ≥0) ≤ 0 := this.trans (by rw [nonpos_iff_eq_zero.mp h0, zero_mul])
    exact absurd this (by norm_num)
  refine lt_of_lt_of_le (inv_pos.mpr hC0) (le_distToIntermediateField v E x _ fun h hh => ?_)
  have h1 := hC (x - h)
  rw [map_sub, hx, hE h hh, sub_zero, map_one] at h1
  rw [inv_le_iff_one_le_mul₀' hC0]
  exact h1

lemma infDist_eq_distToIntermediateField (v : Valuation H ℝ≥0) (E : IntermediateField (frobeniusFieldRange p H) H) (x : H) :
    infDist v x ((E.toSubfield : Subfield H) : Set H) = distToIntermediateField v E x := rfl

lemma exists_bounded_pMonomial_expansion_of_hasTowerDecompositionAt (v : Valuation H ℝ≥0) (E0 : IntermediateField (frobeniusFieldRange p H) H) (hE0 : ∀ x ∈ E0, ∃ y : H, y ^ p = x)
    (n : ℕ) (τ : ℕ → H) (c' : ℝ≥0) (g : H)
    (hd : HasTowerDecompositionAt v (p := p) E0 τ c' n g) :
    ∃ a : (Fin n → Fin p) → H, g = ∑ I, (∏ i : Fin n, τ i ^ (I i : ℕ)) * a I ^ p ∧
      ∀ I, v ((∏ i : Fin n, τ i ^ (I i : ℕ)) * a I ^ p) ≤ c' ^ (n * (p - 1)) * v g := by
  classical
  obtain ⟨ι, _, J, b, hb, hJ, hsum, hbd⟩ := hd
  let κ : ι → (Fin n → Fin p) := fun t i => ⟨J t i, hJ t i⟩
  have hmon : ∀ t, ∏ j ∈ Finset.range n, τ j ^ J t j = ∏ i : Fin n, τ i ^ ((κ t i : Fin p) : ℕ) := by
    intro t; rw [Finset.prod_range]
  let s : (Fin n → Fin p) → H := fun I => ∑ t ∈ Finset.univ.filter (fun t => κ t = I), b t
  have hs : ∀ I, s I ∈ E0 := fun I => sum_mem fun t _ => hb t
  choose a ha using fun I => hE0 _ (hs I)
  refine ⟨a, ?_, fun I => ?_⟩
  · rw [hsum]
    simp only [hmon, ha, s, Finset.mul_sum]
    rw [← Finset.sum_fiberwise Finset.univ κ]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun t ht => ?_
    rw [(Finset.mem_filter.mp ht).2]
  · rw [ha, Finset.mul_sum]
    apply Valuation.map_sum_le
    intro t ht
    rw [← (Finset.mem_filter.mp ht).2, ← hmon]
    exact hbd t

lemma isPIndependent_of_linearIndependent_pMonomial {n : ℕ} (τ : Fin n → H)
    (hli : LinearIndependent (frobeniusFieldRange p H) (pMonomial p τ)) : IsPIndependent p τ := by
  intro b hb J
  have h0 : ∑ I, (⟨b I ^ p, pow_mem_frobeniusFieldRange p _⟩ : frobeniusFieldRange p H) • pMonomial p τ I = 0 := by
    rw [← hb]; refine Finset.sum_congr rfl fun I _ => ?_
    rw [Subfield.smul_def, smul_eq_mul, mul_comm]
  have := Fintype.linearIndependent_iff.mp hli _ h0 J
  have h1 : b J ^ p = 0 := congrArg Subtype.val this
  exact pow_eq_zero_iff hp.out.ne_zero |>.mp h1

end

theorem existsOrthogonalPBasis_of_polyTermBoundByInfDist (hC : PolyTermBoundByInfDist.{u} p) : ExistsOrthogonalPBasis.{u} p := by
  intro H _ _ v hthick hdeg c hc
  classical
  obtain ⟨n, a, ha⟩ := hdeg
  obtain ⟨d, Cd, hd1, hdC⟩ := Desingularization.LogResolution.ThickLocalUniformization.existsBoundedDualDerivationsOfThick p H v n a ((isPBasis_iff_isPBasis p a).2 ha) hthick
  let F : Subfield H := frobeniusFieldRange p H
  let σ' : ℕ → H := fun j => if h : j < n then a ⟨j, h⟩ else 0
  have hσ' : ∀ j (h : j < n), σ' j = a ⟨j, h⟩ := fun j h => dif_pos h
  let EK : ℕ → IntermediateField (frobeniusFieldRange p H) H := fun i => adjoin (frobeniusFieldRange p H) (σ' '' Set.Iio i)
  have hσmem : ∀ i j, j < i → σ' j ∈ EK i := fun i j hj =>
    subset_adjoin (frobeniusFieldRange p H) _ ⟨j, hj, rfl⟩
  have hFmem : ∀ i (y : H), y ^ p ∈ EK i := fun i y =>
    IntermediateField.algebraMap_mem (EK i) (⟨y ^ p, pow_mem_frobeniusFieldRange p y⟩ : frobeniusFieldRange p H)
  have hker : ∀ i (hi : i < n), ∀ x ∈ EK i, d ⟨i, hi⟩ x = 0 := by
    intro i hi x hx
    have hle : EK i ≤ kerDerivation (d ⟨i, hi⟩) := by
      rw [adjoin_le_iff]
      rintro x ⟨j, hj, rfl⟩
      have hjn : j < n := lt_trans hj hi
      show d ⟨i, hi⟩ (σ' j) = 0
      rw [hσ' j hjn, hd1, if_neg]
      intro h; rw [Fin.mk.injEq] at h; exact (ne_of_lt (Set.mem_Iio.mp hj)) h.symm
    exact hle hx
  have hpos : ∀ i (hi : i < n), 0 < distToIntermediateField v (EK i) (σ' i) := by
    intro i hi
    refine distToIntermediateField_pos_of_derivation v (EK i) (σ' i) _ Cd (hdC ⟨i, hi⟩) (hker i hi) ?_
    rw [hσ' i hi, hd1, if_pos rfl]
  obtain ⟨c', hc'1, hc'c⟩ := exists_one_lt_pow_le (n * (p - 1)) c hc
  have hchoose : ∀ i, ∃ h ∈ EK i, i < n → v (σ' i - h) < c' * distToIntermediateField v (EK i) (σ' i) := by
    intro i
    by_cases hi : i < n
    · have hlt : distToIntermediateField v (EK i) (σ' i) < c' * distToIntermediateField v (EK i) (σ' i) :=
        lt_mul_left (hpos i hi) hc'1
      obtain ⟨⟨h, hh⟩, hlt'⟩ := exists_lt_of_ciInf_lt hlt
      exact ⟨h, hh, fun _ => hlt'⟩
    · exact ⟨0, zero_mem _, fun h => absurd h hi⟩
  choose hh hhmem hhlt using hchoose
  let τ' : ℕ → H := fun i => σ' i - hh i
  have hσp : ∀ i, σ' i ^ p ∈ EK i := fun i => hFmem i _
  have hτp : ∀ i < n, τ' i ^ p ∈ EK i := fun i _ => by
    show (σ' i - hh i) ^ p ∈ EK i
    rw [sub_pow_char]; exact sub_mem (hσp i) (pow_mem (hhmem i) _)
  have hstep : ∀ i < n, ∀ G : Polynomial (EK i), G.natDegree < p → ∀ j,
      v (G.coeff j : H) * v (τ' i) ^ j ≤ c' ^ (p - 1) * v (aeval (τ' i) G) := by
    intro i hi G hG j
    have hd := distToIntermediateField_le_sub_of_mem v (EK i) (σ' i) (hh i) (hhmem i)
    have hpos' : 0 < distToIntermediateField v (EK i) (τ' i) := lt_of_lt_of_le (hpos i hi) hd
    have hρ : v (τ' i) ≤ c' * distToIntermediateField v (EK i) (τ' i) :=
      (hhlt i hi).le.trans (mul_le_mul' le_rfl hd)
    by_cases hj : j < p
    · have key := hC H v (EK i).toSubfield (τ' i) (hτp i hi) (by rw [infDist_eq_distToIntermediateField]; exact hpos') c' hc'1.le
        (by rw [infDist_eq_distToIntermediateField]; exact hρ) (fun l => (G.coeff l : H)) (fun l => (G.coeff l).2) ⟨j, hj⟩
      have hev : aeval (τ' i) G = ∑ l : Fin p, (G.coeff l : H) * τ' i ^ (l : ℕ) := by
        rw [aeval_eq_sum_range' hG, ← Fin.sum_univ_eq_sum_range (fun l => G.coeff l • τ' i ^ l)]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Algebra.smul_def]; rfl
      rw [hev]; exact key
    · have : G.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      rw [this]; simp
  have hrep : ∀ i < n, ∀ g ∈ EK (i + 1), ∃ P : Polynomial (EK i), aeval (τ' i) P = g := by
    intro i hi g hg
    have hint : IsIntegral (EK i) (σ' i) := by
      refine ⟨X ^ p - C ⟨σ' i ^ p, hσp i⟩, monic_X_pow_sub_C _ hp.out.ne_zero, ?_⟩
      simp
    have hle : EK (i + 1) ≤ ((EK i)⟮σ' i⟯).restrictScalars (frobeniusFieldRange p H) := by
      rw [adjoin_le_iff]
      rintro x ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
      · exact IntermediateField.algebraMap_mem ((EK i)⟮σ' i⟯) (⟨σ' j, hσmem i j hj⟩ : EK i)
      · subst hj; exact mem_adjoin_simple_self (EK j) (σ' j)
    obtain ⟨P, hP⟩ := exists_aeval_eq_of_mem_adjoin_simple (EK i) (σ' i) g hint (hle hg)
    exact ⟨P.comp (X + C ⟨hh i, hhmem i⟩), by rw [aeval_sub_comp_X_add_C, hP]⟩
  have hdec := hasTowerDecompositionAt_of_le_of_mem v EK τ' c' n hτp hstep hrep n le_rfl
  have htop : ∀ g : H, g ∈ EK n := by
    intro g
    obtain ⟨b, hb, -⟩ := ha g
    rw [hb]
    refine sum_mem fun I _ => mul_mem (prod_mem fun i _ => pow_mem ?_ _) (hFmem n _)
    rw [← hσ' i i.2]; exact hσmem n i i.2
  have hE0 : ∀ x ∈ EK 0, ∃ y : H, y ^ p = x := by
    intro x hx
    have hle : EK 0 ≤ ⊥ := by
      rw [adjoin_le_iff]
      rintro x ⟨j, hj, rfl⟩
      exact absurd hj (Nat.not_lt_zero _)
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp (hle hx)
    obtain ⟨z, hz⟩ := exists_pow_eq_of_mem_frobeniusFieldRange p y.2
    exact ⟨z, by rw [hz, ← hy]; rfl⟩
  have hexp : ∀ g : H, ∃ b : (Fin n → Fin p) → H,
      g = ∑ I, (∏ i : Fin n, τ' i ^ (I i : ℕ)) * b I ^ p ∧
      ∀ I, v ((∏ i : Fin n, τ' i ^ (I i : ℕ)) * b I ^ p) ≤ c' ^ (n * (p - 1)) * v g :=
    fun g => exists_bounded_pMonomial_expansion_of_hasTowerDecompositionAt v (EK 0) hE0 n τ' c' g (hdec g (htop g))
  let τ : Fin n → H := fun i => τ' i
  have hspan : ∀ f : H, ∃ b : (Fin n → Fin p) → H, f = ∑ I, pMonomial p τ I * b I ^ p :=
    fun f => (hexp f).imp fun b hb => hb.1
  have hli : LinearIndependent (frobeniusFieldRange p H) (pMonomial p τ) := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ ?_
    · intro f _
      exact (mem_span_pMonomial_iff_exists_sum p f).2 (hspan f)
    · rw [finrank_frobeniusFieldRange_eq_pow_card_of_isPBasis p ha]; simp
  have hpb : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p τ := isPBasis_of_forall_eq_sum_of_isPIndependent p hspan (isPIndependent_of_linearIndependent_pMonomial τ hli)
  refine ⟨n, τ, (isPBasis_iff_isPBasis p τ).2 hpb, fun g => ?_⟩
  obtain ⟨b, hb1, hb2⟩ := hexp g
  exact ⟨b, hb1, fun I => (hb2 I).trans (by gcongr)⟩

def ExistsCompleteAlgClosedIsometricExtension : Prop :=
  ∀ (H : Type u) [Field H] [CharP H p] (v : Valuation H ℝ≥0),
    ∃ (Ω : Type u) (_ : Field Ω) (_ : CharP Ω p) (_ : IsAlgClosed Ω) (w : Valuation Ω ℝ≥0) (ι : H →+* Ω),
      ThickLocalUniformization.IsCompleteValuation w ∧ ∀ x, w (ι x) = v x

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

lemma max_le_mul_sub_of_infDist (E : Set Ω) (z r : Ω) (c' : ℝ≥0) (hc : 1 ≤ c')
    (hρ : w z ≤ c' * infDist w z E) (hd : infDist w z E ≤ w (z - r)) :
    max (w z) (w r) ≤ c' * w (z - r) := by
  rcases le_or_gt (w r) (w z) with h | h
  · rw [max_eq_left h]; exact hρ.trans (by gcongr)
  · rw [max_eq_right h.le, Valuation.map_sub_eq_of_lt_right _ h]
    exact le_mul_of_one_le_left zero_le hc
end

theorem polyTermBoundByInfDist_of_existsCompleteAlgClosedIsometricExtension (hA : ExistsCompleteAlgClosedIsometricExtension.{u} p) (h4 : InseparableRootFreeAndDerivBound.{u} p) : PolyTermBoundByInfDist.{u} p := by
  intro H _ _ v E z hzp hpos c' hc hρ b hb j
  classical
  by_cases hbj : b j = 0
  · rw [hbj, map_zero, zero_mul]; exact zero_le
  obtain ⟨Ω, _, _, _, w, ι, hcw, hι⟩ := hA H v
  set E' : Subfield Ω := E.map ι with hE'
  have hd : infDist w (ι z) (E' : Set Ω) = infDist v z (E : Set H) := by
    apply le_antisymm
    · apply le_ciInf; rintro ⟨c, hc⟩
      show infDist w (ι z) (E' : Set Ω) ≤ v (z - c)
      rw [← hι, map_sub]
      exact ciInf_le (OrderBot.bddBelow _) (⟨ι c, Subfield.mem_map.2 ⟨c, hc, rfl⟩⟩ : (E' : Set Ω))
    · apply le_ciInf; rintro ⟨c, hc⟩
      obtain ⟨c0, hc0, rfl⟩ := Subfield.mem_map.1 hc
      show infDist v z (E : Set H) ≤ w (ι z - ι c0)
      rw [← map_sub, hι]
      exact ciInf_le (OrderBot.bddBelow _) (⟨c0, hc0⟩ : (E : Set H))
  have hzp' : ι z ^ p ∈ E' := Subfield.mem_map.2 ⟨z ^ p, hzp, map_pow _ _ _⟩
  have hpos' : 0 < infDist w (ι z) (E' : Set Ω) := by rw [hd]; exact hpos
  have hz' : ι z ∉ E' := by
    intro hz
    have h1 : infDist w (ι z) (E' : Set Ω) ≤ w (ι z - ι z) :=
      ciInf_le (OrderBot.bddBelow _) (⟨ι z, hz⟩ : (E' : Set Ω))
    rw [sub_self, map_zero] at h1
    exact absurd (le_antisymm h1 zero_le) hpos'.ne'
  have hρ' : w (ι z) ≤ c' * infDist w (ι z) (E' : Set Ω) := by rw [hd, hι]; exact hρ
  have h4' := (h4 Ω w hcw E' (ι z) hzp' hz' hpos').1
  set P : Polynomial Ω := ∑ l : Fin p, C (ι (b l)) * X ^ (l : ℕ) with hPdef
  have hcoef : ∀ m, P.coeff m = ∑ l : Fin p, if m = (l : ℕ) then ι (b l) else 0 := by
    intro m
    rw [hPdef, finsetSum_coeff]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [coeff_C_mul, coeff_X_pow]; split_ifs <;> simp
  have hcoefj : P.coeff j = ι (b j) := by
    rw [hcoef, Finset.sum_eq_single j]
    · simp
    · intro l _ hl; rw [if_neg]; intro h; exact hl (Fin.ext h.symm)
    · intro h; exact absurd (Finset.mem_univ j) h
  have hcoefE : ∀ m, P.coeff m ∈ E' := by
    intro m; rw [hcoef]
    refine sum_mem fun l _ => ?_
    split_ifs
    · exact Subfield.mem_map.2 ⟨b l, hb l, rfl⟩
    · exact zero_mem _
  have hP0 : P ≠ 0 := by
    intro h0
    have := hcoefj; rw [h0, coeff_zero] at this
    exact hbj (ι.injective (by rw [← this, map_zero]))
  have hPdeg : P.natDegree < p := by
    rw [natDegree_lt_iff_degree_lt hP0]; exact degree_sum_fin_lt _
  have hcard : Multiset.card P.roots = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  set Q := (P.roots.map fun r => X - C r).prod
  have hroot : ∀ r ∈ P.roots, max (w (ι z)) (w r) ≤ c' * w (ι z - r) := by
    intro r hr
    have hr' : P.eval r = 0 := (mem_roots hP0).mp hr
    exact max_le_mul_sub_of_infDist w _ (ι z) r c' hc hρ' (h4' P hP0 hPdeg hcoefE r hr')
  have hcoefQ : P.coeff j = P.leadingCoeff * Q.coeff j := by
    conv_lhs => rw [← hfac]
    rw [coeff_C_mul]
  have heval : P.eval (ι z) = P.leadingCoeff * (P.roots.map fun r => ι z - r).prod := by
    conv_lhs => rw [← hfac]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    congr 2; apply Multiset.map_congr rfl; intro r _; simp
  have hevι : P.eval (ι z) = ι (∑ i, b i * z ^ (i : ℕ)) := by
    rw [hPdef, eval_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [eval_mul, eval_C, eval_X_pow, map_mul, map_pow]
  have hQ := valuation_coeff_prod_X_sub_C_mul_pow_le w (ι z) P.roots j
  have h2 : (P.roots.map fun r => max (w (ι z)) (w r)).prod ≤
      (P.roots.map fun r => c' * w (ι z - r)).prod :=
    Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => zero_le) hroot
  have h3 : (P.roots.map fun r => c' * w (ι z - r)).prod =
      c' ^ Multiset.card P.roots * w (P.roots.map fun r => ι z - r).prod := by
    rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, map_multiset_prod,
      Multiset.map_map]
    rfl
  have h4'' : c' ^ Multiset.card P.roots ≤ c' ^ (p - 1) :=
    pow_le_pow_right₀ hc (by omega)
  have key : w (P.coeff j) * w (ι z) ^ (j : ℕ) ≤ c' ^ (p - 1) * w (P.eval (ι z)) := by
    rw [hcoefQ, heval, map_mul, map_mul, mul_assoc]
    calc w P.leadingCoeff * (w (Q.coeff j) * w (ι z) ^ (j : ℕ))
        ≤ w P.leadingCoeff * (c' ^ Multiset.card P.roots * w (P.roots.map fun r => ι z - r).prod) := by
          exact mul_le_mul' le_rfl (hQ.trans (h2.trans h3.le))
      _ ≤ w P.leadingCoeff * (c' ^ (p - 1) * w (P.roots.map fun r => ι z - r).prod) := by gcongr
      _ = _ := by ring
  rw [hcoefj, hevι, hι, hι, hι] at key
  exact key

theorem existsOrthogonalPBasis_of_existsCompleteAlgClosedIsometricExtension (hA : ExistsCompleteAlgClosedIsometricExtension.{u} p) (h4 : InseparableRootFreeAndDerivBound.{u} p) : ExistsOrthogonalPBasis.{u} p :=
  existsOrthogonalPBasis_of_polyTermBoundByInfDist p (polyTermBoundByInfDist_of_existsCompleteAlgClosedIsometricExtension p hA h4)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.OrthogonalPBasis

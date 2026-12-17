import Foliation.Curves.LocalToGlobal.HenselChartStatements
import Foliation.Curves.Local.Derivations.ChartChangeMatrixEntries

open Polynomial

universe u

namespace Foliation.Curves.LocalToGlobal.CoordinateDerivation

open Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem derivation_eval_polynomial {A : Type*} [Field A] [Algebra k A] (D : Derivation k A A) (q : A[X])
    (a : A) : D (q.eval a) =
      (∑ i ∈ Finset.range (q.natDegree + 1), D (q.coeff i) * a ^ i) + q.derivative.eval a * D a := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.derivative_eval, Polynomial.sum_over_range _ (by simp),
    _root_.map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
  ring

variable {K : IntermediateField k Ω}

theorem derivationToFun_eq_apply (τ : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) {a : Ω} (h : a ∈ algClosureInCompletion K) :
    derivationToFun τ a = ((τ ⟨a, h⟩ : algClosureInCompletion K) : Ω) := by
  unfold derivationToFun; rw [dif_pos h]

def stableSubfield (τ : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (E : IntermediateField k Ω) : IntermediateField k Ω where
  carrier := {a | ∃ h : a ∈ algClosureInCompletion K, a ∈ E ∧ ((τ ⟨a, h⟩ : algClosureInCompletion K) : Ω) ∈ E}
  mul_mem' := by
    rintro a b ⟨ha, haE, hDa⟩ ⟨hb, hbE, hDb⟩
    refine ⟨(algClosureInCompletion K).mul_mem ha hb, E.mul_mem haE hbE, ?_⟩
    have : (⟨a * b, (algClosureInCompletion K).mul_mem ha hb⟩ : algClosureInCompletion K) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [this, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    push_cast
    exact E.add_mem (E.mul_mem haE hDb) (E.mul_mem hbE hDa)
  add_mem' := by
    rintro a b ⟨ha, haE, hDa⟩ ⟨hb, hbE, hDb⟩
    refine ⟨(algClosureInCompletion K).add_mem ha hb, E.add_mem haE hbE, ?_⟩
    have : (⟨a + b, (algClosureInCompletion K).add_mem ha hb⟩ : algClosureInCompletion K) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
    rw [this, _root_.map_add]
    push_cast
    exact E.add_mem hDa hDb
  algebraMap_mem' := by
    intro c
    refine ⟨(algClosureInCompletion K).algebraMap_mem c, E.algebraMap_mem c, ?_⟩
    have : (⟨algebraMap k Ω c, (algClosureInCompletion K).algebraMap_mem c⟩ : algClosureInCompletion K) = algebraMap k (algClosureInCompletion K) c := rfl
    rw [this, Derivation.map_algebraMap]
    exact E.zero_mem
  inv_mem' := by
    rintro a ⟨ha, haE, hDa⟩
    refine ⟨(algClosureInCompletion K).inv_mem ha, E.inv_mem haE, ?_⟩
    have : (⟨a⁻¹, (algClosureInCompletion K).inv_mem ha⟩ : algClosureInCompletion K) = (⟨a, ha⟩ : algClosureInCompletion K)⁻¹ := rfl
    rw [this, Derivation.leibniz_inv, smul_eq_mul]
    push_cast
    exact E.mul_mem (E.neg_mem (pow_mem (E.inv_mem haE) 2)) hDa

theorem mem_stableSubfield {τ : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)} {E : IntermediateField k Ω} {a : Ω} :
    a ∈ stableSubfield τ E ↔ a ∈ algClosureInCompletion K ∧ a ∈ E ∧ derivationToFun τ a ∈ E := by
  constructor
  · rintro ⟨h, h1, h2⟩; exact ⟨h, h1, by rwa [derivationToFun_eq_apply τ h]⟩
  · rintro ⟨h, h1, h2⟩; exact ⟨h, h1, by rwa [derivationToFun_eq_apply τ h] at h2⟩

theorem aeval_mem_relAlgClosure (E : IntermediateField k Ω) {a : Ω} (ha : a ∈ relAlgClosure E) (r : E[X]) :
    Polynomial.aeval a r ∈ relAlgClosure E := by
  rw [Polynomial.aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact (relAlgClosure E).mul_mem (le_relAlgClosure E (r.coeff i).2) (pow_mem ha i)

theorem mem_stableSubfield_relAlgClosure [CharZero k] (τ : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) {E : IntermediateField k Ω}
    (hE : ∀ a ∈ E, a ∈ stableSubfield τ E) (hEK : relAlgClosure E ≤ algClosureInCompletion K) : ∀ a ∈ relAlgClosure E, a ∈ stableSubfield τ (relAlgClosure E) := by
  intro a ha
  have hint : IsIntegral E a := (mem_relAlgClosure_iff E a).1 ha
  have haL : a ∈ algClosureInCompletion K := hEK ha
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have hEL : E ≤ algClosureInCompletion K := fun b hb => (hE b hb).1
  set p := minpoly E a with hp
  let φ : E →+* algClosureInCompletion K := (IntermediateField.inclusion hEL).toRingHom
  set q := p.map φ with hq
  have hcoe : ∀ r : E[X], (((r.map φ).eval (⟨a, haL⟩ : algClosureInCompletion K) : algClosureInCompletion K) : Ω) = Polynomial.aeval a r := by
    intro r
    rw [Polynomial.eval_map, Polynomial.aeval_def]
    have := Polynomial.hom_eval₂ r φ ((algClosureInCompletion K).val.toRingHom) (⟨a, haL⟩ : algClosureInCompletion K)
    have hc : ((algClosureInCompletion K).val.toRingHom).comp φ = algebraMap E Ω := RingHom.ext fun _ => rfl
    rw [hc] at this
    exact this
  have h0 : q.eval (⟨a, haL⟩ : algClosureInCompletion K) = 0 := by
    apply Subtype.ext
    rw [hq, hcoe]
    simp [hp, minpoly.aeval]
  have hd : q.derivative.eval (⟨a, haL⟩ : algClosureInCompletion K) ≠ 0 := by
    intro h
    have h' := congrArg (fun z : algClosureInCompletion K => (z : Ω)) h
    simp only [hq, Polynomial.derivative_map] at h'
    rw [hcoe] at h'
    exact (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval E a) (by simpa using h')
  have hf := derivation_eval_polynomial τ q (⟨a, haL⟩ : algClosureInCompletion K)
  rw [h0, _root_.map_zero] at hf
  have hsol : τ ⟨a, haL⟩ = -(∑ i ∈ Finset.range (q.natDegree + 1), τ (q.coeff i) * (⟨a, haL⟩ : algClosureInCompletion K) ^ i) /
      q.derivative.eval (⟨a, haL⟩ : algClosureInCompletion K) := by
    rw [eq_div_iff hd]
    linear_combination (-1 : algClosureInCompletion K) * hf
  refine ⟨haL, ha, ?_⟩
  rw [hsol]
  push_cast
  refine (relAlgClosure E).div_mem ((relAlgClosure E).neg_mem (sum_mem fun i _ => ?_)) ?_
  · refine (relAlgClosure E).mul_mem ?_ (pow_mem ha i)
    have hc : ((q.coeff i : algClosureInCompletion K) : Ω) ∈ E := by
      rw [hq, Polynomial.coeff_map]; exact (p.coeff i).2
    have := (hE _ hc).2.2
    exact le_relAlgClosure E this
  · have := hcoe p.derivative
    rw [← Polynomial.derivative_map] at this
    rw [this]
    exact aeval_mem_relAlgClosure E ha _

end Foliation.Curves.LocalToGlobal.CoordinateDerivation

namespace Foliation.Curves.LocalToGlobal.CoordinateDerivation

open Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω] {K : IntermediateField k Ω}
variable (τ : Derivation k (algClosureInCompletion K) (algClosureInCompletion K))

theorem derivationToFun_mul_of_mem {a b : Ω} (ha : a ∈ algClosureInCompletion K) (hb : b ∈ algClosureInCompletion K) :
    derivationToFun τ (a * b) = a * derivationToFun τ b + b * derivationToFun τ a := by
  rw [derivationToFun_eq_apply τ ha, derivationToFun_eq_apply τ hb, derivationToFun_eq_apply τ ((algClosureInCompletion K).mul_mem ha hb)]
  have : (⟨a * b, (algClosureInCompletion K).mul_mem ha hb⟩ : algClosureInCompletion K) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
  rw [this, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; push_cast; ring

theorem derivationToFun_add_of_mem {a b : Ω} (ha : a ∈ algClosureInCompletion K) (hb : b ∈ algClosureInCompletion K) :
    derivationToFun τ (a + b) = derivationToFun τ a + derivationToFun τ b := by
  rw [derivationToFun_eq_apply τ ha, derivationToFun_eq_apply τ hb, derivationToFun_eq_apply τ ((algClosureInCompletion K).add_mem ha hb)]
  have : (⟨a + b, (algClosureInCompletion K).add_mem ha hb⟩ : algClosureInCompletion K) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
  rw [this, _root_.map_add]; push_cast; ring

theorem derivationToFun_sub_of_mem {a b : Ω} (ha : a ∈ algClosureInCompletion K) (hb : b ∈ algClosureInCompletion K) :
    derivationToFun τ (a - b) = derivationToFun τ a - derivationToFun τ b := by
  rw [derivationToFun_eq_apply τ ha, derivationToFun_eq_apply τ hb, derivationToFun_eq_apply τ ((algClosureInCompletion K).sub_mem ha hb)]
  have : (⟨a - b, (algClosureInCompletion K).sub_mem ha hb⟩ : algClosureInCompletion K) = ⟨a, ha⟩ - ⟨b, hb⟩ := rfl
  rw [this, _root_.map_sub]; push_cast; ring

theorem derivationToFun_inv_of_mem {a : Ω} (ha : a ∈ algClosureInCompletion K) : derivationToFun τ a⁻¹ = -(a⁻¹ ^ 2) * derivationToFun τ a := by
  rw [derivationToFun_eq_apply τ ha, derivationToFun_eq_apply τ ((algClosureInCompletion K).inv_mem ha)]
  have : (⟨a⁻¹, (algClosureInCompletion K).inv_mem ha⟩ : algClosureInCompletion K) = (⟨a, ha⟩ : algClosureInCompletion K)⁻¹ := rfl
  rw [this, Derivation.leibniz_inv, smul_eq_mul]; push_cast; ring

theorem derivationToFun_one : derivationToFun τ (1 : Ω) = 0 := by
  rw [derivationToFun_eq_apply τ (one_mem _)]
  have : (⟨1, one_mem _⟩ : algClosureInCompletion K) = 1 := rfl
  rw [this, Derivation.map_one_eq_zero]; rfl

theorem derivationToFun_div_of_mem {a b : Ω} (ha : a ∈ algClosureInCompletion K) (hb : b ∈ algClosureInCompletion K) (hb0 : b ≠ 0) :
    derivationToFun τ (a / b) = derivationToFun τ a / b - a / b * (derivationToFun τ b / b) := by
  rw [div_eq_mul_inv, derivationToFun_mul_of_mem τ ha ((algClosureInCompletion K).inv_mem hb), derivationToFun_inv_of_mem τ hb]
  field_simp
  ring

noncomputable def logDerivative (a : Ω) : Ω := derivationToFun τ a / a

theorem logDerivative_mul {a b : Ω} (ha : a ∈ algClosureInCompletion K) (hb : b ∈ algClosureInCompletion K) (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    logDerivative τ (a * b) = logDerivative τ a + logDerivative τ b := by
  unfold logDerivative; rw [derivationToFun_mul_of_mem τ ha hb]; field_simp; ring

theorem logDerivative_inv {a : Ω} (ha : a ∈ algClosureInCompletion K) (ha0 : a ≠ 0) : logDerivative τ a⁻¹ = -logDerivative τ a := by
  unfold logDerivative; rw [derivationToFun_inv_of_mem τ ha]; field_simp

theorem logDerivative_one : logDerivative τ (1 : Ω) = 0 := by unfold logDerivative; rw [derivationToFun_one]; simp

theorem logDerivative_zpow {a : Ω} (ha : a ∈ algClosureInCompletion K) (ha0 : a ≠ 0) (n : ℤ) : logDerivative τ (a ^ n) = n * logDerivative τ a := by
  induction n using Int.induction_on with
  | zero => simp [logDerivative_one]
  | succ n ih =>
    rw [zpow_add_one₀ ha0, logDerivative_mul τ (zpow_mem ha _) ha (zpow_ne_zero _ ha0) ha0, ih]; push_cast; ring
  | pred n ih =>
    rw [zpow_sub_one₀ ha0, logDerivative_mul τ (zpow_mem ha _) ((algClosureInCompletion K).inv_mem ha) (zpow_ne_zero _ ha0)
      (inv_ne_zero ha0), ih, logDerivative_inv τ ha ha0]; push_cast; ring

theorem exists_rat_derivationToFun_xpow [CharZero k] {F : MonomialFrame K} (hF : F.IsMonomialFrame) (hx : ∀ i, ∃ q : ℚ, derivationToFun τ (F.valueCoord i) = q * F.valueCoord i)
    {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) : ∃ q : ℚ, derivationToFun τ (F.valuePow γ) = q * F.valuePow γ := by
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have hmem : ∀ {δ : ℝ}, δ ∈ divisibleValueGroup K → F.valuePow δ ∈ algClosureInCompletion K := fun hδ => hF.valuePow_mem _ hδ
  have hne : ∀ {δ : ℝ}, δ ∈ divisibleValueGroup K → F.valuePow δ ≠ 0 := fun hδ => hF.valuePow_ne_zero _ hδ
  have key : ∃ q : ℚ, logDerivative τ (F.valuePow γ) = q := by
    refine (Submodule.span_induction (p := fun x _ => x ∈ divisibleValueGroup K ∧ ∃ q : ℚ, logDerivative τ (F.valuePow x) = q)
      ?_ ?_ ?_ ?_ (hF.valueCoord_span γ hγ)).2
    · rintro _ ⟨i, rfl⟩
      refine ⟨addValReal_x_mem_divisibleValueGroup hF i, ?_⟩
      obtain ⟨q, hq⟩ := hx i
      refine ⟨q, ?_⟩
      unfold logDerivative; rw [hF.valuePow_valueCoord, hq]; field_simp [hF.valueCoord_ne_zero i]
    · exact ⟨(divisibleValueGroup K).zero_mem, 0, by rw [Local.Derivations.xpow_zero hF, logDerivative_one]; simp⟩
    · rintro x y - - ⟨hx, q1, hq1⟩ ⟨hy, q2, hq2⟩
      refine ⟨add_mem hx hy, q1 + q2, ?_⟩
      rw [hF.valuePow_add x hx y hy, logDerivative_mul τ (hmem hx) (hmem hy) (hne hx) (hne hy), hq1, hq2]; push_cast; ring
    · rintro a x - ⟨hx, q, hq⟩
      have hax : a • x ∈ divisibleValueGroup K := Submodule.smul_mem _ a hx
      refine ⟨hax, a * q, ?_⟩
      have keyE : ((a.den : ℤ) • (a • x) : ℝ) = a.num • x := by
        rw [zsmul_eq_mul, zsmul_eq_mul, Rat.smul_def, ← mul_assoc]
        congr 1
        have := congrArg (fun q : ℚ => (q : ℝ)) (Rat.den_mul_eq_num a)
        push_cast at this
        exact this
      have hpow : F.valuePow (a • x) ^ (a.den : ℤ) = F.valuePow x ^ a.num := by
        rw [← xpow_zsmul hF hax, keyE, xpow_zsmul hF hx]
      have h1 := logDerivative_zpow τ (hmem hax) (hne hax) (a.den : ℤ)
      rw [hpow, logDerivative_zpow τ (hmem hx) (hne hx), hq] at h1
      have hden' : ((a.den : ℤ) : Ω) ≠ 0 := by exact_mod_cast a.den_nz
      have h2 : logDerivative τ (F.valuePow (a • x)) = (a.num : Ω) * q / ((a.den : ℤ) : Ω) := by
        rw [eq_div_iff hden']; linear_combination (-1 : Ω) * h1
      rw [h2, Rat.cast_mul, Rat.cast_def a]; push_cast; field_simp
  obtain ⟨q, hq⟩ := key
  refine ⟨q, ?_⟩
  unfold logDerivative at hq
  rw [div_eq_iff (hne hγ)] at hq
  rw [hq]

end Foliation.Curves.LocalToGlobal.CoordinateDerivation

namespace Foliation.Curves.LocalToGlobal.CoordinateDerivation

open Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω] {K : IntermediateField k Ω}

structure IsDualCoordinateDerivation (F : MonomialFrame K) (T : BlockTower Ω) (τ : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) : Prop where
  onMonomialCoords : ∀ i, ∃ q : ℚ, derivationToFun τ (F.valueCoord i) = q * F.valueCoord i
  onTranscendentalCoords : ∀ j, derivationToFun τ (F.residueCoord j) = 0 ∨ derivationToFun τ (F.residueCoord j) = 1
  onTowerCoords : ∀ p, derivationToFun τ (T.elemAt p) = 0 ∨ derivationToFun τ (T.elemAt p) = 1

theorem stableSubfield_mono {τ : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)} {E E' : IntermediateField k Ω} (h : E ≤ E') {a : Ω}
    (ha : a ∈ stableSubfield τ E) : a ∈ stableSubfield τ E' := by
  obtain ⟨h1, h2, h3⟩ := ha
  exact ⟨h1, h h2, h h3⟩

theorem mem_of_eq_zero_or_eq_one (E : IntermediateField k Ω) {v : Ω} (hv : v = 0 ∨ v = 1) : v ∈ E := by
  rcases hv with rfl | rfl
  · exact E.zero_mem
  · exact E.one_mem

theorem mem_stableSubfield_towerField [CharZero k] {F : MonomialFrame K} {T : BlockTower Ω} (hF : F.IsMonomialFrame) (hT : T.IsBlockTower F)
    (τ : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (hc : IsDualCoordinateDerivation F T τ) :
    ∀ j, ∀ a ∈ T.stageField F j, a ∈ stableSubfield τ (T.stageField F j) := by
  intro j
  induction j with
  | zero =>
    show ∀ a ∈ relAlgClosure (frameField F), a ∈ stableSubfield τ (relAlgClosure (frameField F))
    refine mem_stableSubfield_relAlgClosure τ ?_ (frameFieldAlgClosure_le_Ka hF)
    have : frameField F ≤ stableSubfield τ (frameField F) := by
      unfold frameField
      rw [IntermediateField.adjoin_le_iff]
      rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · refine mem_stableSubfield.2 ⟨le_relAlgClosure K (hF.valueCoord_mem i), x_mem_frameField i, ?_⟩
        obtain ⟨q, hq⟩ := hc.onMonomialCoords i
        rw [hq]
        exact (frameField F).mul_mem (SubfieldClass.ratCast_mem _ q) (x_mem_frameField i)
      · exact mem_stableSubfield.2 ⟨le_relAlgClosure K (hF.residueCoord_mem j), t_mem_frameField j, mem_of_eq_zero_or_eq_one _ (hc.onTranscendentalCoords j)⟩
    exact fun a ha => this ha
  | succ j ih =>
    by_cases h : j < T.numBlocks
    · rw [T.L_succ_of_lt F h]
      have hK : relAlgClosureAdjoin (T.stageField F j) (Set.range (T.generator ⟨j, h⟩)) ≤ algClosureInCompletion K := by
        rw [← T.L_succ_of_lt F h]; exact T.L_le_Ka hF hT (j + 1)
      refine mem_stableSubfield_relAlgClosure τ ?_ hK
      set E := IntermediateField.adjoin k ((T.stageField F j : Set Ω) ∪ Set.range (T.generator ⟨j, h⟩)) with hEdef
      have : E ≤ stableSubfield τ E := by
        rw [hEdef, IntermediateField.adjoin_le_iff]
        refine Set.union_subset (fun a ha => stableSubfield_mono ?_ (ih a ha)) ?_
        · exact fun b hb => IntermediateField.subset_adjoin _ _ (Or.inl hb)
        · rintro _ ⟨t, rfl⟩
          have hy : T.generator ⟨j, h⟩ t ∈ algClosureInCompletion K := T.L_le_Ka hF hT (j + 1) (T.y_mem_L_succ F ⟨j, h⟩ t)
          refine mem_stableSubfield.2 ⟨hy, IntermediateField.subset_adjoin _ _ (Or.inr ⟨t, rfl⟩), ?_⟩
          exact mem_of_eq_zero_or_eq_one _ (hc.onTowerCoords ⟨⟨j, h⟩, t⟩)
      exact fun a ha => this ha
    · rw [T.L_succ_of_not_lt F h]; exact ih

end Foliation.Curves.LocalToGlobal.CoordinateDerivation

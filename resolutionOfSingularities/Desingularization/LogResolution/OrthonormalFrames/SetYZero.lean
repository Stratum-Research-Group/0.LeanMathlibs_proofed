import Desingularization.LogResolution.OrthonormalFrames.EvalSeriesVia
import Desingularization.LogResolution.OrthonormalFrames.TateFiniteness
import Desingularization.LogResolution.PurelyInseparableApproximation.IntegralityConductor
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.WeightedTateEvaluation
namespace TwoVariableSeries.VariableSpecialization
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

theorem ringHom_ext_of_isPBasis_of_norm_sub_le {R H : Type u} [CommRing R] [NormedField H] [IsUltrametricDist H] {p : ℕ} [Fact p.Prime]
    [CharP H p] {ι : Type} [Fintype ι] [DecidableEq ι] (b : ι → R) (hb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p b)
    (ψ₁ ψ₂ : R →+* H) (heq : ∀ i, ψ₁ (b i) = ψ₂ (b i)) (hb1 : ∀ i, ‖ψ₁ (b i)‖ ≤ 1) {r : ℝ} (hr : r < 1)
    (hcl : ∀ c, ‖ψ₁ c - ψ₂ c‖ ≤ r) : ∀ c, ψ₁ c = ψ₂ c := by
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hcl 0)
  have key : ∀ N : ℕ, ∀ c, ‖ψ₁ c - ψ₂ c‖ ≤ r ^ p ^ N := by
    intro N
    induction N with
    | zero => simpa using hcl
    | succ N ih =>
      intro c
      obtain ⟨a, ha, -⟩ := hb c
      have hm : ∀ I : ι → Fin p, ψ₁ (∏ i, b i ^ (I i : ℕ)) = ψ₂ (∏ i, b i ^ (I i : ℕ)) := fun I => by
        rw [map_prod, map_prod]
        exact Finset.prod_congr rfl fun i _ => by rw [map_pow, map_pow, heq]
      have hmon : ∀ I : ι → Fin p, ‖ψ₂ (∏ i, b i ^ (I i : ℕ))‖ ≤ 1 := fun I => by
        rw [← hm, map_prod, norm_prod]
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
          rw [map_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hb1 i)
      rw [ha, map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hr0 _) fun I _ => ?_
      rw [map_mul, map_mul, hm, ← mul_sub, map_pow, map_pow, ← sub_pow_char, norm_mul, norm_pow]
      calc ‖ψ₂ (∏ i, b i ^ (I i : ℕ))‖ * ‖ψ₁ (a I) - ψ₂ (a I)‖ ^ p ≤ 1 * (r ^ p ^ N) ^ p :=
            mul_le_mul (hmon I) (pow_le_pow_left₀ (norm_nonneg _) (ih _) p) (by positivity) zero_le_one
        _ = r ^ p ^ (N + 1) := by rw [one_mul, ← pow_mul, pow_succ]
  intro c
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  have ht : Filter.Tendsto (fun N : ℕ => r ^ p ^ N) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr).comp
      (tendsto_pow_atTop_atTop_of_one_lt (Fact.out : p.Prime).one_lt)
  exact ge_of_tendsto' ht fun N => key N c

section
variable {m M1 : ℕ} {E : Type u} [NormedField E]

noncomputable def mapDomainInl (J : Fin m →₀ ℕ) : Fin m ⊕ Fin M1 →₀ ℕ := Finsupp.mapDomain Sum.inl J
noncomputable def comapInl (I : Fin m ⊕ Fin M1 →₀ ℕ) : Fin m →₀ ℕ :=
  Finsupp.comapDomain Sum.inl I Sum.inl_injective.injOn

lemma mapDomainInl_inl (J : Fin m →₀ ℕ) (l : Fin m) : mapDomainInl (M1 := M1) J (Sum.inl l) = J l :=
  Finsupp.mapDomain_apply_of_injective Sum.inl_injective _ _
lemma mapDomainInl_inr (J : Fin m →₀ ℕ) (r : Fin M1) : mapDomainInl (M1 := M1) J (Sum.inr r) = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by simp)
lemma comapInl_apply (I : Fin m ⊕ Fin M1 →₀ ℕ) (l : Fin m) : comapInl I l = I (Sum.inl l) := rfl
lemma comapInl_mapDomainInl (J : Fin m →₀ ℕ) : comapInl (mapDomainInl (M1 := M1) J) = J := by
  ext l; rw [comapInl_apply, mapDomainInl_inl]
lemma mapDomainInl_comapInl (I : Fin m ⊕ Fin M1 →₀ ℕ) (h : ∀ r, I (Sum.inr r) = 0) : mapDomainInl (comapInl I) = I := by
  ext i
  cases i with
  | inl l => rw [mapDomainInl_inl, comapInl_apply]
  | inr r => rw [mapDomainInl_inr, h r]
lemma comapInl_add (I J : Fin m ⊕ Fin M1 →₀ ℕ) : comapInl (I + J) = comapInl I + comapInl J := by
  ext l; simp [comapInl_apply]
lemma mapDomainInl_add (J J' : Fin m →₀ ℕ) : mapDomainInl (M1 := M1) (J + J') = mapDomainInl J + mapDomainInl J' := Finsupp.mapDomain_add
lemma mapDomainInl_injective : Function.Injective (mapDomainInl (m := m) (M1 := M1)) :=
  Finsupp.mapDomain_injective Sum.inl_injective

lemma coeff_setYZero (f : MvPowerSeries (Fin m ⊕ Fin M1) E) (J : Fin m →₀ ℕ) :
    coeff J (setYZero f) = coeff (mapDomainInl J) f := rfl

lemma setYZero_mul (f g : MvPowerSeries (Fin m ⊕ Fin M1) E) : setYZero (f * g) = setYZero f * setYZero g := by
  classical
  ext J
  rw [coeff_setYZero, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  have hzero : ∀ x : (Fin m ⊕ Fin M1 →₀ ℕ) × (Fin m ⊕ Fin M1 →₀ ℕ), x.1 + x.2 = mapDomainInl J →
      (∀ r, x.1 (Sum.inr r) = 0) ∧ ∀ r, x.2 (Sum.inr r) = 0 := by
    intro x hx
    have h : ∀ r, x.1 (Sum.inr r) + x.2 (Sum.inr r) = 0 := fun r => by
      rw [← Finsupp.add_apply, hx, mapDomainInl_inr]
    exact ⟨fun r => (Nat.add_eq_zero_iff.1 (h r)).1, fun r => (Nat.add_eq_zero_iff.1 (h r)).2⟩
  refine Finset.sum_nbij' (fun x => (comapInl x.1, comapInl x.2)) (fun y => (mapDomainInl y.1, mapDomainInl y.2)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
    rw [← comapInl_add, hx, comapInl_mapDomainInl]
  · intro y hy
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hy ⊢
    rw [← mapDomainInl_add, hy]
  · intro x hx
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h := hzero x hx
    exact Prod.ext (mapDomainInl_comapInl _ h.1) (mapDomainInl_comapInl _ h.2)
  · intro y _
    exact Prod.ext (comapInl_mapDomainInl _) (comapInl_mapDomainInl _)
  · intro x hx
    simp only [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h := hzero x hx
    rw [coeff_setYZero, coeff_setYZero, mapDomainInl_comapInl _ h.1, mapDomainInl_comapInl _ h.2]

lemma setYZero_C (c : E) : setYZero (C c : MvPowerSeries (Fin m ⊕ Fin M1) E) = C c := by
  classical
  ext J
  rw [coeff_setYZero, coeff_C, coeff_C]
  by_cases h : J = 0
  · subst h; simp [mapDomainInl]
  · have : mapDomainInl (M1 := M1) J ≠ 0 := fun h' => h (mapDomainInl_injective (h'.trans (by simp [mapDomainInl])))
    rw [if_neg this, if_neg h]

lemma setYZero_X_inl (l : Fin m) : setYZero (X (Sum.inl l) : MvPowerSeries (Fin m ⊕ Fin M1) E) = X l := by
  classical
  ext J
  rw [coeff_setYZero, coeff_X, coeff_X]
  have hs : mapDomainInl (M1 := M1) (Finsupp.single l 1) = Finsupp.single (Sum.inl l) 1 := Finsupp.mapDomain_single
  by_cases h : J = Finsupp.single l 1
  · subst h; rw [if_pos hs, if_pos rfl]
  · have : mapDomainInl (M1 := M1) J ≠ Finsupp.single (Sum.inl l) 1 := fun h' => h (mapDomainInl_injective (h'.trans hs.symm))
    rw [if_neg this, if_neg h]

lemma setYZero_X_inr (r : Fin M1) : setYZero (X (Sum.inr r) : MvPowerSeries (Fin m ⊕ Fin M1) E) = 0 := by
  classical
  ext J
  rw [coeff_setYZero, coeff_X, map_zero]
  have : mapDomainInl (M1 := M1) J ≠ Finsupp.single (Sum.inr r) 1 := by
    intro h'
    have := DFunLike.congr_fun h' (Sum.inr r)
    rw [mapDomainInl_inr, Finsupp.single_eq_same] at this
    exact zero_ne_one this
  rw [if_neg this]

noncomputable def setYZeroHom : MvPowerSeries (Fin m ⊕ Fin M1) E →+* MvPowerSeries (Fin m) E where
  toFun := setYZero
  map_one' := by rw [← map_one (C (σ := Fin m ⊕ Fin M1) (R := E)), setYZero_C, map_one]
  map_mul' := setYZero_mul
  map_zero' := by rw [← map_zero (C (σ := Fin m ⊕ Fin M1) (R := E)), setYZero_C, map_zero]
  map_add' := fun f g => by ext J; simp only [coeff_setYZero, map_add]

lemma setYZeroHom_apply (f : MvPowerSeries (Fin m ⊕ Fin M1) E) : setYZeroHom f = setYZero f := rfl

lemma mapDomainInl_sum_inr_eq_zero (J : Fin m →₀ ℕ) :
    (mapDomainInl (M1 := M1) J).sum (fun i n => Sum.elim (fun _ => 0) (fun _ => n) i) = 0 := by
  unfold mapDomainInl
  rw [Finsupp.sum_mapDomain_index (by intro i; rcases i with _ | _ <;> rfl)
    (by intro i m1 m2; rcases i with _ | _ <;> simp)]
  simp [Finsupp.sum]

lemma isRestricted_setYZero_of_memWeightedTate {R ε : ℝ} (hR : 1 ≤ R) [IsUltrametricDist E] {f : MvPowerSeries (Fin m ⊕ Fin M1) E}
    (hf : MemWeightedTate R ε f) : Desingularization.NonarchimedeanAnalysis.IsRestricted (setYZero f) := by
  intro δ hδ
  apply ((hf δ hδ).preimage mapDomainInl_injective.injOn).subset
  intro J hJ
  simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hJ ⊢
  rw [coeff_setYZero, coeff_apply] at hJ
  rw [mapDomainInl_sum_inr_eq_zero, pow_zero, mul_one]
  exact hJ.trans (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hR))

end

section
variable {σ : Type} {F : Type u} [NormedField F] [IsUltrametricDist F]
  {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
  {φ : F →+* H} {w : σ → H}

theorem isRestricted_eval₂_and_evalSeriesVia_eval₂ {τ κ : Type*} [CommRing κ] (hφ : ∀ c, ‖φ c‖ ≤ ‖c‖) (hw : ∀ a, ‖w a‖ ≤ 1)
    (g : κ →+* MvPowerSeries σ F) (V : τ → MvPowerSeries σ F)
    (hg : ∀ c, Desingularization.NonarchimedeanAnalysis.IsRestricted (g c)) (hV : ∀ t, Desingularization.NonarchimedeanAnalysis.IsRestricted (V t)) (ψ : κ →+* H) (hψ : ∀ c, evalSeriesVia φ w (g c) = ψ c)
    (v : τ → H) (hv : ∀ t, evalSeriesVia φ w (V t) = v t) (P : MvPolynomial τ κ) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (MvPolynomial.eval₂ g V P) ∧ evalSeriesVia φ w (MvPolynomial.eval₂ g V P) = MvPolynomial.eval₂ ψ v P := by
  have h1 : ‖(1 : H)‖ ≤ 1 := by rw [norm_one]
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.eval₂_C, MvPolynomial.eval₂_C]; exact ⟨hg a, hψ a⟩
  | add P Q hP hQ =>
    rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add]
    exact ⟨isRestricted_add hP.1 hQ.1, by rw [evalSeriesVia_add hφ h1 hw hP.1 hQ.1, hP.2, hQ.2]⟩
  | mul_X P t hP =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X]
    exact ⟨isRestricted_mul hP.1 (hV t), by rw [evalSeriesVia_mul hφ h1 hw hP.1 (hV t), hP.2, hv t]⟩

theorem evalSeriesVia_C (c : F) : evalSeriesVia φ w (C c : MvPowerSeries σ F) = φ c := by
  rw [← MvPolynomial.coe_C, evalSeriesVia_coe, MvPolynomial.eval₂_C]

theorem evalSeriesVia_X (l : σ) : evalSeriesVia φ w (X l : MvPowerSeries σ F) = w l := by
  rw [← MvPolynomial.coe_X, evalSeriesVia_coe, MvPolynomial.eval₂_X]

end

theorem exists_evalSeriesVia_comp_cast_eq {F : Type u} [NormedField F] [IsUltrametricDist F] {m M : ℕ} (em : m = M)
    (D : MvPowerSeries (Fin M) F) : ∃ D' : MvPowerSeries (Fin m) F, (Desingularization.NonarchimedeanAnalysis.IsRestricted D → Desingularization.NonarchimedeanAnalysis.IsRestricted D') ∧
      ∀ {H : Type u} [NormedCommRing H] [IsUltrametricDist H] (φ : F →+* H) (w : Fin M → H),
        evalSeriesVia φ (w ∘ Fin.cast em) D' = evalSeriesVia φ w D := by
  subst em
  exact ⟨D, id, fun φ w => by congr 1⟩

end TwoVariableSeries.VariableSpecialization

namespace TwoVariableSeries.VariableSpecialization
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p n n' j : ℕ} [Fact p.Prime] {η : K →ₐ[k] P}
  {T : UltrametricSetting p η n n' j} {F : OrthonormalFlagFrame T}

set_option maxHeartbeats 1600000 in
theorem evalSeriesVia_groundTaylorHom_eq_and_relations_vanish (Δ : FrobeniusFiniteFrameDatum F) {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] [CharP H p]
    (ι : T.K' →+* H) (hι : ∀ c, ‖ι c‖ ≤ ‖c‖) (Qh : K →+* H) (w : Fin Δ.Fr.m → H) (hw : ∀ l, ‖w l‖ ≤ 1)
    (hw0 : w ⟨0, Δ.Fr.m_pos⟩ = 1)
    (hwM : ∀ a, w a = ∑ l, ι (Δ.Fr.M a l) * Qh (F.h (Fin.cast Δ.em l)))
    (hh1 : ∀ r, Qh (F.h1 (Fin.cast Δ.M1_eq r)) = ∑ l, ι (Δ.Fr.a r l) * Qh (F.h (Fin.cast Δ.em l)))
    (hs0 : ∀ i, Qh (T.an.s0 i) = ι (T.an.al (T.an.s0 i)))
    (hlk : ∃ r : ℝ, r < 1 ∧ ∀ c : T.an.kst, ‖Qh c - ι (T.an.al c)‖ ≤ r) :
    (∀ c : T.an.kst, evalSeriesVia ι w (setYZero (Δ.Fr.alT c)) = Qh c) ∧
      ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (Δ.Fr.relationSeriesAtYZero i) ∧ evalSeriesVia ι w (Δ.Fr.relationSeriesAtYZero i) = 0 := by
  have h1 : ‖(1 : H)‖ ≤ 1 := by rw [norm_one]
  have htri : Δ.Fr.M.BlockTriangular OrderDual.toDual := fun i l hil => by
    have : i < l := hil
    exact Δ.Fr.tri i l this
  have hdet : Δ.Fr.M.det ≠ 0 := by
    rw [Matrix.det_of_lowerTriangular _ htri]
    exact Finset.prod_ne_zero_iff.2 fun a _ => (Δ.Fr.diag a).2
  have hinv : Δ.Fr.M⁻¹ * Δ.Fr.M = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet)
  have hinvA : ∀ (vv : Fin Δ.Fr.m → H) (l : Fin Δ.Fr.m),
      ∑ l', ι (Δ.Fr.M⁻¹ l l') * ∑ l'', ι (Δ.Fr.M l' l'') * vv l'' = vv l := by
    intro vv l
    have h := congrFun (congrArg (fun N : Matrix (Fin Δ.Fr.m) (Fin Δ.Fr.m) T.K' =>
      Matrix.mulVec (N.map ι) vv) hinv) l
    simp only [Matrix.map_mul, ← Matrix.mulVec_mulVec, Matrix.map_one _ ι.map_zero ι.map_one,
      Matrix.one_mulVec] at h
    rw [← h]
    simp [Matrix.mulVec, dotProduct]
  have hXc : ∀ l' : Fin Δ.Fr.m, Desingularization.NonarchimedeanAnalysis.IsRestricted (setYZero (frameCoordXY (M1 := Δ.Fr.M1) l' : MvPowerSeries _ T.K')) ∧
      evalSeriesVia ι w (setYZero (frameCoordXY (M1 := Δ.Fr.M1) l' : MvPowerSeries _ T.K')) = w l' := by
    intro l'
    unfold frameCoordXY
    split_ifs with h0
    · have e1 : setYZero (1 : MvPowerSeries (Fin Δ.Fr.m ⊕ Fin Δ.Fr.M1) T.K') = 1 := by
        rw [← setYZeroHom_apply, map_one]
      have hl' : l' = ⟨0, Δ.Fr.m_pos⟩ := Fin.ext h0
      rw [e1, ← MvPolynomial.coe_one, evalSeriesVia_coe, MvPolynomial.eval₂_one, hl', hw0]
      exact ⟨isRestricted_coe _, rfl⟩
    · rw [setYZero_X_inl, ← MvPolynomial.coe_X, evalSeriesVia_coe, MvPolynomial.eval₂_X]
      exact ⟨isRestricted_coe _, rfl⟩
  have hinl : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (setYZero (generatorSeries Δ.Fr.M Δ.Fr.a (Sum.inl l))) ∧
      evalSeriesVia ι w (setYZero (generatorSeries Δ.Fr.M Δ.Fr.a (Sum.inl l))) = Qh (F.h (Fin.cast Δ.em l)) := by
    intro l
    have e1 : setYZero (generatorSeries Δ.Fr.M Δ.Fr.a (Sum.inl l)) =
        ∑ l', C (Δ.Fr.M⁻¹ l l') * setYZero (frameCoordXY (M1 := Δ.Fr.M1) l' : MvPowerSeries _ T.K') := by
      show setYZeroHom (∑ l', C (Δ.Fr.M⁻¹ l l') * frameCoordXY l') = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [map_mul, setYZeroHom_apply, setYZeroHom_apply, setYZero_C]
    have hR : ∀ l', Desingularization.NonarchimedeanAnalysis.IsRestricted (C (Δ.Fr.M⁻¹ l l') * setYZero (frameCoordXY (M1 := Δ.Fr.M1) l' : MvPowerSeries _ T.K')) :=
      fun l' => isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (hXc l').1
    rw [e1]
    refine ⟨isRestricted_sum _ _ fun l' _ => hR l', ?_⟩
    rw [evalSeriesVia_sum hι h1 hw _ _ fun l' _ => hR l']
    have e2 : ∀ l', evalSeriesVia ι w (C (Δ.Fr.M⁻¹ l l') * setYZero (frameCoordXY (M1 := Δ.Fr.M1) l' : MvPowerSeries _ T.K')) =
        ι (Δ.Fr.M⁻¹ l l') * ∑ l'', ι (Δ.Fr.M l' l'') * Qh (F.h (Fin.cast Δ.em l'')) := fun l' => by
      rw [evalSeriesVia_mul hι h1 hw (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (hXc l').1, evalSeriesVia_C, (hXc l').2, hwM]
    simp only [e2]
    exact hinvA (fun l'' => Qh (F.h (Fin.cast Δ.em l''))) l
  have hinr : ∀ r, Desingularization.NonarchimedeanAnalysis.IsRestricted (setYZero (generatorSeries Δ.Fr.M Δ.Fr.a (Sum.inr r))) ∧
      evalSeriesVia ι w (setYZero (generatorSeries Δ.Fr.M Δ.Fr.a (Sum.inr r))) = Qh (F.h1 (Fin.cast Δ.M1_eq r)) := by
    intro r
    have e1 : setYZero (generatorSeries Δ.Fr.M Δ.Fr.a (Sum.inr r)) =
        ∑ l, C (Δ.Fr.a r l) * setYZero (generatorSeries Δ.Fr.M Δ.Fr.a (Sum.inl l)) := by
      show setYZeroHom (X (Sum.inr r) + ∑ l, C (Δ.Fr.a r l) * generatorSeries Δ.Fr.M Δ.Fr.a (Sum.inl l)) = _
      rw [map_add, setYZeroHom_apply, setYZero_X_inr, zero_add, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, setYZeroHom_apply, setYZeroHom_apply, setYZero_C]
    have hR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (C (Δ.Fr.a r l) * setYZero (generatorSeries Δ.Fr.M Δ.Fr.a (Sum.inl l))) :=
      fun l => isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (hinl l).1
    rw [e1]
    refine ⟨isRestricted_sum _ _ fun l _ => hR l, ?_⟩
    rw [evalSeriesVia_sum hι h1 hw _ _ fun l _ => hR l, hh1]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [evalSeriesVia_mul hι h1 hw (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (hinl l).1, evalSeriesVia_C, (hinl l).2]
  set U : Fin Δ.Fr.m ⊕ Fin Δ.Fr.M1 → K := fun t => Sum.elim F.h F.h1 (Sum.map (Fin.cast Δ.em) (Fin.cast Δ.M1_eq) t)
    with hU
  have hV : ∀ t, Desingularization.NonarchimedeanAnalysis.IsRestricted ((setYZeroHom ∘ generatorSeries Δ.Fr.M Δ.Fr.a) t) ∧
      evalSeriesVia ι w ((setYZeroHom ∘ generatorSeries Δ.Fr.M Δ.Fr.a) t) = (Qh ∘ U) t := by
    rintro (l | r)
    · exact hinl l
    · exact hinr r
  have hρ1 : Δ.Fr.ρ * 1 < 1 := by rw [mul_one]; exact Δ.Fr.ρ_lt
  have halT : ∀ c, Desingularization.NonarchimedeanAnalysis.IsRestricted (setYZero (Δ.Fr.alT c)) := fun c =>
    isRestricted_setYZero_of_memWeightedTate le_rfl (Δ.Fr.alT_in 1 0 le_rfl le_rfl zero_lt_one hρ1 c)
  let ψ2 : T.an.kst →+* H :=
    { toFun := fun c => evalSeriesVia ι w (setYZero (Δ.Fr.alT c))
      map_one' := by
        rw [map_one, ← setYZeroHom_apply, map_one, ← MvPolynomial.coe_one, evalSeriesVia_coe, MvPolynomial.eval₂_one]
      map_mul' := fun x y => by
        rw [map_mul, ← setYZeroHom_apply, map_mul, setYZeroHom_apply, setYZeroHom_apply, evalSeriesVia_mul hι h1 hw (halT x) (halT y)]
      map_zero' := by
        rw [map_zero, ← setYZeroHom_apply, map_zero, evalSeriesVia_zero]
      map_add' := fun x y => by
        rw [map_add, ← setYZeroHom_apply, map_add, setYZeroHom_apply, setYZeroHom_apply, evalSeriesVia_add hι h1 hw (halT x) (halT y)] }
  have hψ2 : ∀ c, ψ2 c = evalSeriesVia ι w (setYZero (Δ.Fr.alT c)) := fun _ => rfl
  obtain ⟨r', hr'1, hr'⟩ := Δ.Fr.alT_cong 1 0 le_rfl le_rfl zero_lt_one hρ1
  obtain ⟨r, hr1, hr⟩ := hlk
  set ρ := max r (max r' 0) with hρdef
  have hρ1' : ρ < 1 := max_lt hr1 (max_lt hr'1 zero_lt_one)
  have hclose : ∀ c : T.an.kst, ‖ι (T.an.al c) - ψ2 c‖ ≤ max r' 0 := by
    intro c
    have hC : Desingularization.NonarchimedeanAnalysis.IsRestricted (C (Δ.Fr.al c) : MvPowerSeries (Fin Δ.Fr.m) T.K') := Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _
    have e1 : ι (T.an.al c) - ψ2 c = evalSeriesVia ι w (C (Δ.Fr.al c) - setYZero (Δ.Fr.alT c)) := by
      rw [evalSeriesVia_sub hι h1 hw hC (halT c), evalSeriesVia_C, hψ2, Δ.al_eq]
    rw [e1]
    refine norm_evalSeriesVia_le hι h1 hw (le_max_right _ _) fun J => ?_
    have e2 : coeff J (C (Δ.Fr.al c) - setYZero (Δ.Fr.alT c)) =
        -coeff (mapDomainInl (M1 := Δ.Fr.M1) J) (Δ.Fr.alT c - C (Δ.Fr.al c)) := by
      rw [map_sub, map_sub, coeff_setYZero, ← coeff_setYZero (M1 := Δ.Fr.M1) (C (Δ.Fr.al c)), setYZero_C]
      ring
    rw [e2, norm_neg]
    have := hr' c (mapDomainInl J)
    rw [mapDomainInl_sum_inr_eq_zero, pow_zero, mul_one, one_pow, mul_one] at this
    exact this.trans (le_max_left _ _)
  have hQ1 : ∀ c : T.an.kst, ‖Qh c‖ ≤ 1 := by
    intro c
    have e : Qh c = (Qh c - ι (T.an.al c)) + ι (T.an.al c) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hr c).trans hr1.le) ?_)
    exact (hι _).trans (T.an.al_le c)
  have hrig := ringHom_ext_of_isPBasis_of_norm_sub_le (Sum.elim T.an.s0 T.an.ss) T.an.pbst (Qh.comp T.an.kst.subtype) ψ2 (fun i => ?_)
    (fun i => hQ1 _) hρ1' (fun c => ?_)
  rotate_left
  · rcases i with i | b
    · show Qh (T.an.s0 i) = ψ2 (T.an.s0 i)
      rw [hs0, hψ2, ← Δ.s0_eq i, Δ.Fr.alT_s0, setYZero_C, evalSeriesVia_C, Δ.al_eq]
    · show Qh (T.an.ss b) = ψ2 (T.an.ss b)
      rw [hψ2, ← Δ.ss_eq b, Δ.Fr.alT_ss]
      rw [← setYZeroHom_apply]
      refine ((hV (Δ.Fr.ssIdx (Fin.cast Δ.e''_eq.symm b))).2.trans ?_).symm
      simp only [Function.comp_apply, hU]
      rw [Δ.ss_idx]
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      rw [Δ.ss_eq b]
  · show ‖Qh c - ψ2 c‖ ≤ ρ
    have e : Qh c - ψ2 c = (Qh c - ι (T.an.al c)) + (ι (T.an.al c) - ψ2 c) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hr c) (hclose c))
  have hA : ∀ c : T.an.kst, evalSeriesVia ι w (setYZero (Δ.Fr.alT c)) = Qh c := fun c => (hrig c).symm
  refine ⟨hA, fun i => ?_⟩
  have hψ : ψ2 = Qh.comp T.an.kst.subtype := RingHom.ext fun c => (hrig c).symm
  have e1 : Δ.Fr.relationSeriesAtYZero i = MvPolynomial.eval₂ (setYZeroHom.comp Δ.Fr.alT) (setYZeroHom ∘ generatorSeries Δ.Fr.M Δ.Fr.a) (Δ.Fr.f i) := by
    show setYZeroHom (MvPolynomial.eval₂ Δ.Fr.alT (generatorSeries Δ.Fr.M Δ.Fr.a) (Δ.Fr.f i)) = _
    rw [MvPolynomial.eval₂_comp_left]
  have hev := isRestricted_eval₂_and_evalSeriesVia_eval₂ hι hw (setYZeroHom.comp Δ.Fr.alT) (setYZeroHom ∘ generatorSeries Δ.Fr.M Δ.Fr.a) (fun c => halT c)
    (fun t => (hV t).1) ψ2 (fun c => rfl) (Qh ∘ U) (fun t => (hV t).2) (Δ.Fr.f i)
  rw [e1]
  refine ⟨hev.1, hev.2.trans ?_⟩
  rw [hψ, ← MvPolynomial.eval₂_comp_left, Δ.f_eq i, MvPolynomial.eval₂_rename]
  have hU' : U ∘ Sum.map (Fin.cast Δ.em.symm) (Fin.cast Δ.M1_eq.symm) = Sum.elim F.h F.h1 := by
    funext t; rcases t with l | r <;> simp [hU]
  rw [hU', (F.f_ker _).2 (Ideal.subset_span ⟨_, rfl⟩), map_zero]

end
end TwoVariableSeries.VariableSpecialization

namespace TwoVariableSeries.VariableSpecialization
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

lemma evalTsum_map {σ : Type} {F H : Type u} [NormedField F] [NormedField H] (ψ : F →+* H) (x : σ → H)
    (c : MvPowerSeries σ F) : Desingularization.NonarchimedeanAnalysis.evalTsum x (MvPowerSeries.map ψ c) = evalSeriesVia ψ x c := by
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum evalSeriesVia monomialValue
  simp only [coeff_map]

end TwoVariableSeries.VariableSpecialization

end Desingularization.LogResolution.DeckTransformations.WeightedTateEvaluation

namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan Desingularization.LogResolution.DeckTransformations.SmallValueReduction Desingularization.LogResolution.DeckTransformations.WeightedTateEvaluation.TwoVariableSeries.VariableSpecialization in
set_option maxHeartbeats 1600000 in
theorem extendsToBoundedHom_of_charP {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] : ExtendsToBoundedHom k p := by
  intro K P _ _ _ _ _ η n n' j m T F Δ A hA E Q hQtb hQs0 hQlk hQh1 hQn
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete T.big.sph
  have : CompleteSpace E.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E.big.sph
  have : CompleteSpace T.K' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete T.sph
  have hPp : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hEp : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have h1P : ‖(1 : P)‖ ≤ 1 := by rw [norm_one]
  have h1E : ‖(1 : E.Q)‖ ≤ 1 := by rw [norm_one]
  let φ : T.K' →+* E.Q := (E.i : P →+* E.Q).comp T.K'.subtype
  have hφ : ∀ c, ‖φ c‖ ≤ ‖c‖ := fun c => (E.iso c).le
  have hsub : ∀ c : T.K', ‖T.K'.subtype c‖ ≤ ‖c‖ := fun c => le_rfl
  set z : Fin F.M → E.Q := fun a => ∑ l, E.i (F.A a l) * Q (F.h l) with hz
  obtain ⟨a0, ha0, hh0⟩ := F.one
  have ha0' : Fin.cast Δ.em ⟨0, Δ.Fr.m_pos⟩ = a0 := Fin.ext (by simp [ha0])
  have hA00 : F.A a0 a0 = 1 := by
    have := Δ.M_eq ⟨0, Δ.Fr.m_pos⟩ ⟨0, Δ.Fr.m_pos⟩
    rw [Δ.Fr.M00, ha0'] at this
    rw [← this]; rfl
  have hrow : ∀ l, l ≠ a0 → F.A a0 l = 0 := fun l hl =>
    F.tri a0 l (Fin.lt_iff_val_lt_val.2 (by
      have : (l : ℕ) ≠ 0 := fun h => hl (Fin.ext (h.trans ha0.symm))
      omega))
  have hz0 : z a0 = 1 := by
    simp only [hz]
    rw [Finset.sum_eq_single a0 (fun l _ hl => by rw [hrow l hl, map_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ a0) h), hA00, map_one, one_mul, hh0, map_one]
  have hx0 : F.x a0 = 1 := by
    rw [F.x_eq, Finset.sum_eq_single a0 (fun l _ hl => by rw [hrow l hl, zero_mul])
      (fun h => absurd (Finset.mem_univ a0) h), hA00, one_mul, hh0, map_one]
  have hcastsum : ∀ {S : Type u} [AddCommMonoid S] (f : Fin F.M → S), ∑ l, f l = ∑ l, f (Fin.cast Δ.em l) :=
    fun f => (Fintype.sum_equiv (finCongr Δ.em) _ _ (fun _ => rfl)).symm
  have hcastsum1 : ∀ {S : Type u} [AddCommMonoid S] (f : Fin F.M1 → S), ∑ l, f l = ∑ l, f (Fin.cast Δ.M1_eq l) :=
    fun f => (Fintype.sum_equiv (finCongr Δ.M1_eq) _ _ (fun _ => rfl)).symm
  have hKQ := Desingularization.LogResolution.DeckTransformations.WeightedTateEvaluation.TwoVariableSeries.VariableSpecialization.evalSeriesVia_groundTaylorHom_eq_and_relations_vanish Δ φ hφ (Q : K →+* E.Q) (z ∘ Fin.cast Δ.em) (fun l => hQn _)
    (by simp only [Function.comp_apply, ha0', hz0])
    (fun a => by
      simp only [Function.comp_apply, hz]
      rw [hcastsum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Δ.M_eq]; rfl)
    (fun r => by
      rw [show (Q : K →+* E.Q) (F.h1 (Fin.cast Δ.M1_eq r)) = Q (F.h1 (Fin.cast Δ.M1_eq r)) from rfl, hQh1, hcastsum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Δ.a_eq]; rfl)
    (fun i => hQs0 i) hQlk
  have hKη := Desingularization.LogResolution.DeckTransformations.WeightedTateEvaluation.TwoVariableSeries.VariableSpecialization.evalSeriesVia_groundTaylorHom_eq_and_relations_vanish Δ T.K'.subtype hsub (η : K →+* P) (F.x ∘ Fin.cast Δ.em) (fun l => F.x_le _)
    (by simp only [Function.comp_apply, ha0', hx0])
    (fun a => by
      simp only [Function.comp_apply]
      rw [F.x_eq, hcastsum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Δ.M_eq]; rfl)
    (fun r => by
      rw [show (η : K →+* P) (F.h1 (Fin.cast Δ.M1_eq r)) = η (F.h1 (Fin.cast Δ.M1_eq r)) from rfl, F.a_eq, hcastsum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Δ.a_eq]; rfl)
    (fun i => (T.an.al_s0 i).symm)
    ⟨T.an.ρ0, T.an.ρ0_lt, fun c => T.an.al_lnk c⟩
  have hkill : ∀ D : MvPowerSeries (Fin F.M) T.K', Desingularization.NonarchimedeanAnalysis.IsRestricted D → evalSeriesVia T.K'.subtype F.x D = 0 → evalSeriesVia φ z D = 0 := by
    intro D hD hD0
    obtain ⟨D', hD'R, hD'e⟩ := Desingularization.LogResolution.DeckTransformations.WeightedTateEvaluation.TwoVariableSeries.VariableSpecialization.exists_evalSeriesVia_comp_cast_eq Δ.em D
    have hnx : Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => F.x (Fin.cast Δ.em l)) (MvPowerSeries.map T.K'.subtype D') = 0 := by
      rw [Desingularization.LogResolution.DeckTransformations.WeightedTateEvaluation.TwoVariableSeries.VariableSpecialization.evalTsum_map]; exact (hD'e T.K'.subtype F.x).trans hD0
    obtain ⟨q, q0, hq, hq0, hDq⟩ := Δ.normal D' (hD'R hD) hnx
    rw [← hD'e φ z, hDq]
    have hw : ∀ l, ‖(z ∘ Fin.cast Δ.em) l‖ ≤ 1 := fun l => hQn _
    have hX0 : Desingularization.NonarchimedeanAnalysis.IsRestricted (X ⟨0, Δ.Fr.m_pos⟩ - 1 : MvPowerSeries (Fin Δ.Fr.m) T.K') := by
      exact isRestricted_sub (by rw [← MvPolynomial.coe_X]; exact isRestricted_coe _)
        (by rw [← MvPolynomial.coe_one]; exact isRestricted_coe _)
    have hRi : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (q i * Δ.Fr.relationSeriesAtYZero i) := fun i => isRestricted_mul (hq i) (hKQ.2 i).1
    rw [evalSeriesVia_add hφ h1E hw (isRestricted_sum _ _ fun i _ => hRi i) (isRestricted_mul hq0 hX0),
      evalSeriesVia_sum hφ h1E hw _ _ fun i _ => hRi i, evalSeriesVia_mul hφ h1E hw hq0 hX0,
      evalSeriesVia_sub hφ h1E hw (by rw [← MvPolynomial.coe_X]; exact isRestricted_coe _)
        (by rw [← MvPolynomial.coe_one]; exact isRestricted_coe _),
      Desingularization.LogResolution.DeckTransformations.WeightedTateEvaluation.TwoVariableSeries.VariableSpecialization.evalSeriesVia_X, ← MvPolynomial.coe_one, evalSeriesVia_coe, MvPolynomial.eval₂_one]
    simp only [Function.comp_apply, ha0', hz0, sub_self, mul_zero, add_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [evalSeriesVia_mul hφ h1E hw (hq i) (hKQ.2 i).1, (hKQ.2 i).2, mul_zero]
  have haff : ∀ y ∈ A, ∃ c : MvPowerSeries (Fin F.M) T.K', Desingularization.NonarchimedeanAnalysis.IsRestricted c ∧ (∀ I, ‖coeff I c‖ ≤ ‖y‖) ∧
      evalSeriesVia T.K'.subtype F.x c = y := by
    intro y hy
    rw [← SetLike.mem_coe, hA] at hy
    obtain ⟨c, hcR, hcK, hce⟩ := F.aff y hy
    refine ⟨(fun I => ⟨coeff I c, (hcK I).1⟩ : MvPowerSeries (Fin F.M) T.K'),
      fun δ hδ => hcR δ hδ, fun I => (hcK I).2, ?_⟩
    refine Eq.trans ?_ hce
    rfl
  obtain ⟨χ, hχn, hχ⟩ := Desingularization.LogResolution.DeckTransformations.SmallValueReduction.exists_ringHom_norm_le_evalSeriesVia A haff hkill F.x_le hφ hQn
  have memA : ∀ g : K, η g ∈ A := fun g => by
    rw [← SetLike.mem_coe, hA]
    exact subset_closure (Subring.subset_closure (Or.inr ⟨g, rfl⟩))
  have memK : ∀ y ∈ T.K', y ∈ A := fun y hy => by
    rw [← SetLike.mem_coe, hA]
    exact subset_closure (Subring.subset_closure (Or.inl hy))
  have hχK : ∀ y : A, (y : P) ∈ T.K' → χ y = E.i y := fun y hy => by
    rw [hχ y _ (isRestricted_coe (MvPolynomial.C ⟨y, hy⟩)) (by rw [evalSeriesVia_coe, MvPolynomial.eval₂_C]; rfl),
      evalSeriesVia_coe, MvPolynomial.eval₂_C]; rfl
  let Ak : Matrix (Fin F.M) (Fin F.M) T.K' := fun a l => ⟨F.A a l, F.A_mem a l⟩
  have htri : Ak.BlockTriangular OrderDual.toDual := fun i l hil => by
    have : i < l := hil
    exact Subtype.ext (F.tri i l this)
  have hdet : Ak.det ≠ 0 := by
    rw [Matrix.det_of_lowerTriangular _ htri]
    refine Finset.prod_ne_zero_iff.2 fun a _ => ?_
    intro h
    exact (F.diag a).2 (congrArg Subtype.val h)
  have hinv : Ak⁻¹ * Ak = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet)
  have hinvA : ∀ {S : Type u} [CommRing S] (ψ : T.K' →+* S) (vv : Fin F.M → S) (l : Fin F.M),
      ∑ a, ψ (Ak⁻¹ l a) * ∑ l', ψ (Ak a l') * vv l' = vv l := by
    intro S _ ψ vv l
    have h := congrFun (congrArg (fun N : Matrix (Fin F.M) (Fin F.M) T.K' =>
      Matrix.mulVec (N.map ψ) vv) hinv) l
    simp only [Matrix.map_mul, ← Matrix.mulVec_mulVec, Matrix.map_one _ ψ.map_zero ψ.map_one,
      Matrix.one_mulVec] at h
    rw [← h]
    simp [Matrix.mulVec, dotProduct]
  have hχh : ∀ l, χ ⟨η (F.h l), memA _⟩ = Q (F.h l) := by
    intro l
    set Gl : MvPolynomial (Fin F.M) T.K' := ∑ a, MvPolynomial.C (Ak⁻¹ l a) * MvPolynomial.X a with hGl
    have e1 : evalSeriesVia T.K'.subtype F.x (Gl : MvPowerSeries (Fin F.M) T.K') = η (F.h l) := by
      rw [evalSeriesVia_coe, hGl, MvPolynomial.eval₂_sum]
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, F.x_eq]
      exact hinvA T.K'.subtype (fun l' => η (F.h l')) l
    rw [hχ _ _ (isRestricted_coe Gl) e1, evalSeriesVia_coe, hGl, MvPolynomial.eval₂_sum]
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, hz]
    exact hinvA φ (fun l' => Q (F.h l')) l
  have hχh1 : ∀ r, χ ⟨η (F.h1 r), memA _⟩ = Q (F.h1 r) := by
    intro r
    have e1 : (⟨η (F.h1 r), memA _⟩ : A) = ∑ l, ⟨F.a r l, memK _ (F.a_mem r l)⟩ * ⟨η (F.h l), memA _⟩ := by
      apply Subtype.ext
      push_cast
      exact F.a_eq r
    rw [e1, map_sum, hQh1]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, hχK _ (F.a_mem r l), hχh]
  have hχkst : ∀ c : T.an.kst, χ ⟨η c, memA _⟩ = Q c := by
    intro c
    obtain ⟨D, hDR, hDe⟩ := Desingularization.LogResolution.DeckTransformations.WeightedTateEvaluation.TwoVariableSeries.VariableSpecialization.exists_evalSeriesVia_comp_cast_eq Δ.em.symm (setYZero (Δ.Fr.alT c))
    have hcc : ∀ {S : Type u} (w : Fin F.M → S), (w ∘ Fin.cast Δ.em) ∘ Fin.cast Δ.em.symm = w := by
      intro S w; funext l; simp
    have hR : Desingularization.NonarchimedeanAnalysis.IsRestricted (setYZero (Δ.Fr.alT c)) :=
      Desingularization.LogResolution.DeckTransformations.WeightedTateEvaluation.TwoVariableSeries.VariableSpecialization.isRestricted_setYZero_of_memWeightedTate le_rfl (Δ.Fr.alT_in 1 0 le_rfl le_rfl zero_lt_one (by rw [mul_one]; exact Δ.Fr.ρ_lt) c)
    have e1 : evalSeriesVia T.K'.subtype F.x D = η c := by
      have := hDe T.K'.subtype (F.x ∘ Fin.cast Δ.em)
      rw [hcc] at this
      rw [this]; exact hKη.1 c
    have e2 : evalSeriesVia φ z D = Q c := by
      have := hDe φ (z ∘ Fin.cast Δ.em)
      rw [hcc] at this
      rw [this]; exact hKQ.1 c
    rw [hχ _ _ (hDR hR) e1, e2]
  let ηA : K →+* A := (η : K →+* P).codRestrict A memA
  let ψ : K →+* E.Q := χ.comp ηA
  have hψgen : Set.EqOn ψ (Q : K →+* E.Q) ((T.an.kst : Set K) ∪ Set.range F.h ∪ Set.range F.h1) := by
    rintro g ((hg | ⟨l, rfl⟩) | ⟨r, rfl⟩)
    · exact hχkst ⟨g, hg⟩
    · exact hχh l
    · exact hχh1 r
  have hψA : ∀ g ∈ F.Aring, ψ g = Q g := by
    intro g hg
    rw [F.Aring_eq] at hg
    exact RingHom.eqOn_set_closure hψgen hg
  have hψK : ∀ g : K, ψ g = Q g := by
    intro g
    obtain ⟨c, hc, d, hd, -, rfl⟩ := F.frac g
    rw [map_div₀, map_div₀, hψA c hc, hψA d hd]
  refine ⟨χ, hχn, hχK, fun y h hyh => ?_⟩
  have : y = ηA h := Subtype.ext hyh
  rw [this]
  exact hψK h

end Desingularization.LogResolution.DeckTransformations

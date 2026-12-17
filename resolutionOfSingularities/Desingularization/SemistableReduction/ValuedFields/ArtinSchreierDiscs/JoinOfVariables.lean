import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.ValuationFiberCriteria
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.CoordinateDecomposition
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.FrobeniusInverse
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ComparisonSubstitution
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {n j : ℕ}

noncomputable def basePart (hj : j ≤ n) (I : Fin n →₀ ℕ) : Fin j →₀ ℕ :=
  Finsupp.comapDomain (Fin.castLE hj) I (Fin.castLE_injective hj).injOn

noncomputable def valuationPart (I : Fin n →₀ ℕ) : valuationVector n j →₀ ℕ :=
  Finsupp.comapDomain Subtype.val I Subtype.val_injective.injOn

noncomputable def joinIdeal (hj : j ≤ n) (a : Fin j →₀ ℕ) (b : valuationVector n j →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.mapDomain (Fin.castLE hj) a + Finsupp.mapDomain Subtype.val b

theorem basePart_apply (hj : j ≤ n) (I : Fin n →₀ ℕ) (m : Fin j) : basePart hj I m = I (Fin.castLE hj m) := rfl

theorem component_apply (I : Fin n →₀ ℕ) (m : valuationVector n j) : valuationPart I m = I m.1 := rfl

theorem mapBasis_apply (hj : j ≤ n) (d : Fin j →₀ ℕ) (x : Fin n) :
    Finsupp.mapDomain (Fin.castLE hj) d x = if h : (x : ℕ) < j then d ⟨x, h⟩ else 0 := by
  split_ifs with h
  · have hx : x = Fin.castLE hj ⟨x, h⟩ := Fin.ext rfl
    conv_lhs => rw [hx]
    rw [Finsupp.mapDomain_apply_of_injective (Fin.castLE_injective hj)]
  · apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨y, rfl⟩
    exact h y.2

theorem mapVars_apply (e : valuationVector n j →₀ ℕ) (x : Fin n) :
    Finsupp.mapDomain Subtype.val e x = if h : j ≤ (x : ℕ) then e ⟨x, h⟩ else 0 := by
  split_ifs with h
  · have hx : x = (⟨x, h⟩ : valuationVector n j).1 := rfl
    conv_lhs => rw [hx]
    rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
  · apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨y, rfl⟩
    exact h y.2

theorem mapVars_val (e : valuationVector n j →₀ ℕ) (y : valuationVector n j) : Finsupp.mapDomain Subtype.val e y.1 = e y :=
  Finsupp.mapDomain_apply_of_injective Subtype.val_injective e y

theorem mapVars_castLE (hj : j ≤ n) (e : valuationVector n j →₀ ℕ) (m : Fin j) :
    Finsupp.mapDomain Subtype.val e (Fin.castLE hj m) = 0 := by
  rw [mapVars_apply, dif_neg]
  exact not_le.2 m.2

theorem join_apply (hj : j ≤ n) (a : Fin j →₀ ℕ) (b : valuationVector n j →₀ ℕ) (x : Fin n) :
    joinIdeal hj a b x = if h : (x : ℕ) < j then a ⟨x, h⟩ else b ⟨x, by omega⟩ := by
  rw [joinIdeal, Finsupp.add_apply, mapBasis_apply, mapVars_apply]
  split_ifs <;> omega

theorem basePart_join (hj : j ≤ n) (a : Fin j →₀ ℕ) (b : valuationVector n j →₀ ℕ) : basePart hj (joinIdeal hj a b) = a := by
  ext m
  rw [basePart_apply, join_apply, dif_pos (show ((Fin.castLE hj m : Fin n) : ℕ) < j from m.2)]
  rfl

theorem component_join (hj : j ≤ n) (a : Fin j →₀ ℕ) (b : valuationVector n j →₀ ℕ) : valuationPart (joinIdeal hj a b) = b := by
  ext y
  rw [component_apply, join_apply, dif_neg (by have := y.2; omega)]

theorem join_components (hj : j ≤ n) (I : Fin n →₀ ℕ) : joinIdeal hj (basePart hj I) (valuationPart I) = I := by
  ext x
  rw [join_apply]
  split_ifs <;> rfl

theorem join_smul (hj : j ≤ n) (q : ℕ) (a : Fin j →₀ ℕ) (b : valuationVector n j →₀ ℕ) :
    joinIdeal hj (q • a) (q • b) = q • joinIdeal hj a b := by
  ext x
  rw [Finsupp.smul_apply, join_apply, join_apply]
  split_ifs <;> rfl

theorem mapBasis_eq_join (hj : j ≤ n) (d : Fin j →₀ ℕ) : Finsupp.mapDomain (Fin.castLE hj) d = joinIdeal hj d 0 := by
  simp [joinIdeal]
end

section
variable {P : Type u} [NormedField P] {n j : ℕ}

theorem coeff_coeffMap (hj : j ≤ n) (F : series n P) (I : valuationVector n j →₀ ℕ) (J : Fin j →₀ ℕ) :
    coeff J (AffineSemistableModels.coordinateValuation hj F I) = coeff (joinIdeal hj J I) F := rfl

theorem hasSubst_embed_X (hj : j ≤ n) : HasSubst (fun m : Fin j => (X (Fin.castLE hj m) : series n P)) :=
  hasSubst_of_constantCoeff_zero (fun _ => constantCoeff_X _)

theorem prod_X_castLE (hj : j ≤ n) (d : Fin j →₀ ℕ) :
    (d.prod fun s e => (X (Fin.castLE hj s) : series n P) ^ e) =
      MvPowerSeries.monomial (Finsupp.mapDomain (Fin.castLE hj) d) 1 := by
  classical
  induction d using Finsupp.induction with
  | zero => simp
  | single_add a b f ha hb ih =>
    rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]), ih, Finsupp.prod_single_index (by simp),
      Finsupp.mapDomain_add, Finsupp.mapDomain_single, X_pow_eq, monomial_mul_monomial, mul_one]

theorem coeff_embed (hj : j ≤ n) (f : series j P) (I : Fin n →₀ ℕ) :
    coeff I (AffineSemistableModels.chartLift hj f) = if valuationPart (j := j) I = 0 then coeff (basePart hj I) f else 0 := by
  classical
  unfold AffineSemistableModels.chartLift
  rw [coeff_subst (hasSubst_embed_X hj)]
  have hterm : ∀ d : Fin j →₀ ℕ, coeff d f • coeff I (d.prod fun s e => (X (Fin.castLE hj s) : series n P) ^ e)
      = if joinIdeal hj d 0 = I then coeff d f else 0 := by
    intro d
    rw [prod_X_castLE, coeff_monomial, mapBasis_eq_join]
    split_ifs <;> simp_all [eq_comm]
  simp_rw [hterm]
  split_ifs with hI
  · rw [finsum_eq_single _ (basePart hj I)]
    · rw [if_pos]
      conv_rhs => rw [← join_components hj I]
      rw [hI]
    · intro d hd
      rw [if_neg]
      intro h
      apply hd
      rw [← h, basePart_join]
  · rw [finsum_eq_zero_of_forall_eq_zero]
    intro d
    rw [if_neg]
    intro h
    apply hI
    rw [← h, component_join]

noncomputable def liftHom (hj : j ≤ n) : series j P →ₐ[P] series n P := substAlgHom (hasSubst_embed_X (P := P) hj)

theorem embedHom_apply (hj : j ≤ n) (f : series j P) : liftHom hj f = AffineSemistableModels.chartLift hj f := by
  rw [liftHom, coe_substAlgHom]
  rfl

theorem embed_prod (hj : j ≤ n) (c : Fin j → series j P) (r : Fin j →₀ ℕ) :
    (r.prod fun m e => AffineSemistableModels.chartLift hj (c m) ^ e) = AffineSemistableModels.chartLift hj (r.prod fun m e => c m ^ e) := by
  rw [← embedHom_apply, Finsupp.prod, Finsupp.prod, map_prod]
  simp only [map_pow, embedHom_apply]

theorem coeff_embed_mul_monomial (hj : j ≤ n) (h : series j P) (e : valuationVector n j →₀ ℕ) (K : Fin n →₀ ℕ) :
    coeff K (AffineSemistableModels.chartLift hj h * MvPowerSeries.monomial (Finsupp.mapDomain Subtype.val e) 1) =
      if valuationPart (j := j) K = e then coeff (basePart hj K) h else 0 := by
  classical
  rw [coeff_mul_monomial, mul_one]
  set E := Finsupp.mapDomain Subtype.val e with hE
  have hle : E ≤ K ↔ e ≤ valuationPart (j := j) K := by
    rw [Finsupp.le_def, Finsupp.le_def]
    constructor
    · intro h y
      have := h y.1
      rwa [hE, mapVars_val] at this
    · intro h x
      rw [hE, mapVars_apply]
      split_ifs with hx
      · exact h ⟨x, hx⟩
      · exact Nat.zero_le _
  have hv : valuationPart (j := j) (K - E) = valuationPart K - e := by
    ext y
    simp only [component_apply, Finsupp.tsub_apply, hE, mapVars_val]
  have hb : basePart hj (K - E) = basePart hj K := by
    ext m
    simp only [basePart_apply, Finsupp.tsub_apply, hE, mapVars_castLE, tsub_zero]
  by_cases hK : valuationPart (j := j) K = e
  · rw [if_pos (hle.2 hK.ge), coeff_embed, if_pos (by rw [hv, hK, tsub_self]), hb, if_pos hK]
  · rw [if_neg hK]
    split_ifs with h1
    · rw [coeff_embed, if_neg]
      rw [hv]
      intro h0
      exact hK (le_antisymm (tsub_eq_zero_iff_le.1 h0) (hle.1 h1))
    · rfl
end

theorem finsum_eq_sum_range {α β M : Type*} [AddCommMonoid M] {f : α → M} {g : β → α}
    (hg : Function.Injective g) (h : Function.support f ⊆ Set.range g) : ∑ᶠ a, f a = ∑ᶠ b, f (g b) := by
  rw [← finsum_mem_range hg, finsum_mem_def, Set.indicator_eq_self.2 h]

section
variable {P : Type u} [NormedField P] {n j : ℕ}

noncomputable def constantCoeff {P : Type u} [NormedField P] {n j : ℕ} (hj : j + 1 ≤ n) (c : Fin (j + 1) → series (j + 1) P)
    (q : ℕ) : Fin n → series n P :=
  fun m => if h : (m : ℕ) < j + 1 then AffineSemistableModels.chartLift hj (c ⟨m, h⟩) else X m ^ q

theorem constantCoeff_castLE (hj : j + 1 ≤ n) (c : Fin (j + 1) → series (j + 1) P) (q : ℕ) (m : Fin (j + 1)) :
    constantCoeff hj c q (Fin.castLE hj m) = AffineSemistableModels.chartLift hj (c m) := by
  rw [constantCoeff, dif_pos (show ((Fin.castLE hj m : Fin n) : ℕ) < j + 1 from m.2)]
  rfl

theorem constantCoeff_vecTail (hj : j + 1 ≤ n) (c : Fin (j + 1) → series (j + 1) P) (q : ℕ) (y : valuationVector n (j + 1)) :
    constantCoeff hj c q y.1 = X y.1 ^ q := by
  rw [constantCoeff, dif_neg (not_lt.2 y.2)]

theorem coeffMap_prod (q : ℕ) (b : valuationVector n j →₀ ℕ) :
    (b.prod fun y e => ((X y.1 : series n P) ^ q) ^ e) = MvPowerSeries.monomial (Finsupp.mapDomain Subtype.val (q • b)) 1 := by
  classical
  induction b using Finsupp.induction with
  | zero => simp
  | single_add a b f ha hb ih =>
    rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]), ih, Finsupp.prod_single_index (by simp),
      smul_add, Finsupp.mapDomain_add, Finsupp.smul_single, Finsupp.mapDomain_single, ← pow_mul, X_pow_eq,
      monomial_mul_monomial, mul_one, smul_eq_mul]

theorem constantCoeff_prod (hj : j + 1 ≤ n) (c : Fin (j + 1) → series (j + 1) P) (q : ℕ) (d : Fin n →₀ ℕ) :
    (d.prod fun s e => constantCoeff hj c q s ^ e) =
      AffineSemistableModels.chartLift hj ((basePart hj d).prod fun m e => c m ^ e) *
        MvPowerSeries.monomial (Finsupp.mapDomain Subtype.val (q • valuationPart (j := j + 1) d)) 1 := by
  classical
  conv_lhs => rw [← join_components hj d]
  rw [joinIdeal, Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
    Finsupp.prod_mapDomain_index (by simp) (by intros; rw [pow_add]),
    Finsupp.prod_mapDomain_index (by simp) (by intros; rw [pow_add])]
  simp only [constantCoeff_castLE, constantCoeff_vecTail]
  rw [embed_prod, coeffMap_prod]

theorem hasSubst_constantCoeff (hj : j + 1 ≤ n) (c : Fin (j + 1) → series (j + 1) P) (q : ℕ) (hq : 0 < q)
    (hc0 : ∀ m, MvPowerSeries.constantCoeff (c m) = 0) : HasSubst (constantCoeff hj c q) :=
  hasSubst_of_constantCoeff_zero fun m => by
    unfold constantCoeff
    split_ifs
    · unfold AffineSemistableModels.chartLift
      rw [constantCoeff_subst_zero (fun _ => constantCoeff_X _)]
      exact hc0 _
    · rw [map_pow, constantCoeff_X, zero_pow hq.ne']

theorem coeff_subst_constantCoeff (hj : j + 1 ≤ n) (c : Fin (j + 1) → series (j + 1) P) (q : ℕ) (hq : 0 < q)
    (hc0 : ∀ m, MvPowerSeries.constantCoeff (c m) = 0) (G : series n P) (K : Fin n →₀ ℕ) :
    coeff K (subst (constantCoeff hj c q) G) = ∑ᶠ d : Fin n →₀ ℕ, coeff d G •
      (if valuationPart (j := j + 1) K = q • valuationPart d then coeff (basePart hj K) ((basePart hj d).prod fun m e => c m ^ e)
        else 0) := by
  rw [coeff_subst (hasSubst_constantCoeff hj c q hq hc0)]
  refine finsum_congr fun d => ?_
  rw [constantCoeff_prod, coeff_embed_mul_monomial]

theorem coeff_subst_constantCoeff_join (hj : j + 1 ≤ n) (c : Fin (j + 1) → series (j + 1) P) (q : ℕ) (hq : 0 < q)
    (hc0 : ∀ m, MvPowerSeries.constantCoeff (c m) = 0) (G : series n P) (I' : Fin (j + 1) →₀ ℕ) (J : valuationVector n (j + 1) →₀ ℕ) :
    coeff (joinIdeal hj I' (q • J)) (subst (constantCoeff hj c q) G) = coeff I' (subst c (AffineSemistableModels.coordinateValuation hj G J)) := by
  classical
  rw [coeff_subst_constantCoeff hj c q hq hc0, component_join, basePart_join,
    coeff_subst (hasSubst_of_constantCoeff_zero hc0)]
  have hinj : Function.Injective fun r : Fin (j + 1) →₀ ℕ => joinIdeal hj r J := fun r r' h => by
    simpa [basePart_join] using congrArg (basePart hj) h
  have hsupp : (Function.support fun d : Fin n →₀ ℕ => coeff d G •
      if q • J = q • valuationPart (j := j + 1) d then coeff I' ((basePart hj d).prod fun m e => c m ^ e) else 0) ⊆
      Set.range fun r => joinIdeal hj r J := by
    intro d hd
    rw [Function.mem_support] at hd
    refine ⟨basePart hj d, ?_⟩
    have h1 : q • J = q • valuationPart (j := j + 1) d := by
      by_contra h
      exact hd (by rw [if_neg h, smul_zero])
    have hJ : valuationPart (j := j + 1) d = J := by
      ext y
      have h2 := DFunLike.congr_fun h1 y
      simp only [Finsupp.smul_apply, smul_eq_mul] at h2
      exact (Nat.eq_of_mul_eq_mul_left hq h2).symm
    simp only
    rw [← hJ, join_components]
  rw [finsum_eq_sum_range hinj hsupp]
  refine finsum_congr fun r => ?_
  simp only [component_join, basePart_join, if_true]
  rfl

theorem coeff_subst_constantCoeff_zero (hj : j + 1 ≤ n) (c : Fin (j + 1) → series (j + 1) P) (q : ℕ) (hq : 0 < q)
    (hc0 : ∀ m, MvPowerSeries.constantCoeff (c m) = 0) (G : series n P) (K : Fin n →₀ ℕ)
    (hK : ∀ J, valuationPart (j := j + 1) K ≠ q • J) : coeff K (subst (constantCoeff hj c q) G) = 0 := by
  rw [coeff_subst_constantCoeff hj c q hq hc0]
  exact finsum_eq_zero_of_forall_eq_zero fun d => by rw [if_neg (hK _), smul_zero]
end

section
variable {P : Type u} [NormedField P] {n j : ℕ}

theorem isIntegral_X {σ : Type} (i : σ) : IntegralityCondition (X i : MvPowerSeries σ P) := by
  classical
  intro I
  rw [coeff_X]
  split_ifs <;> simp

theorem hasBoundedCoeffs_coeffMap (hj : j ≤ n) {F : series n P} (hF : IsBounded F) (I : valuationVector n j →₀ ℕ) : IsBounded (AffineSemistableModels.coordinateValuation hj F I) := by
  obtain ⟨B, hB⟩ := hF
  exact ⟨B, fun J => by rw [coeff_coeffMap]; exact hB _⟩

theorem coeffwiseInjective_constantCoeff {P : Type u} [NormedField P] [IsUltrametricDist P] {n j : ℕ} (hj : j + 1 ≤ n)
    (c : Fin (j + 1) → series (j + 1) P) (q : ℕ) (hq : 0 < q) (hc : ComparisonInjective c) : ComparisonInjective (constantCoeff hj c q) := by
  have hc0 : ∀ m, MvPowerSeries.constantCoeff (c m) = 0 := fun m => (hc.1 m).2
  refine ⟨fun m => ?_, fun g hg I => ?_⟩
  · unfold constantCoeff
    split_ifs
    · unfold AffineSemistableModels.chartLift
      exact ⟨hasIntegralCoeffs_subst (fun _ => constantCoeff_X _) (fun _ => isIntegral_X _) (hc.1 _).1,
        by rw [constantCoeff_subst_zero (fun _ => constantCoeff_X _)]; exact hc0 _⟩
    · exact ⟨hasIntegralCoeffs_pow (isIntegral_X _) q, by rw [map_pow, constantCoeff_X, zero_pow hq.ne']⟩
  · obtain ⟨I'', hI''⟩ := hc.2 _ (hasBoundedCoeffs_coeffMap hj hg (valuationPart (j := j + 1) I)) (basePart hj I)
    refine ⟨joinIdeal hj I'' (q • valuationPart (j := j + 1) I), ?_⟩
    rw [coeff_subst_constantCoeff_join hj c q hq hc0]
    calc ‖coeff I g‖ = ‖coeff (basePart hj I) (AffineSemistableModels.coordinateValuation hj g (valuationPart I))‖ := by rw [coeff_coeffMap, join_components]
      _ ≤ _ := hI''

theorem norm_coeff_pow_le [IsUltrametricDist P] {σ : Type} {f : MvPowerSeries σ P} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ I, ‖coeff I f‖ ≤ B) (k : ℕ) (I : σ →₀ ℕ) : ‖coeff I (f ^ k)‖ ≤ B ^ k := by
  classical
  induction k generalizing I with
  | zero => rw [pow_zero, pow_zero]; exact hasIntegralCoeffs_one I
  | succ k ih => rw [pow_succ, pow_succ]; exact norm_coeff_mul_le (pow_nonneg hB k) hB ih hf I

theorem coeffMap_map {Q : Type u} [NormedField Q] (φ : P →+* Q) (hj : j ≤ n) (F : series n P) (J : valuationVector n j →₀ ℕ) :
    AffineSemistableModels.coordinateValuation hj (map φ F) J = map φ (AffineSemistableModels.coordinateValuation hj F J) := by
  ext I
  rw [coeff_coeffMap, coeff_map, coeff_map, coeff_coeffMap]

theorem coeffMap_expand (q : ℕ) (hq : q ≠ 0) (hj : j ≤ n) (F : series n P) (J : valuationVector n j →₀ ℕ) :
    AffineSemistableModels.coordinateValuation hj (expand q hq F) (q • J) = expand q hq (AffineSemistableModels.coordinateValuation hj F J) := by
  classical
  ext I
  rw [coeff_coeffMap]
  by_cases hI : ∀ m, q ∣ I m
  · set I₀ : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => I m / q
    have hI₀ : I = q • I₀ := by
      ext m
      simp only [I₀, Finsupp.smul_apply, Finsupp.coe_equivFunOnFinite_symm, smul_eq_mul]
      exact (Nat.mul_div_cancel' (hI m)).symm
    rw [hI₀, join_smul, coeff_expand_smul, coeff_expand_smul, coeff_coeffMap]
  · push Not at hI
    obtain ⟨m, hm⟩ := hI
    rw [coeff_expand_of_not_dvd q hq _ (i := m) hm, coeff_expand_of_not_dvd q hq _ (i := Fin.castLE hj m)]
    rwa [join_apply, dif_pos (show ((Fin.castLE hj m : Fin n) : ℕ) < j from m.2)]
end

section
variable {P : Type u} [NormedField P] {n j : ℕ}

theorem coeffMap_pow {p : ℕ} [hp : Fact p.Prime] [CharP P p] (hj : j ≤ n) (N : ℕ) (F : series n P)
    (J : valuationVector n j →₀ ℕ) : AffineSemistableModels.coordinateValuation hj (F ^ p ^ N) (p ^ N • J) = AffineSemistableModels.coordinateValuation hj F J ^ p ^ N := by
  rw [pow_eq_expand (p := p) N F, pow_eq_expand (p := p) N (AffineSemistableModels.coordinateValuation hj F J), coeffMap_expand, coeffMap_map (Q := P)]

theorem constantCoeff_pow {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p]
    {n j : ℕ} (hj : j + 1 ≤ n) (c : Fin (j + 1) → series (j + 1) P) (N : ℕ) (hc : ComparisonInjective c)
    (H : ∀ g : series (j + 1) P, IsBounded g → ∃ g' : series (j + 1) P, IsBounded g' ∧ g ^ p ^ N = subst c g')
    (f : series n P) (hf : IsBounded f) : ∃ G : series n P, IsBounded G ∧ f ^ p ^ N = subst (constantCoeff hj c (p ^ N)) G := by
  classical
  have hq : 0 < p ^ N := pow_pos (Fact.out : p.Prime).pos N
  have hc0 : ∀ m, MvPowerSeries.constantCoeff (c m) = 0 := fun m => (hc.1 m).2
  choose g' hg'b hg' using fun J : valuationVector n (j + 1) →₀ ℕ => H (AffineSemistableModels.coordinateValuation hj f J) (hasBoundedCoeffs_coeffMap hj hf J)
  let G : series n P := fun K => coeff (basePart hj K) (g' (valuationPart K))
  have hG : ∀ J, AffineSemistableModels.coordinateValuation hj G J = g' J := by
    intro J
    ext I
    rw [coeff_coeffMap]
    show coeff (basePart hj (joinIdeal hj I J)) (g' (valuationPart (joinIdeal hj I J))) = _
    rw [basePart_join, component_join]
  obtain ⟨B, hB⟩ := hf
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨G, ⟨B ^ p ^ N, fun K => ?_⟩, ?_⟩
  · obtain ⟨I'', hI''⟩ := hc.2 _ (hg'b (valuationPart K)) (basePart hj K)
    calc ‖coeff K G‖ = ‖coeff (basePart hj K) (g' (valuationPart K))‖ := rfl
      _ ≤ _ := hI''
      _ = ‖coeff I'' (AffineSemistableModels.coordinateValuation hj f (valuationPart K) ^ p ^ N)‖ := by rw [hg']
      _ ≤ _ := norm_coeff_pow_le hB0 (fun J => by rw [coeff_coeffMap]; exact hB _) _ _
  · ext K
    by_cases hK : ∃ J, valuationPart (j := j + 1) K = p ^ N • J
    · obtain ⟨J, hJ⟩ := hK
      have hKe : K = joinIdeal hj (basePart hj K) (p ^ N • J) := by
        conv_lhs => rw [← join_components hj K]
        rw [hJ]
      rw [hKe, coeff_subst_constantCoeff_join hj c _ hq hc0, hG, ← hg', ← coeffMap_pow (p := p) hj N f J, coeff_coeffMap]
    · push Not at hK
      rw [coeff_subst_constantCoeff_zero hj c _ hq hc0 G K hK, pow_eq_expand (p := p) N f]
      have : ∃ y : valuationVector n (j + 1), ¬ p ^ N ∣ K y.1 := by
        by_contra h
        push Not at h
        apply hK (Finsupp.equivFunOnFinite.symm fun y => K y.1 / p ^ N)
        ext y
        simp only [component_apply, Finsupp.smul_apply, Finsupp.coe_equivFunOnFinite_symm, smul_eq_mul]
        exact (Nat.mul_div_cancel' (h y)).symm
      obtain ⟨y, hy⟩ := this
      exact coeff_expand_of_not_dvd _ _ _ (i := y.1) hy
end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ComparisonSubstitution

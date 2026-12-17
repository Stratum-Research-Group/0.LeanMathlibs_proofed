import Desingularization.LogResolution.ContractionFlows.RadicialFibrations
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.LogResolution.ContractionFlows.RemainderMonomialDecomposition
import Desingularization.LogResolution.ContractionFlows.IteratedFrobeniusInverse
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.DescendedModel
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {n j : ℕ}

noncomputable def basePart (hj : j ≤ n) (I : Fin n →₀ ℕ) : Fin j →₀ ℕ :=
  Finsupp.comapDomain (Fin.castLE hj) I (Fin.castLE_injective hj).injOn

noncomputable def fiberPart (I : Fin n →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ :=
  Finsupp.comapDomain Subtype.val I Subtype.val_injective.injOn

noncomputable def joinExponent (hj : j ≤ n) (a : Fin j →₀ ℕ) (b : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.mapDomain (Fin.castLE hj) a + Finsupp.mapDomain Subtype.val b

theorem basePart_apply (hj : j ≤ n) (I : Fin n →₀ ℕ) (m : Fin j) : basePart hj I m = I (Fin.castLE hj m) := rfl

theorem fiberPart_apply (I : Fin n →₀ ℕ) (m : Desingularization.NonarchimedeanAnalysis.FrameIndex n j) : fiberPart I m = I m.1 := rfl

theorem mapDomain_castLE_apply (hj : j ≤ n) (d : Fin j →₀ ℕ) (x : Fin n) :
    Finsupp.mapDomain (Fin.castLE hj) d x = if h : (x : ℕ) < j then d ⟨x, h⟩ else 0 := by
  split_ifs with h
  · have hx : x = Fin.castLE hj ⟨x, h⟩ := Fin.ext rfl
    conv_lhs => rw [hx]
    rw [Finsupp.mapDomain_apply_of_injective (Fin.castLE_injective hj)]
  · apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨y, rfl⟩; exact h y.2

theorem mapDomain_val_apply (e : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (x : Fin n) :
    Finsupp.mapDomain Subtype.val e x = if h : j ≤ (x : ℕ) then e ⟨x, h⟩ else 0 := by
  split_ifs with h
  · have hx : x = (⟨x, h⟩ : Desingularization.NonarchimedeanAnalysis.FrameIndex n j).1 := rfl
    conv_lhs => rw [hx]
    rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
  · apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨y, rfl⟩; exact h y.2

theorem mapDomain_val_apply_val (e : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (y : Desingularization.NonarchimedeanAnalysis.FrameIndex n j) : Finsupp.mapDomain Subtype.val e y.1 = e y :=
  Finsupp.mapDomain_apply_of_injective Subtype.val_injective e y

theorem mapDomain_val_castLE (hj : j ≤ n) (e : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (m : Fin j) :
    Finsupp.mapDomain Subtype.val e (Fin.castLE hj m) = 0 := by
  rw [mapDomain_val_apply, dif_neg]; exact not_le.2 m.2

theorem joinExponent_apply (hj : j ≤ n) (a : Fin j →₀ ℕ) (b : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (x : Fin n) :
    joinExponent hj a b x = if h : (x : ℕ) < j then a ⟨x, h⟩ else b ⟨x, by omega⟩ := by
  rw [joinExponent, Finsupp.add_apply, mapDomain_castLE_apply, mapDomain_val_apply]
  split_ifs <;> omega

theorem basePart_joinExponent (hj : j ≤ n) (a : Fin j →₀ ℕ) (b : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : basePart hj (joinExponent hj a b) = a := by
  ext m; rw [basePart_apply, joinExponent_apply, dif_pos (show ((Fin.castLE hj m : Fin n) : ℕ) < j from m.2)]; rfl

theorem fiberPart_joinExponent (hj : j ≤ n) (a : Fin j →₀ ℕ) (b : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : fiberPart (joinExponent hj a b) = b := by
  ext y; rw [fiberPart_apply, joinExponent_apply, dif_neg (by have := y.2; omega)]

theorem joinExponent_basePart_fiberPart (hj : j ≤ n) (I : Fin n →₀ ℕ) : joinExponent hj (basePart hj I) (fiberPart I) = I := by
  ext x; rw [joinExponent_apply]; split_ifs <;> rfl

theorem joinExponent_smul (hj : j ≤ n) (q : ℕ) (a : Fin j →₀ ℕ) (b : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    joinExponent hj (q • a) (q • b) = q • joinExponent hj a b := by
  ext x; rw [Finsupp.smul_apply, joinExponent_apply, joinExponent_apply]; split_ifs <;> rfl

theorem mapDomain_castLE_eq_joinExponent (hj : j ≤ n) (d : Fin j →₀ ℕ) : Finsupp.mapDomain (Fin.castLE hj) d = joinExponent hj d 0 := by
  simp [joinExponent]
end

section
variable {P : Type u} [NormedField P] {n j : ℕ}

theorem coeff_fiberCoeff (hj : j ≤ n) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (J : Fin j →₀ ℕ) :
    coeff J (DeckTransformations.fiberCoeff hj F I) = coeff (joinExponent hj J I) F := rfl

theorem hasSubst_X_castLE (hj : j ≤ n) : HasSubst (fun m : Fin j => (X (Fin.castLE hj m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) :=
  hasSubst_of_constantCoeff_zero (fun _ => constantCoeff_X _)

theorem prod_X_castLE_pow_eq_monomial (hj : j ≤ n) (d : Fin j →₀ ℕ) :
    (d.prod fun s e => (X (Fin.castLE hj s) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ^ e) =
      monomial (Finsupp.mapDomain (Fin.castLE hj) d) 1 := by
  classical
  induction d using Finsupp.induction with
  | zero => simp
  | single_add a b f ha hb ih =>
    rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]), ih, Finsupp.prod_single_index (by simp),
      Finsupp.mapDomain_add, Finsupp.mapDomain_single, X_pow_eq, monomial_mul_monomial, mul_one]

theorem coeff_baseToAll (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin n →₀ ℕ) :
    coeff I (DeckTransformations.baseToAll hj f) = if fiberPart (j := j) I = 0 then coeff (basePart hj I) f else 0 := by
  classical
  unfold DeckTransformations.baseToAll
  rw [coeff_subst (hasSubst_X_castLE hj)]
  have hterm : ∀ d : Fin j →₀ ℕ, coeff d f • coeff I (d.prod fun s e => (X (Fin.castLE hj s) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ^ e)
      = if joinExponent hj d 0 = I then coeff d f else 0 := by
    intro d; rw [prod_X_castLE_pow_eq_monomial, coeff_monomial, mapDomain_castLE_eq_joinExponent]; split_ifs <;> simp_all [eq_comm]
  simp_rw [hterm]
  split_ifs with hI
  · rw [finsum_eq_single _ (basePart hj I)]
    · rw [if_pos]; conv_rhs => rw [← joinExponent_basePart_fiberPart hj I]
      rw [hI]
    · intro d hd; rw [if_neg]; intro h; apply hd; rw [← h, basePart_joinExponent]
  · rw [finsum_eq_zero_of_forall_eq_zero]
    intro d; rw [if_neg]; intro h; apply hI; rw [← h, fiberPart_joinExponent]

noncomputable def baseToAllAlgHom (hj : j ≤ n) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P := MvPowerSeries.substAlgHom (hasSubst_X_castLE (P := P) hj)

theorem baseToAllAlgHom_apply (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : baseToAllAlgHom hj f = DeckTransformations.baseToAll hj f := by
  rw [baseToAllAlgHom, coe_substAlgHom]; rfl

theorem prod_baseToAll_pow (hj : j ≤ n) (c : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (r : Fin j →₀ ℕ) :
    (r.prod fun m e => DeckTransformations.baseToAll hj (c m) ^ e) = DeckTransformations.baseToAll hj (r.prod fun m e => c m ^ e) := by
  rw [← baseToAllAlgHom_apply, Finsupp.prod, Finsupp.prod, map_prod]
  simp only [map_pow, baseToAllAlgHom_apply]

theorem coeff_baseToAll_mul_monomial (hj : j ≤ n) (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (e : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) (K : Fin n →₀ ℕ) :
    coeff K (DeckTransformations.baseToAll hj h * monomial (Finsupp.mapDomain Subtype.val e) 1) =
      if fiberPart (j := j) K = e then coeff (basePart hj K) h else 0 := by
  classical
  rw [coeff_mul_monomial, mul_one]
  set E := Finsupp.mapDomain Subtype.val e with hE
  have hle : E ≤ K ↔ e ≤ fiberPart (j := j) K := by
    rw [Finsupp.le_def, Finsupp.le_def]
    constructor
    · intro h y; have := h y.1; rwa [hE, mapDomain_val_apply_val] at this
    · intro h x; rw [hE, mapDomain_val_apply]; split_ifs with hx
      · exact h ⟨x, hx⟩
      · exact Nat.zero_le _
  have hv : fiberPart (j := j) (K - E) = fiberPart K - e := by
    ext y; simp only [fiberPart_apply, Finsupp.tsub_apply, hE, mapDomain_val_apply_val]
  have hb : basePart hj (K - E) = basePart hj K := by
    ext m; simp only [basePart_apply, Finsupp.tsub_apply, hE, mapDomain_val_castLE, tsub_zero]
  by_cases hK : fiberPart (j := j) K = e
  · rw [if_pos (hle.2 hK.ge), coeff_baseToAll, if_pos (by rw [hv, hK, tsub_self]), hb, if_pos hK]
  · rw [if_neg hK]; split_ifs with h1
    · rw [coeff_baseToAll, if_neg]; rw [hv]; intro h0
      exact hK (le_antisymm (tsub_eq_zero_iff_le.1 h0) (hle.1 h1))
    · rfl
end

theorem finsum_eq_finsum_comp_of_support_subset_range {α β M : Type*} [AddCommMonoid M] {f : α → M} {g : β → α}
    (hg : Function.Injective g) (h : Function.support f ⊆ Set.range g) : ∑ᶠ a, f a = ∑ᶠ b, f (g b) := by
  rw [← finsum_mem_range hg, finsum_mem_def, Set.indicator_eq_self.2 h]

section
variable {P : Type u} [NormedField P] {n j : ℕ}

noncomputable def baseFiberPowSubst {P : Type u} [NormedField P] {n j : ℕ} (hj : j + 1 ≤ n) (c : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P)
    (q : ℕ) : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P :=
  fun m => if h : (m : ℕ) < j + 1 then DeckTransformations.baseToAll hj (c ⟨m, h⟩) else X m ^ q

theorem baseFiberPowSubst_castLE (hj : j + 1 ≤ n) (c : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P) (q : ℕ) (m : Fin (j + 1)) :
    baseFiberPowSubst hj c q (Fin.castLE hj m) = DeckTransformations.baseToAll hj (c m) := by
  rw [baseFiberPowSubst, dif_pos (show ((Fin.castLE hj m : Fin n) : ℕ) < j + 1 from m.2)]; rfl

theorem baseFiberPowSubst_val (hj : j + 1 ≤ n) (c : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P) (q : ℕ) (y : Desingularization.NonarchimedeanAnalysis.FrameIndex n (j + 1)) :
    baseFiberPowSubst hj c q y.1 = X y.1 ^ q := by
  rw [baseFiberPowSubst, dif_neg (not_lt.2 y.2)]

theorem prod_X_val_pow_eq_monomial (q : ℕ) (b : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    (b.prod fun y e => ((X y.1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) ^ q) ^ e) = monomial (Finsupp.mapDomain Subtype.val (q • b)) 1 := by
  classical
  induction b using Finsupp.induction with
  | zero => simp
  | single_add a b f ha hb ih =>
    rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]), ih, Finsupp.prod_single_index (by simp),
      smul_add, Finsupp.mapDomain_add, Finsupp.smul_single, Finsupp.mapDomain_single, ← pow_mul, X_pow_eq,
      monomial_mul_monomial, mul_one, smul_eq_mul]

theorem prod_baseFiberPowSubst_pow (hj : j + 1 ≤ n) (c : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P) (q : ℕ) (d : Fin n →₀ ℕ) :
    (d.prod fun s e => baseFiberPowSubst hj c q s ^ e) =
      DeckTransformations.baseToAll hj ((basePart hj d).prod fun m e => c m ^ e) *
        monomial (Finsupp.mapDomain Subtype.val (q • fiberPart (j := j + 1) d)) 1 := by
  classical
  conv_lhs => rw [← joinExponent_basePart_fiberPart hj d]
  rw [joinExponent, Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
    Finsupp.prod_mapDomain_index (by simp) (by intros; rw [pow_add]),
    Finsupp.prod_mapDomain_index (by simp) (by intros; rw [pow_add])]
  simp only [baseFiberPowSubst_castLE, baseFiberPowSubst_val]
  rw [prod_baseToAll_pow, prod_X_val_pow_eq_monomial]

theorem hasSubst_baseFiberPowSubst (hj : j + 1 ≤ n) (c : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P) (q : ℕ) (hq : 0 < q)
    (hc0 : ∀ m, constantCoeff (c m) = 0) : HasSubst (baseFiberPowSubst hj c q) :=
  hasSubst_of_constantCoeff_zero fun m => by
    unfold baseFiberPowSubst; split_ifs
    · unfold DeckTransformations.baseToAll; rw [constantCoeff_subst_of_constantCoeff_eq_zero (fun _ => constantCoeff_X _)]; exact hc0 _
    · rw [map_pow, constantCoeff_X, zero_pow hq.ne']

theorem coeff_subst_baseFiberPowSubst (hj : j + 1 ≤ n) (c : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P) (q : ℕ) (hq : 0 < q)
    (hc0 : ∀ m, constantCoeff (c m) = 0) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (K : Fin n →₀ ℕ) :
    coeff K (subst (baseFiberPowSubst hj c q) G) = ∑ᶠ d : Fin n →₀ ℕ, coeff d G •
      (if fiberPart (j := j + 1) K = q • fiberPart d then coeff (basePart hj K) ((basePart hj d).prod fun m e => c m ^ e)
        else 0) := by
  rw [coeff_subst (hasSubst_baseFiberPowSubst hj c q hq hc0)]
  refine finsum_congr fun d => ?_
  rw [prod_baseFiberPowSubst_pow, coeff_baseToAll_mul_monomial]

theorem coeff_joinExponent_subst_baseFiberPowSubst (hj : j + 1 ≤ n) (c : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P) (q : ℕ) (hq : 0 < q)
    (hc0 : ∀ m, constantCoeff (c m) = 0) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (I' : Fin (j + 1) →₀ ℕ) (J : Desingularization.NonarchimedeanAnalysis.FrameIndex n (j + 1) →₀ ℕ) :
    coeff (joinExponent hj I' (q • J)) (subst (baseFiberPowSubst hj c q) G) = coeff I' (subst c (DeckTransformations.fiberCoeff hj G J)) := by
  classical
  rw [coeff_subst_baseFiberPowSubst hj c q hq hc0, fiberPart_joinExponent, basePart_joinExponent,
    coeff_subst (hasSubst_of_constantCoeff_zero hc0)]
  have hinj : Function.Injective fun r : Fin (j + 1) →₀ ℕ => joinExponent hj r J := fun r r' h => by
    simpa [basePart_joinExponent] using congrArg (basePart hj) h
  have hsupp : (Function.support fun d : Fin n →₀ ℕ => coeff d G •
      if q • J = q • fiberPart (j := j + 1) d then coeff I' ((basePart hj d).prod fun m e => c m ^ e) else 0) ⊆
      Set.range fun r => joinExponent hj r J := by
    intro d hd
    rw [Function.mem_support] at hd
    refine ⟨basePart hj d, ?_⟩
    have h1 : q • J = q • fiberPart (j := j + 1) d := by
      by_contra h; exact hd (by rw [if_neg h, smul_zero])
    have hJ : fiberPart (j := j + 1) d = J := by
      ext y; have h2 := DFunLike.congr_fun h1 y
      simp only [Finsupp.smul_apply, smul_eq_mul] at h2
      exact (Nat.eq_of_mul_eq_mul_left hq h2).symm
    simp only; rw [← hJ, joinExponent_basePart_fiberPart]
  rw [finsum_eq_finsum_comp_of_support_subset_range hinj hsupp]
  refine finsum_congr fun r => ?_
  simp only [fiberPart_joinExponent, basePart_joinExponent, if_true]
  rfl

theorem coeff_subst_baseFiberPowSubst_eq_zero (hj : j + 1 ≤ n) (c : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P) (q : ℕ) (hq : 0 < q)
    (hc0 : ∀ m, constantCoeff (c m) = 0) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (K : Fin n →₀ ℕ)
    (hK : ∀ J, fiberPart (j := j + 1) K ≠ q • J) : coeff K (subst (baseFiberPowSubst hj c q) G) = 0 := by
  rw [coeff_subst_baseFiberPowSubst hj c q hq hc0]
  exact finsum_eq_zero_of_forall_eq_zero fun d => by rw [if_neg (hK _), smul_zero]
end

section
variable {P : Type u} [NormedField P] {n j : ℕ}

theorem coeffNormLeOne_X {σ : Type} (i : σ) : CoeffNormLeOne (X i : MvPowerSeries σ P) := by
  classical
  intro I; rw [coeff_X]; split_ifs <;> simp

theorem hasBoundedCoeffs_fiberCoeff (hj : j ≤ n) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (DeckTransformations.fiberCoeff hj F I) := by
  obtain ⟨B, hB⟩ := hF
  exact ⟨B, fun J => by rw [coeff_fiberCoeff]; exact hB _⟩

theorem isCoeffwiseInjectiveSubst_baseFiberPowSubst {P : Type u} [NormedField P] [IsUltrametricDist P] {n j : ℕ} (hj : j + 1 ≤ n)
    (c : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P) (q : ℕ) (hq : 0 < q) (hc : IsCoeffwiseInjectiveSubst c) : IsCoeffwiseInjectiveSubst (baseFiberPowSubst hj c q) := by
  have hc0 : ∀ m, constantCoeff (c m) = 0 := fun m => (hc.1 m).2
  refine ⟨fun m => ?_, fun g hg I => ?_⟩
  · unfold baseFiberPowSubst; split_ifs
    · unfold DeckTransformations.baseToAll
      exact ⟨coeffNormLeOne_subst (fun _ => constantCoeff_X _) (fun _ => coeffNormLeOne_X _) (hc.1 _).1,
        by rw [constantCoeff_subst_of_constantCoeff_eq_zero (fun _ => constantCoeff_X _)]; exact hc0 _⟩
    · exact ⟨coeffNormLeOne_pow (coeffNormLeOne_X _) q, by rw [map_pow, constantCoeff_X, zero_pow hq.ne']⟩
  · obtain ⟨I'', hI''⟩ := hc.2 _ (hasBoundedCoeffs_fiberCoeff hj hg (fiberPart (j := j + 1) I)) (basePart hj I)
    refine ⟨joinExponent hj I'' (q • fiberPart (j := j + 1) I), ?_⟩
    rw [coeff_joinExponent_subst_baseFiberPowSubst hj c q hq hc0]
    calc ‖coeff I g‖ = ‖coeff (basePart hj I) (DeckTransformations.fiberCoeff hj g (fiberPart I))‖ := by rw [coeff_fiberCoeff, joinExponent_basePart_fiberPart]
      _ ≤ _ := hI''

theorem norm_coeff_pow_le_pow [IsUltrametricDist P] {σ : Type} {f : MvPowerSeries σ P} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ I, ‖coeff I f‖ ≤ B) (k : ℕ) (I : σ →₀ ℕ) : ‖coeff I (f ^ k)‖ ≤ B ^ k := by
  classical
  induction k generalizing I with
  | zero => rw [pow_zero, pow_zero]; exact coeffNormLeOne_one I
  | succ k ih => rw [pow_succ, pow_succ]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le (pow_nonneg hB k) hB ih hf I

theorem fiberCoeff_map {Q : Type u} [NormedField Q] (φ : P →+* Q) (hj : j ≤ n) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (J : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    DeckTransformations.fiberCoeff hj (map φ F) J = map φ (DeckTransformations.fiberCoeff hj F J) := by
  ext I; rw [coeff_fiberCoeff, coeff_map, coeff_map, coeff_fiberCoeff]

theorem fiberCoeff_expand (q : ℕ) (hq : q ≠ 0) (hj : j ≤ n) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (J : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    DeckTransformations.fiberCoeff hj (expand q hq F) (q • J) = expand q hq (DeckTransformations.fiberCoeff hj F J) := by
  classical
  ext I
  rw [coeff_fiberCoeff]
  by_cases hI : ∀ m, q ∣ I m
  · set I₀ : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => I m / q
    have hI₀ : I = q • I₀ := by
      ext m; simp only [I₀, Finsupp.smul_apply, Finsupp.coe_equivFunOnFinite_symm, smul_eq_mul]
      exact (Nat.mul_div_cancel' (hI m)).symm
    rw [hI₀, joinExponent_smul, coeff_expand_smul, coeff_expand_smul, coeff_fiberCoeff]
  · push Not at hI
    obtain ⟨m, hm⟩ := hI
    rw [coeff_expand_of_not_dvd q hq _ (i := m) hm, coeff_expand_of_not_dvd q hq _ (i := Fin.castLE hj m)]
    rwa [joinExponent_apply, dif_pos (show ((Fin.castLE hj m : Fin n) : ℕ) < j from m.2)]
end

section
variable {P : Type u} [NormedField P] {n j : ℕ}

theorem fiberCoeff_pow_char_pow {p : ℕ} [hp : Fact p.Prime] [CharP P p] (hj : j ≤ n) (N : ℕ) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)
    (J : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : DeckTransformations.fiberCoeff hj (F ^ p ^ N) (p ^ N • J) = DeckTransformations.fiberCoeff hj F J ^ p ^ N := by
  rw [pow_pow_eq_expand_map_iterateFrobenius (p := p) N F, pow_pow_eq_expand_map_iterateFrobenius (p := p) N (DeckTransformations.fiberCoeff hj F J), fiberCoeff_expand, fiberCoeff_map (Q := P)]

theorem exists_pow_eq_subst_baseFiberPowSubst {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p]
    {n j : ℕ} (hj : j + 1 ≤ n) (c : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P) (N : ℕ) (hc : IsCoeffwiseInjectiveSubst c)
    (H : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → ∃ g' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g' ∧ g ^ p ^ N = subst c g')
    (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : ∃ G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G ∧ f ^ p ^ N = subst (baseFiberPowSubst hj c (p ^ N)) G := by
  classical
  have hq : 0 < p ^ N := pow_pos (Fact.out : p.Prime).pos N
  have hc0 : ∀ m, constantCoeff (c m) = 0 := fun m => (hc.1 m).2
  choose g' hg'b hg' using fun J : Desingularization.NonarchimedeanAnalysis.FrameIndex n (j + 1) →₀ ℕ => H (DeckTransformations.fiberCoeff hj f J) (hasBoundedCoeffs_fiberCoeff hj hf J)
  let G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P := fun K => coeff (basePart hj K) (g' (fiberPart K))
  have hG : ∀ J, DeckTransformations.fiberCoeff hj G J = g' J := by
    intro J; ext I; rw [coeff_fiberCoeff]
    show coeff (basePart hj (joinExponent hj I J)) (g' (fiberPart (joinExponent hj I J))) = _
    rw [basePart_joinExponent, fiberPart_joinExponent]
  obtain ⟨B, hB⟩ := hf
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨G, ⟨B ^ p ^ N, fun K => ?_⟩, ?_⟩
  · obtain ⟨I'', hI''⟩ := hc.2 _ (hg'b (fiberPart K)) (basePart hj K)
    calc ‖coeff K G‖ = ‖coeff (basePart hj K) (g' (fiberPart K))‖ := rfl
      _ ≤ _ := hI''
      _ = ‖coeff I'' (DeckTransformations.fiberCoeff hj f (fiberPart K) ^ p ^ N)‖ := by rw [hg']
      _ ≤ _ := norm_coeff_pow_le_pow hB0 (fun J => by rw [coeff_fiberCoeff]; exact hB _) _ _
  · ext K
    by_cases hK : ∃ J, fiberPart (j := j + 1) K = p ^ N • J
    · obtain ⟨J, hJ⟩ := hK
      have hKe : K = joinExponent hj (basePart hj K) (p ^ N • J) := by
        conv_lhs => rw [← joinExponent_basePart_fiberPart hj K]
        rw [hJ]
      rw [hKe, coeff_joinExponent_subst_baseFiberPowSubst hj c _ hq hc0, hG, ← hg', ← fiberCoeff_pow_char_pow (p := p) hj N f J, coeff_fiberCoeff]
    · push Not at hK
      rw [coeff_subst_baseFiberPowSubst_eq_zero hj c _ hq hc0 G K hK, pow_pow_eq_expand_map_iterateFrobenius (p := p) N f]
      have : ∃ y : Desingularization.NonarchimedeanAnalysis.FrameIndex n (j + 1), ¬ p ^ N ∣ K y.1 := by
        by_contra h; push Not at h
        apply hK (Finsupp.equivFunOnFinite.symm fun y => K y.1 / p ^ N)
        ext y; simp only [fiberPart_apply, Finsupp.smul_apply, Finsupp.coe_equivFunOnFinite_symm, smul_eq_mul]
        exact (Nat.mul_div_cancel' (h y)).symm
      obtain ⟨y, hy⟩ := this
      exact coeff_expand_of_not_dvd _ _ _ (i := y.1) hy
end

end Desingularization.LogResolution.ArtinSchreierFlows.DescendedModel

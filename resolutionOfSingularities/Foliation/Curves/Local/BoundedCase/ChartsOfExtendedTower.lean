import Foliation.Curves.Local.BoundedCase.InputsFromEarlierSections
import Foliation.Curves.Local.BoundedCase.MonomialRefinement
import Foliation.Curves.Local.Derivations.ChartChangeMatrixEntries

universe u

namespace Foliation.Curves.Local.BoundedCase

open Derivations ThickTowers NormalModule BoundedCase

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem derivationToFun_apply_of_mem {L : IntermediateField k Ω} (θ : Derivation k L L) {a : Ω} (ha : a ∈ L) :
    derivationToFun θ a = ((θ ⟨a, ha⟩ : L) : Ω) := by
  classical
  unfold derivationToFun; rw [dif_pos ha]

theorem derivationToFun_apply_of_not_mem {L : IntermediateField k Ω} (θ : Derivation k L L) {a : Ω} (ha : a ∉ L) :
    derivationToFun θ a = 0 := by
  classical
  unfold derivationToFun; rw [dif_neg ha]

section Snoc
variable {T : BlockTower Ω} {n : ℕ} {z : Fin n → Ω}

theorem topField_le_snoc_topField (T : BlockTower Ω) (z : Fin n → Ω) :
    T.stageField F T.numBlocks ≤ (T.snoc z).stageField F (T.snoc z).numBlocks := by
  rw [T.L_snoc_J z F]; exact le_relAlgClosureAdjoin _ _

noncomputable def derivationRestrictToField {L L' : IntermediateField k Ω} (hle : L ≤ L') (D : Derivation k L' L') :
    Derivation k L Ω where
  toFun a := ((D ⟨(a : Ω), hle a.2⟩ : L') : Ω)
  map_add' a b := by
    have e := congrArg (fun x : L' => (x : Ω)) (map_add D ⟨(a : Ω), hle a.2⟩ ⟨(b : Ω), hle b.2⟩)
    exact e
  map_smul' c a := by
    have e := congrArg (fun x : L' => (x : Ω)) (D.map_smul c ⟨(a : Ω), hle a.2⟩)
    exact e
  map_one_eq_zero' := by
    have e := congrArg (fun x : L' => (x : Ω)) D.map_one_eq_zero
    exact e
  leibniz' a b := by
    have e := congrArg (fun x : L' => (x : Ω)) (D.leibniz ⟨(a : Ω), hle a.2⟩ ⟨(b : Ω), hle b.2⟩)
    rw [Algebra.smul_def, Algebra.smul_def]
    exact e

theorem derivationRestrictToField_apply {L L' : IntermediateField k Ω} (hle : L ≤ L') (D : Derivation k L' L') (a : L) :
    derivationRestrictToField hle D a = derivationToFun D (a : Ω) := by
  rw [derivationToFun_apply_of_mem D (hle a.2)]; rfl

theorem basisFieldsCompatibleWithTruncation (h : IsStandardFramedSetup K F) (h10 : ChartDerivationLatticeBasis K F) : BasisFieldsCompatibleWithTruncation K F := by
  intro T n z hT' c hc
  have := h.1.1
  have hT : T.IsBlockTower F := ((T.isTower_snoc_iff z F).1 hT').1
  have hc0 : c.restrict.IsTowerChart := (TowerChart.isChart_snoc_iff c).1 hc |>.1
  have hle := topField_le_snoc_topField (F := F) T z
  refine ⟨fun e s hs => ?_, fun q s hs => ?_⟩
  ·
    let D : Derivation k (T.stageField F T.numBlocks) Ω := derivationRestrictToField hle (c.basisDerivation (liftBasisIndex K F T z e)) -
      (Algebra.linearMap (T.stageField F T.numBlocks) Ω).compDer (c.restrict.basisDerivation e)
    have hD : ∀ a : T.stageField F T.numBlocks, D a = derivationToFun (c.basisDerivation (liftBasisIndex K F T z e)) a -
        ((c.restrict.basisDerivation e a : T.stageField F T.numBlocks) : Ω) := by
      intro a
      simp only [D, Derivation.coe_sub, Pi.sub_apply, derivationRestrictToField_apply]
      rfl
    have hcoord : ∀ e' : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index, c.restrict.coord e' ∈ derivationKernelField D := by
      intro e'
      have hm : c.restrict.coord e' ∈ T.stageField F T.numBlocks := Derivations.coord_mem_L_top h hT hc0 e'
      refine ⟨hm, ?_⟩
      rw [hD]
      have h1 := Derivations.isBasisDerivation_basisDerivation h10 hT hc0 e e' ⟨_, hm⟩ rfl
      have hcoordE : c.coord (liftBasisIndex K F T z e') = c.restrict.coord e' := by
        rcases e' with i | j | p
        · rfl
        · rfl
        · simp only [liftBasisIndex, Sum.map_inr, TowerChart.coord]; exact c.u_castSuccIdx p
      have h2 := Derivations.isBasisDerivation_basisDerivation h10 hT' hc (liftBasisIndex K F T z e) (liftBasisIndex K F T z e')
        ⟨_, hle hm⟩ hcoordE.symm
      rw [derivationToFun_apply_of_mem _ (hle hm)]
      rw [h2, h1]
      have hinj : liftBasisIndex K F T z e = liftBasisIndex K F T z e' ↔ e = e' := by
        constructor
        · intro heq
          rcases e with i | j | p <;> rcases e' with i' | j' | p' <;>
            simp [liftBasisIndex] at heq ⊢
          · exact heq
          · exact heq
          · exact T.castSuccIdx_injective z heq
        · rintro rfl; rfl
      by_cases hee : e = e'
      · subst hee
        rw [if_pos rfl, if_pos rfl]
        rcases e with i | j | p
        · exact sub_self _
        · simp [liftBasisIndex]
        · simp [liftBasisIndex]
      · rw [if_neg (fun h => hee (hinj.1 h)), if_neg hee, sub_self]
    have hL := L_le_derivationKernelField_of_charZero h.2 hc0 D T.numBlocks (fun i => hcoord (.inl i)) (fun j => hcoord (.inr (.inl j)))
      (fun p _ => hcoord (.inr (.inr p))) T.numBlocks le_rfl hs
    obtain ⟨hsL, h0⟩ := hL
    have := hD ⟨s, hsL⟩
    rw [h0] at this
    rw [derivationToFun_apply_of_mem _ hsL]
    exact (sub_eq_zero.mp this.symm)
  · have hk := L_le_derivationKernelField_basisDerivation_u h h10 hT' hc (T.lastIdx z q)
    have e1 : ((T.lastIdx z q).1 : ℕ) = T.numBlocks := rfl
    rw [e1, T.L_snoc_of_le z F T.numBlocks le_rfl] at hk
    obtain ⟨hsL, h0⟩ := hk hs
    rw [derivationToFun_apply_of_mem _ hsL, h0]; rfl

end Snoc

section Mat
open Matrix

theorem submatrix_equiv_pow {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {α : Type*} [Semiring α] (A : Matrix ι ι α) (e : κ ≃ ι) (N : ℕ) :
    (A ^ N).submatrix e e = (A.submatrix e e) ^ N := by
  induction N with
  | zero => simp [Matrix.submatrix_one_equiv]
  | succ N ih => rw [pow_succ, pow_succ, ← ih, Matrix.submatrix_mul_equiv]

theorem fromBlocks_zero_upper_right_pow {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {α : Type*} [Ring α] (P : Matrix m m α) (R : Matrix n m α) (S : Matrix n n α) (N : ℕ) :
    ∃ R' : Matrix n m α, (fromBlocks P 0 R S) ^ N = fromBlocks (P ^ N) 0 R' (S ^ N) := by
  induction N with
  | zero => exact ⟨0, by simp [Matrix.fromBlocks_one]⟩
  | succ N ih =>
    obtain ⟨R', hR'⟩ := ih
    refine ⟨R' * P + S ^ N * R, ?_⟩
    rw [pow_succ, hR', fromBlocks_multiply, pow_succ, pow_succ]
    simp

variable {Ω' : Type*} [NormedField Ω'] [IsUltrametricDist Ω']

theorem ultrametric_norm_sum_le_one {ι : Type*} (s : Finset ι) (f : ι → Ω') (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one h

theorem ultrametric_norm_sum_lt_one {ι : Type*} (s : Finset ι) (f : ι → Ω') (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · have : Nonempty ι := ⟨hne.choose⟩
    obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le s f
    exact lt_of_le_of_lt hle (h i (hi hne))

theorem ultrametric_norm_add_lt_one {a b : Ω'} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a + b‖ < 1 :=
  lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max a b) (max_lt ha hb)

theorem ultrametric_norm_add_le_one {a b : Ω'} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a + b‖ ≤ 1 :=
  le_trans (IsUltrametricDist.norm_add_le_max a b) (max_le ha hb)

theorem norm_mul_lt_one_of_lt_of_le {a b : Ω'} (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ < 1 := by
  rw [norm_mul]; nlinarith [norm_nonneg a, norm_nonneg b]

theorem norm_mul_le_one_of_le_of_le {a b : Ω'} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
  rw [norm_mul]; nlinarith [norm_nonneg a, norm_nonneg b]

theorem matrix_pow_congr_mod_small {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι Ω')
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (hB : ∀ i j, ‖B i j‖ ≤ 1) (hAB : ∀ i j, ‖A i j - B i j‖ < 1) (N : ℕ) :
    (∀ i j, ‖(A ^ N) i j‖ ≤ 1) ∧ (∀ i j, ‖(B ^ N) i j‖ ≤ 1) ∧ ∀ i j, ‖(A ^ N) i j - (B ^ N) i j‖ < 1 := by
  induction N with
  | zero =>
    refine ⟨fun i j => ?_, fun i j => ?_, fun i j => by simp⟩ <;>
    · by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  | succ N ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
    · rw [pow_succ, Matrix.mul_apply]
      exact ultrametric_norm_sum_le_one _ _ fun r _ => norm_mul_le_one_of_le_of_le (h1 i r) (hA r j)
    · rw [pow_succ, Matrix.mul_apply]
      exact ultrametric_norm_sum_le_one _ _ fun r _ => norm_mul_le_one_of_le_of_le (h2 i r) (hB r j)
    · rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
      refine ultrametric_norm_sum_lt_one _ _ fun r _ => ?_
      have : (A ^ N) i r * A r j - (B ^ N) i r * B r j =
          (A ^ N) i r * (A r j - B r j) + ((A ^ N) i r - (B ^ N) i r) * B r j := by ring
      rw [this]
      exact ultrametric_norm_add_lt_one (by rw [mul_comm]; exact norm_mul_lt_one_of_lt_of_le (hAB r j) (h1 i r))
        (norm_mul_lt_one_of_lt_of_le (h3 i r) (hB r j))

end Mat

section DerFn
variable {L : IntermediateField k Ω}

theorem derivationToFun_add (θ θ' : Derivation k L L) (a : Ω) : derivationToFun (θ + θ') a = derivationToFun θ a + derivationToFun θ' a := by
  by_cases ha : a ∈ L
  · simp only [derivationToFun_apply_of_mem _ ha, Derivation.add_apply, IntermediateField.coe_add]
  · simp only [derivationToFun_apply_of_not_mem _ ha, add_zero]

theorem derivationToFun_smul (g : L) (θ : Derivation k L L) (a : Ω) : derivationToFun (g • θ) a = (g : Ω) * derivationToFun θ a := by
  by_cases ha : a ∈ L
  · simp only [derivationToFun_apply_of_mem _ ha, Derivation.smul_apply, smul_eq_mul, IntermediateField.coe_mul]
  · simp only [derivationToFun_apply_of_not_mem _ ha, mul_zero]

theorem derivationToFun_sum {ι : Type*} (s : Finset ι) (θ : ι → Derivation k L L) (a : Ω) :
    derivationToFun (∑ i ∈ s, θ i) a = ∑ i ∈ s, derivationToFun (θ i) a := by
  classical
  induction s using Finset.induction_on with
  | empty => by_cases ha : a ∈ L <;> simp [derivationToFun_apply_of_mem, derivationToFun_apply_of_not_mem, ha]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, derivationToFun_add, ih]

theorem derivationToFun_mem (θ : Derivation k L L) (a : Ω) : derivationToFun θ a ∈ L := by
  by_cases ha : a ∈ L
  · rw [derivationToFun_apply_of_mem _ ha]; exact (θ ⟨a, ha⟩).2
  · rw [derivationToFun_apply_of_not_mem _ ha]; exact zero_mem L

theorem derivationToFun_apply_mul (θ : Derivation k L L) {a b : Ω} (ha : a ∈ L) (hb : b ∈ L) :
    derivationToFun θ (a * b) = a * derivationToFun θ b + b * derivationToFun θ a := by
  rw [derivationToFun_apply_of_mem _ (mul_mem ha hb), derivationToFun_apply_of_mem _ ha, derivationToFun_apply_of_mem _ hb]
  have := θ.leibniz ⟨a, ha⟩ ⟨b, hb⟩
  have e : (⟨a * b, mul_mem ha hb⟩ : L) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
  rw [e, this]
  simp only [smul_eq_mul, IntermediateField.coe_add, IntermediateField.coe_mul]

theorem derivationToFun_apply_add (θ : Derivation k L L) {a b : Ω} (ha : a ∈ L) (hb : b ∈ L) :
    derivationToFun θ (a + b) = derivationToFun θ a + derivationToFun θ b := by
  rw [derivationToFun_apply_of_mem _ (add_mem ha hb), derivationToFun_apply_of_mem _ ha, derivationToFun_apply_of_mem _ hb]
  have e : (⟨a + b, add_mem ha hb⟩ : L) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
  rw [e, map_add, IntermediateField.coe_add]

theorem derivationToFun_apply_sum (θ : Derivation k L L) {ι : Type*} (s : Finset ι) (a : ι → Ω)
    (ha : ∀ i ∈ s, a i ∈ L) : derivationToFun θ (∑ i ∈ s, a i) = ∑ i ∈ s, derivationToFun θ (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [derivationToFun_apply_of_mem _ (zero_mem L)]
    have e : (⟨0, zero_mem L⟩ : L) = 0 := rfl
    rw [e, map_zero]; rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      derivationToFun_apply_add θ (ha i (Finset.mem_insert_self i s))
        (Subalgebra.sum_mem (IntermediateField.toSubalgebra L) fun j hj => ha j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => ha j (Finset.mem_insert_of_mem hj)]

theorem derivationToFun_ext {θ θ' : Derivation k L L} (h : ∀ a ∈ L, derivationToFun θ a = derivationToFun θ' a) : θ = θ' := by
  ext a
  have := h a a.2
  rw [derivationToFun_apply_of_mem _ a.2, derivationToFun_apply_of_mem _ a.2] at this
  exact this

end DerFn

section Ext
variable {T : BlockTower Ω} {n : ℕ} {z : Fin n → Ω}

theorem derivation_eq_of_eq_on_coord (h : IsStandardFramedSetup K F) (h10 : ChartDerivationLatticeBasis K F) {T' : BlockTower Ω} (hT : T'.IsBlockTower F)
    {c : TowerChart F T'} (hc : c.IsTowerChart) {θ θ' : Derivation k (T'.stageField F T'.numBlocks) (T'.stageField F T'.numBlocks)}
    (heq : ∀ e, derivationToFun θ (c.coord e) = derivationToFun θ' (c.coord e)) : θ = θ' := by
  rw [eq_sum_basisFieldCoeff_smul_basisDerivation h h10 hT hc θ, eq_sum_basisFieldCoeff_smul_basisDerivation h h10 hT hc θ']
  refine Finset.sum_congr rfl fun e _ => ?_
  have hm := Derivations.coord_mem_L_top h hT hc e
  have h1 : θ (coordInTopField c e) = θ' (coordInTopField c e) := by
    apply Subtype.ext
    have := heq e
    rw [derivationToFun_apply_of_mem _ hm, derivationToFun_apply_of_mem _ hm] at this
    have hcl : coordInTopField c e = ⟨c.coord e, hm⟩ := Subtype.ext (coe_coordInTopField hm)
    rw [hcl]; exact this
  simp only [basisFieldCoeff, h1]

noncomputable abbrev adjoinedCoordinate (c : TowerChart F (T.snoc z)) (q : Fin n) : (T.snoc z).stageField F (T.snoc z).numBlocks :=
  coordInTopField c (.inr (.inr (T.lastIdx z q)))

noncomputable def derivationExtendKillingAdjoined (c : TowerChart F (T.snoc z)) (V : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) :
    Derivation k ((T.snoc z).stageField F (T.snoc z).numBlocks) ((T.snoc z).stageField F (T.snoc z).numBlocks) :=
  ∑ e, (IntermediateField.inclusion (topField_le_snoc_topField (F := F) T z) (basisFieldCoeff c.restrict V e)) •
    c.basisDerivation (liftBasisIndex K F T z e)

noncomputable def linearAdjoinedCoordDerivation (c : TowerChart F (T.snoc z)) (H0 : Fin n → Fin n → (T.snoc z).stageField F (T.snoc z).numBlocks) :
    Derivation k ((T.snoc z).stageField F (T.snoc z).numBlocks) ((T.snoc z).stageField F (T.snoc z).numBlocks) :=
  ∑ i, (∑ q, H0 i q * adjoinedCoordinate c q) • c.basisDerivation (.inr (.inr (T.lastIdx z i)))

variable (h : IsStandardFramedSetup K F) (h10 : ChartDerivationLatticeBasis K F) (hT' : (T.snoc z).IsBlockTower F) {c : TowerChart F (T.snoc z)}
  (hc : c.IsTowerChart)
include h h10 hT' hc

theorem adjoinedCoordinate_val (q : Fin n) : ((adjoinedCoordinate c q : (T.snoc z).stageField F (T.snoc z).numBlocks) : Ω) = c.normalizedCoord (T.lastIdx z q) :=
  coe_coordInTopField (Derivations.coord_mem_L_top h hT' hc _)

theorem derivationExtendKillingAdjoined_apply_baseField (V : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) {s : Ω} (hs : s ∈ T.stageField F T.numBlocks) :
    derivationToFun (derivationExtendKillingAdjoined c V) s = derivationToFun V s := by
  have hT : T.IsBlockTower F := ((T.isTower_snoc_iff z F).1 hT').1
  have hc0 : c.restrict.IsTowerChart := ((TowerChart.isChart_snoc_iff c).1 hc).1
  have htr := (basisFieldsCompatibleWithTruncation h h10) T z hT' c hc
  unfold derivationExtendKillingAdjoined
  rw [derivationToFun_sum]
  conv_rhs => rw [eq_sum_basisFieldCoeff_smul_basisDerivation h h10 hT hc0 V, derivationToFun_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [derivationToFun_smul, derivationToFun_smul, htr.1 e s hs]
  rfl

theorem derivationExtendKillingAdjoined_apply_adjoinedCoord (V : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) (q : Fin n) :
    derivationToFun (derivationExtendKillingAdjoined c V) (c.normalizedCoord (T.lastIdx z q)) = 0 := by
  unfold derivationExtendKillingAdjoined
  rw [derivationToFun_sum]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [derivationToFun_smul]
  have hm : c.normalizedCoord (T.lastIdx z q) ∈ (T.snoc z).stageField F (T.snoc z).numBlocks :=
    Derivations.coord_mem_L_top h hT' hc (.inr (.inr (T.lastIdx z q)))
  have := Derivations.isBasisDerivation_basisDerivation h10 hT' hc (liftBasisIndex K F T z e) (.inr (.inr (T.lastIdx z q)))
    ⟨c.normalizedCoord (T.lastIdx z q), hm⟩ rfl
  rw [derivationToFun_apply_of_mem _ hm]
  rw [this, if_neg, mul_zero]
  rcases e with i | j | p <;> simp [liftBasisIndex, T.castSuccIdx_ne_lastIdx]

theorem linearAdjoinedCoordDerivation_apply_baseField (H0 : Fin n → Fin n → (T.snoc z).stageField F (T.snoc z).numBlocks) {s : Ω} (hs : s ∈ T.stageField F T.numBlocks) :
    derivationToFun (linearAdjoinedCoordDerivation c H0) s = 0 := by
  have htr := (basisFieldsCompatibleWithTruncation h h10) T z hT' c hc
  unfold linearAdjoinedCoordDerivation
  rw [derivationToFun_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [derivationToFun_smul, htr.2 i s hs, mul_zero]

theorem linearAdjoinedCoordDerivation_apply_adjoinedCoord (H0 : Fin n → Fin n → (T.snoc z).stageField F (T.snoc z).numBlocks) (i : Fin n) :
    derivationToFun (linearAdjoinedCoordDerivation c H0) (c.normalizedCoord (T.lastIdx z i)) = ∑ q, (H0 i q : Ω) * c.normalizedCoord (T.lastIdx z q) := by
  unfold linearAdjoinedCoordDerivation
  rw [derivationToFun_sum, Finset.sum_eq_single i]
  · rw [derivationToFun_smul]
    have hm : c.normalizedCoord (T.lastIdx z i) ∈ (T.snoc z).stageField F (T.snoc z).numBlocks :=
      Derivations.coord_mem_L_top h hT' hc (.inr (.inr (T.lastIdx z i)))
    have := Derivations.isBasisDerivation_basisDerivation h10 hT' hc (.inr (.inr (T.lastIdx z i))) (.inr (.inr (T.lastIdx z i)))
      ⟨c.normalizedCoord (T.lastIdx z i), hm⟩ rfl
    rw [derivationToFun_apply_of_mem _ hm]
    rw [this, if_pos rfl]
    simp only [Sum.isLeft_inr, Bool.false_eq_true, if_false, mul_one]
    simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, adjoinedCoordinate_val h h10 hT' hc]
  · intro i' _ hi'
    rw [derivationToFun_smul]
    have hm : c.normalizedCoord (T.lastIdx z i) ∈ (T.snoc z).stageField F (T.snoc z).numBlocks :=
      Derivations.coord_mem_L_top h hT' hc (.inr (.inr (T.lastIdx z i)))
    have := Derivations.isBasisDerivation_basisDerivation h10 hT' hc (.inr (.inr (T.lastIdx z i'))) (.inr (.inr (T.lastIdx z i)))
      ⟨c.normalizedCoord (T.lastIdx z i), hm⟩ rfl
    rw [derivationToFun_apply_of_mem _ hm]
    rw [this, if_neg, mul_zero]
    intro heq
    simp only [Sum.inr.injEq] at heq
    exact hi' (T.lastIdx_injective z heq)
  · intro hi; exact absurd (Finset.mem_univ i) hi

end Ext

section Good
variable {T : BlockTower Ω} {n : ℕ} {z : Fin n → Ω}

theorem basisFieldCoeff_mem_R (h : IsStandardFramedSetup K F) (h7 : ChartRingsRegularHenselisation K F) {T' : BlockTower Ω} (hT : T'.IsBlockTower F)
    {c0 : TowerChart F T'} (hc0 : c0.IsTowerChart) {V : Derivation k (T'.stageField F T'.numBlocks) (T'.stageField F T'.numBlocks)}
    (hV : V ∈ c0.logDerivations) (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T'.Index) : (basisFieldCoeff c0 V e : Ω) ∈ c0.stageRing T'.numBlocks := by
  have ft0 := topLevelRegularity_of_isChart h7 hT c0 hc0
  rcases e with i | j | p
  · have hm : c0.coord (.inl i) ∈ T'.stageField F T'.numBlocks := Derivations.coord_mem_L_top h hT hc0 (.inl i)
    have hcl : ((coordInTopField c0 (.inl i) : T'.stageField F T'.numBlocks) : Ω) = c0.monomial i := coe_coordInTopField hm
    obtain ⟨g, hg, hVg⟩ := hV.2 i (coordInTopField c0 (.inl i)) hcl
    have hne : c0.monomial i ≠ 0 := by
      intro h0; exact coordInTopField_inl_ne_zero h hc0 i (Subtype.ext (by rw [hcl, h0]; rfl))
    rw [basisFieldCoeff_inl, IntermediateField.coe_div, hVg, hcl, mul_div_cancel_left₀ _ hne]
    exact hg
  · rw [basisFieldCoeff_inr]
    have hm : c0.coord (.inr (.inl j)) ∈ T'.stageField F T'.numBlocks := Derivations.coord_mem_L_top h hT hc0 _
    have ht : F.residueCoord j ∈ c0.residueField := by
      obtain ⟨S, hS⟩ := hc0.isBaseChart.residueField_fg
      rw [hS]
      exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨j, rfl⟩)
    refine hV.1 _ ?_
    rw [coe_coordInTopField hm]; exact ft0.kap_subset ht
  · rw [basisFieldCoeff_inr]
    have hm : c0.coord (.inr (.inr p)) ∈ T'.stageField F T'.numBlocks := Derivations.coord_mem_L_top h hT hc0 _
    refine hV.1 _ ?_
    rw [coe_coordInTopField hm]; exact u_mem_R_top c0 p

theorem sumElim_castSuccIdx_lastIdx_bijective (T : BlockTower Ω) (z : Fin n → Ω) :
    Function.Bijective (Sum.elim (T.castSuccIdx z) (T.lastIdx z)) := by
    constructor
    · rintro (p | i) (p' | i') heq
      · simp only [Sum.elim_inl] at heq; rw [T.castSuccIdx_injective z heq]
      · exact absurd heq (T.castSuccIdx_ne_lastIdx z p i')
      · exact absurd heq.symm (T.castSuccIdx_ne_lastIdx z p' i)
      · simp only [Sum.elim_inr] at heq; rw [T.lastIdx_injective z heq]
    · intro p
      rcases T.snoc_idx_cases z p with ⟨p', rfl⟩ | ⟨i, rfl⟩
      · exact ⟨.inl p', rfl⟩
      · exact ⟨.inr i, rfl⟩

noncomputable def snocIdxEquiv (T : BlockTower Ω) (z : Fin n → Ω) : T.Index ⊕ Fin n ≃ (T.snoc z).Index :=
  Equiv.ofBijective _ (sumElim_castSuccIdx_lastIdx_bijective T z)

@[simp] theorem snocIdxEquiv_inl (T : BlockTower Ω) (z : Fin n → Ω) (p : T.Index) :
    snocIdxEquiv T z (.inl p) = T.castSuccIdx z p := rfl

@[simp] theorem snocIdxEquiv_inr (T : BlockTower Ω) (z : Fin n → Ω) (i : Fin n) :
    snocIdxEquiv T z (.inr i) = T.lastIdx z i := rfl

variable (h : IsStandardFramedSetup K F) (h10 : ChartDerivationLatticeBasis K F) (hT' : (T.snoc z).IsBlockTower F) {c : TowerChart F (T.snoc z)}
  (hc : c.IsTowerChart)
include h h10 hT' hc

theorem restr_R_subset_snoc_R : ∀ x ∈ c.restrict.stageRing T.numBlocks, x ∈ c.stageRing (T.snoc z).numBlocks := fun x hx => by
  rw [c.restrict_R_of_le T.numBlocks le_rfl] at hx; exact R_le_R_succ c T.numBlocks hx

theorem derivationExtendKillingAdjoined_mem_Lam (h7 : ChartRingsRegularHenselisation K F) {V : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)} (hV : V ∈ c.restrict.logDerivations) :
    derivationExtendKillingAdjoined c V ∈ c.logDerivations := by
  have hT : T.IsBlockTower F := ((T.isTower_snoc_iff z F).1 hT').1
  have hc0 : c.restrict.IsTowerChart := ((TowerChart.isChart_snoc_iff c).1 hc).1
  exact sum_smul_mem_Lam c _ _ _
    (fun e _ => restr_R_subset_snoc_R h h10 hT' hc _ (basisFieldCoeff_mem_R h h7 hT hc0 hV e))
    (fun e _ => (h10 _ hT' c hc).2.1 _)

theorem linearAdjoinedCoordDerivation_mem_Lam (H0 : Fin n → Fin n → (T.snoc z).stageField F (T.snoc z).numBlocks)
    (hH0 : ∀ i q, (H0 i q : Ω) ∈ c.stageRing (T.snoc z).numBlocks) : linearAdjoinedCoordDerivation c H0 ∈ c.logDerivations := by
  refine sum_smul_mem_Lam c _ _ _ (fun i _ => ?_) (fun i _ => (h10 _ hT' c hc).2.1 _)
  simp only [IntermediateField.coe_sum, IntermediateField.coe_mul]
  refine Subalgebra.sum_mem _ fun q _ => mul_mem (hH0 i q) ?_
  rw [adjoinedCoordinate_val h h10 hT' hc]
  exact u_mem_R_top c _

theorem isGoodLogDerivation_extend_add_linear (h7 : ChartRingsRegularHenselisation K F) (V : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) (hV : V ∈ c.restrict.logDerivations)
    (H0 : Fin n → Fin n → (T.snoc z).stageField F (T.snoc z).numBlocks) (hH0 : ∀ i q, (H0 i q : Ω) ∈ c.stageRing (T.snoc z).numBlocks)
    (hgood : c.restrict.IsGoodDerivation V ∨
      ∀ N : ℕ, ∃ i q, ¬ ‖((Matrix.of fun i q => (H0 i q : Ω)) ^ N) i q‖ < 1) :
    IsGoodLogDerivation c (derivationExtendKillingAdjoined c V + linearAdjoinedCoordDerivation c H0) := by
  classical
  have hT : T.IsBlockTower F := ((T.isTower_snoc_iff z F).1 hT').1
  have hc0 : c.restrict.IsTowerChart := ((TowerChart.isChart_snoc_iff c).1 hc).1
  have hle := topField_le_snoc_topField (F := F) T z
  have htr := (basisFieldsCompatibleWithTruncation h h10) T z hT' c hc
  set W := derivationExtendKillingAdjoined c V + linearAdjoinedCoordDerivation c H0 with hWdef
  have ft := topLevelRegularity_of_isChart h7 hT' c hc
  have ft0 := topLevelRegularity_of_isChart h7 hT c.restrict hc0
  have := ft.isLocalRing
  have := ft0.isLocalRing
  have hRR := restr_R_subset_snoc_R h h10 hT' hc
  have hWL : ∀ s ∈ T.stageField F T.numBlocks, derivationToFun W s = derivationToFun V s := fun s hs => by
    rw [hWdef, derivationToFun_add, derivationExtendKillingAdjoined_apply_baseField h h10 hT' hc V hs, linearAdjoinedCoordDerivation_apply_baseField h h10 hT' hc H0 hs, add_zero]
  have hWz : ∀ i, derivationToFun W (c.normalizedCoord (T.lastIdx z i)) = ∑ q, (H0 i q : Ω) * c.normalizedCoord (T.lastIdx z q) := fun i => by
    rw [hWdef, derivationToFun_add, derivationExtendKillingAdjoined_apply_adjoinedCoord h h10 hT' hc V i, linearAdjoinedCoordDerivation_apply_adjoinedCoord h h10 hT' hc H0 i, zero_add]
  have hWlam : W ∈ c.logDerivations :=
    add_mem_Lam c (derivationExtendKillingAdjoined_mem_Lam h h10 hT' hc h7 hV) (linearAdjoinedCoordDerivation_mem_Lam h h10 hT' hc H0 hH0)
  have hζsmall : ∀ q, ‖c.normalizedCoord (T.lastIdx z q)‖ < 1 := fun q =>
    (ft.norm_lt_one_iff_mem_span_xp_u ⟨c.normalizedCoord (T.lastIdx z q), u_mem_R_top c _⟩).2
      (Ideal.subset_span (Or.inr ⟨T.lastIdx z q, (T.lastIdx z q).1.isLt, rfl⟩))
  have hH0n : ∀ i q, ‖(H0 i q : Ω)‖ ≤ 1 := fun i q => (ft.subset_normLeOneIn (hH0 i q)).2
  refine ⟨hWlam, ?_⟩
  by_cases hA : ∃ s : T.stageField F T.numBlocks, (s : Ω) ∈ c.restrict.stageRing T.numBlocks ∧ ¬ ‖((V s : T.stageField F T.numBlocks) : Ω)‖ < 1
  · obtain ⟨s, hsR, hs⟩ := hA
    left
    refine ⟨⟨s, hle s.2⟩, hRR _ hsR, ?_⟩
    have := hWL s s.2
    rw [derivationToFun_apply_of_mem _ (hle s.2), derivationToFun_apply_of_mem _ s.2] at this
    rw [this]; exact hs
  push Not at hA
  rw [good_iff_or_not_isNilpotentOnCotangent]
  right
  intro hN

  have hWu : ∀ p (s : (T.snoc z).stageField F (T.snoc z).numBlocks), (s : Ω) = c.normalizedCoord p →
      ‖((W s : (T.snoc z).stageField F (T.snoc z).numBlocks) : Ω)‖ < 1 := by
    intro p s hs
    rcases T.snoc_idx_cases z p with ⟨p', rfl⟩ | ⟨i, rfl⟩
    · have hu : c.normalizedCoord (T.castSuccIdx z p') = c.restrict.normalizedCoord p' := c.u_castSuccIdx p'
      have hsL : (s : Ω) ∈ T.stageField F T.numBlocks := by rw [hs, hu]; exact u_mem_L_top h hT hc0 p'
      have e1 := hWL s hsL
      rw [derivationToFun_apply_of_mem _ s.2, derivationToFun_apply_of_mem _ hsL] at e1
      rw [e1]
      exact hA ⟨s, hsL⟩ (by simp only [hs, hu]; exact u_mem_R_top c.restrict p')
    · have e1 := hWz i
      rw [← hs, derivationToFun_apply_of_mem _ s.2] at e1
      rw [e1]
      refine ultrametric_norm_sum_lt_one _ _ fun q _ => ?_
      rw [mul_comm]; exact norm_mul_lt_one_of_lt_of_le (hζsmall q) (hH0n i q)
  have hWR : ∀ s : (T.snoc z).stageField F (T.snoc z).numBlocks, (s : Ω) ∈ c.stageRing (T.snoc z).numBlocks →
      ‖((W s : (T.snoc z).stageField F (T.snoc z).numBlocks) : Ω)‖ < 1 := by
    intro s hs
    obtain ⟨κ, hκ, hκs⟩ := ft.exists_mem_kap_norm_sub_lt_one s hs
    have hκR : κ ∈ c.stageRing (T.snoc z).numBlocks := ft.kap_subset hκ
    have hκR0 : κ ∈ c.restrict.stageRing T.numBlocks := ft0.kap_subset hκ
    have hκL : κ ∈ T.stageField F T.numBlocks := (ft0.subset_normLeOneIn hκR0).1
    have hdm := map_normLtOneInSubalgebra_subset_normLtOneInSubalgebra_of_mem_Lam c ft W hWlam hWu (s - ⟨κ, hle hκL⟩) ⟨sub_mem hs hκR, hκs⟩
    have hsplit : ((W s : (T.snoc z).stageField F (T.snoc z).numBlocks) : Ω) =
        ((W (s - ⟨κ, hle hκL⟩) : (T.snoc z).stageField F (T.snoc z).numBlocks) : Ω) +
          ((W ⟨κ, hle hκL⟩ : (T.snoc z).stageField F (T.snoc z).numBlocks) : Ω) := by
      rw [← IntermediateField.coe_add, ← map_add, sub_add_cancel]
    have hWκ := hWL κ hκL
    rw [derivationToFun_apply_of_mem _ (hle hκL), derivationToFun_apply_of_mem _ hκL] at hWκ
    rw [hsplit, hWκ]
    exact ultrametric_norm_add_lt_one hdm.2 (hA ⟨κ, hκL⟩ hκR0)
  obtain ⟨α, hαR, hα⟩ := exists_coeff_xp_of_mem_Lam c.restrict ft0 V hV
  have hWα : ∀ i (s : (T.snoc z).stageField F (T.snoc z).numBlocks), (s : Ω) = c.monomial i →
      ((W s : (T.snoc z).stageField F (T.snoc z).numBlocks) : Ω) = α i * c.monomial i := by
    intro i s hs
    have hsL : (s : Ω) ∈ T.stageField F T.numBlocks := by rw [hs]; exact xp_mem_L_top h.2 hc0 i
    have e1 := hWL s hsL
    rw [derivationToFun_apply_of_mem _ s.2, derivationToFun_apply_of_mem _ hsL] at e1
    rw [e1]; exact hα i ⟨s, hsL⟩ hs
  obtain ⟨hαs, N, hHN⟩ := (isNilpotentOnCotangent_iff_coeff_xp_and_coordJacobianMatrix h10 hT' c hc ft W hWlam hWR α (fun i => hRR _ (hαR i)) hWα).1 hN

  let e := snocIdxEquiv T z
  have hB11 : ((coordJacobianMatrix c W).submatrix e e).toBlocks₁₁ = coordJacobianMatrix c.restrict V := by
    ext p q
    simp only [Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.submatrix_apply, e, snocIdxEquiv_inl]
    simp only [coordJacobianMatrix, Matrix.of_apply]
    rw [c.u_castSuccIdx p, hWL _ (u_mem_L_top h hT hc0 p)]
    exact htr.1 (.inr (.inr q)) _ (derivationToFun_mem V _)
  have hB12 : ((coordJacobianMatrix c W).submatrix e e).toBlocks₁₂ = 0 := by
    ext p q
    simp only [Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.submatrix_apply, e, snocIdxEquiv_inl,
      snocIdxEquiv_inr, Matrix.zero_apply]
    simp only [coordJacobianMatrix, Matrix.of_apply]
    rw [c.u_castSuccIdx p, hWL _ (u_mem_L_top h hT hc0 p)]
    exact htr.2 q _ (derivationToFun_mem V _)
  set S := ((coordJacobianMatrix c W).submatrix e e).toBlocks₂₂ with hSdef
  have hBeq : (coordJacobianMatrix c W).submatrix e e =
      Matrix.fromBlocks (coordJacobianMatrix c.restrict V) 0 ((coordJacobianMatrix c W).submatrix e e).toBlocks₂₁ S := by
    rw [← hB11, ← hB12, hSdef, Matrix.fromBlocks_toBlocks]
  obtain ⟨R', hR'⟩ := fromBlocks_zero_upper_right_pow (coordJacobianMatrix c.restrict V) ((coordJacobianMatrix c W).submatrix e e).toBlocks₂₁ S N
  have hpow : ((coordJacobianMatrix c W) ^ N).submatrix e e = Matrix.fromBlocks ((coordJacobianMatrix c.restrict V) ^ N) 0 R' (S ^ N) := by
    rw [submatrix_equiv_pow, hBeq, hR']
  have hPN : ∀ p q, ((coordJacobianMatrix c.restrict V) ^ N) p q = ((coordJacobianMatrix c W) ^ N) (T.castSuccIdx z p) (T.castSuccIdx z q) :=
    fun p q => by
      have := congrFun (congrFun hpow (.inl p)) (.inl q)
      simp only [Matrix.submatrix_apply, e, snocIdxEquiv_inl, Matrix.fromBlocks_apply₁₁] at this
      exact this.symm
  have hSN : ∀ i q, (S ^ N) i q = ((coordJacobianMatrix c W) ^ N) (T.lastIdx z i) (T.lastIdx z q) := fun i q => by
    have := congrFun (congrFun hpow (.inr i)) (.inr q)
    simp only [Matrix.submatrix_apply, e, snocIdxEquiv_inr, Matrix.fromBlocks_apply₂₂] at this
    exact this.symm

  have hSval : ∀ i q, S i q = (H0 i q : Ω) + ∑ q', c.normalizedCoord (T.lastIdx z q') *
      derivationToFun (c.basisDerivation (.inr (.inr (T.lastIdx z q)))) (H0 i q' : Ω) := by
    intro i q
    simp only [hSdef, Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.submatrix_apply, e, snocIdxEquiv_inr]
    simp only [coordJacobianMatrix, Matrix.of_apply]
    rw [hWz i, derivationToFun_apply_sum _ Finset.univ (fun q' => (H0 i q' : Ω) * c.normalizedCoord (T.lastIdx z q'))
      fun q' _ => mul_mem (H0 i q').2 (show c.normalizedCoord (T.lastIdx z q') ∈ (T.snoc z).stageField F (T.snoc z).numBlocks from
        Derivations.coord_mem_L_top h hT' hc (.inr (.inr (T.lastIdx z q'))))]
    have hδ : ∀ q', derivationToFun (c.basisDerivation (.inr (.inr (T.lastIdx z q)))) (c.normalizedCoord (T.lastIdx z q')) =
        if q' = q then 1 else 0 := by
      intro q'
      have hm : c.normalizedCoord (T.lastIdx z q') ∈ (T.snoc z).stageField F (T.snoc z).numBlocks :=
        Derivations.coord_mem_L_top h hT' hc (.inr (.inr (T.lastIdx z q')))
      have := Derivations.isBasisDerivation_basisDerivation h10 hT' hc (.inr (.inr (T.lastIdx z q))) (.inr (.inr (T.lastIdx z q')))
        ⟨c.normalizedCoord (T.lastIdx z q'), hm⟩ rfl
      rw [derivationToFun_apply_of_mem _ hm, this]
      by_cases hq : q' = q
      · subst hq; simp
      · rw [if_neg, if_neg hq]
        intro heq; simp only [Sum.inr.injEq] at heq; exact hq (T.lastIdx_injective z heq).symm
    have hsplit : ∀ q', derivationToFun (c.basisDerivation (.inr (.inr (T.lastIdx z q)))) ((H0 i q' : Ω) * c.normalizedCoord (T.lastIdx z q')) =
        (H0 i q' : Ω) * (if q' = q then 1 else 0) + c.normalizedCoord (T.lastIdx z q') *
          derivationToFun (c.basisDerivation (.inr (.inr (T.lastIdx z q)))) (H0 i q' : Ω) := by
      intro q'
      rw [derivationToFun_apply_mul _ (H0 i q').2 (show c.normalizedCoord (T.lastIdx z q') ∈ (T.snoc z).stageField F (T.snoc z).numBlocks from
        Derivations.coord_mem_L_top h hT' hc (.inr (.inr (T.lastIdx z q')))), hδ]
    simp only [hsplit, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  have hbderR : ∀ q (x : Ω), x ∈ c.stageRing (T.snoc z).numBlocks →
      derivationToFun (c.basisDerivation (.inr (.inr (T.lastIdx z q)))) x ∈ c.stageRing (T.snoc z).numBlocks := by
    intro q x hx
    have hxL : x ∈ (T.snoc z).stageField F (T.snoc z).numBlocks := (ft.subset_normLeOneIn hx).1
    rw [derivationToFun_apply_of_mem _ hxL]
    exact ((h10 _ hT' c hc).2.1 _).1 ⟨x, hxL⟩ hx
  have hSH : ∀ i q, ‖S i q - (H0 i q : Ω)‖ < 1 := by
    intro i q
    rw [hSval i q, add_sub_cancel_left]
    refine ultrametric_norm_sum_lt_one _ _ fun q' _ => ?_
    exact norm_mul_lt_one_of_lt_of_le (hζsmall q') (ft.subset_normLeOneIn (hbderR q _ (hH0 i q'))).2
  have hSn : ∀ i q, ‖S i q‖ ≤ 1 := by
    intro i q
    have := hSH i q
    calc ‖S i q‖ = ‖(S i q - (H0 i q : Ω)) + (H0 i q : Ω)‖ := by rw [sub_add_cancel]
      _ ≤ 1 := ultrametric_norm_add_le_one this.le (hH0n i q)
  obtain ⟨-, -, hcong⟩ := matrix_pow_congr_mod_small S (Matrix.of fun i q => (H0 i q : Ω)) hSn
    (fun i q => hH0n i q) (fun i q => hSH i q) N
  have hP : ∀ p q, ‖((coordJacobianMatrix c.restrict V) ^ N) p q‖ < 1 := fun p q => by rw [hPN]; exact hHN _ _
  have hH : ∀ i q, ‖((Matrix.of fun i q => (H0 i q : Ω)) ^ N) i q‖ < 1 := by
    intro i q
    have h1 : ‖(S ^ N) i q‖ < 1 := by rw [hSN]; exact hHN _ _
    have h2 := hcong i q
    calc ‖((Matrix.of fun i q => (H0 i q : Ω)) ^ N) i q‖
        = ‖(S ^ N) i q - ((S ^ N) i q - ((Matrix.of fun i q => (H0 i q : Ω)) ^ N) i q)‖ := by
          rw [sub_sub_cancel]
      _ < 1 := by
          rw [sub_eq_add_neg]
          exact ultrametric_norm_add_lt_one h1 (by rw [norm_neg]; exact h2)
  rcases hgood with hg | hg
  · rw [good_iff_or_not_isNilpotentOnCotangent] at hg
    rcases hg with ⟨s, hs, hns⟩ | hnn
    · exact hns (hA s hs)
    · exact hnn ((isNilpotentOnCotangent_iff_coeff_xp_and_coordJacobianMatrix h10 hT c.restrict hc0 ft0 V hV hA α hαR hα).2 ⟨hαs, N, hP⟩)
  · obtain ⟨i, q, hiq⟩ := hg N
    exact hiq (hH i q)

end Good

end Foliation.Curves.Local.BoundedCase

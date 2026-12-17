import LargeCharacteristic.Invariant.Defs
import LargeCharacteristic.SaturatedField
import LargeCharacteristic.CentreIdealFacts
import LargeCharacteristic.Foundations.CentreIdeals
import LargeCharacteristic.Foundations.GaugeACC
import LargeCharacteristic.Invariant.Admissible
import LargeCharacteristic.Invariant.ScalingTransport
import LargeCharacteristic.Invariant.Transport
import LargeCharacteristic.Invariant.Attainment

noncomputable section

namespace LargeCharacteristic

namespace MonicSystem

open scoped ENNReal

variable {p N : ℕ} [Fact p.Prime] {σ k ι : Type*} [Fintype σ] [Field k] [CharP k p]

def weightedScale (d : σ → ℕ) (t : k) (g : MvPowerSeries σ k) : MvPowerSeries σ k :=
  fun b => t ^ (∑ s, b s * d s) * MvPowerSeries.coeff b g

def IsScalingStable (d : σ → ℕ) (n : ℕ) (c : ι → MvPowerSeries σ k) (v : Centre σ k) : Prop :=
  ∀ t : k, t ≠ 0 → (∀ (a : ℝ), ∀ g ∈ v.ideal a, weightedScale d t g ∈ v.ideal a) ∧
    ∀ i, weightedScale d t (c i) - t ^ n • c i ∈ v.ideal 1

private theorem scaling_exists_vandermonde_dual [Infinite k] (D : ℕ) (j : Fin D) :
    ∃ (t : Fin D → k) (x : Fin D → k), (∀ i, t i ≠ 0) ∧
      ∀ m : Fin D, ∑ i, x i * t i ^ (m : ℕ) = if m = j then 1 else 0 := by
  classical
  have hinf : ({0}ᶜ : Set k).Infinite := (Set.finite_singleton (0 : k)).infinite_compl
  have : Infinite ({0}ᶜ : Set k) := hinf.to_subtype
  let e : ℕ ↪ ({0}ᶜ : Set k) := Infinite.natEmbedding _
  let t : Fin D → k := fun i => (e i : k)
  have ht : Function.Injective t := by
    intro a b hab
    exact Fin.ext (e.injective (Subtype.ext hab))
  let V : Matrix (Fin D) (Fin D) k := Matrix.vandermonde t
  have hV : IsUnit V.det := isUnit_iff_ne_zero.2 (Matrix.det_vandermonde_ne_zero_iff.2 ht)
  refine ⟨t, Matrix.vecMul (Pi.single j 1) V⁻¹, fun i => (e i).2, fun m => ?_⟩
  have hx : Matrix.vecMul (Matrix.vecMul (Pi.single j 1) V⁻¹) V = Pi.single j 1 := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hV, Matrix.vecMul_one]
  have := congrFun hx m
  rw [Matrix.vecMul, dotProduct] at this
  simp only [V, Matrix.vandermonde_apply] at this
  rw [this, Pi.single_apply]

theorem scaling_weightedPart_mem [Infinite k] (d : σ → ℕ) (S : Submodule k (MvPowerSeries σ k))
    (hclosed : ∀ g, (∀ M : ℕ, ∃ h ∈ S, g - h ∈ seriesMaximalIdeal σ k ^ M) → g ∈ S)
    (hstable : ∀ t : k, t ≠ 0 → ∀ g ∈ S, weightedScale d t g ∈ S)
    {g : MvPowerSeries σ k} (hg : g ∈ S) (j : ℕ) :
    weightedPart (fun s => (d s : ℝ)) j g ∈ S := by
  classical
  refine hclosed _ fun M => ?_
  set D : ℕ := j + 1 + M * ∑ s, d s with hD
  obtain ⟨t, x, ht0, hx⟩ := scaling_exists_vandermonde_dual (k := k) D ⟨j, by omega⟩
  refine ⟨∑ i, x i • weightedScale d (t i) g,
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hstable _ (ht0 i) _ hg), ?_⟩
  rw [← le_seriesOrder_iff_mem_pow]
  refine MvPowerSeries.nat_le_order fun b hb => ?_
  set W : ℕ := ∑ s, b s * d s with hW
  have hWlt : W < D := by
    have h1 : W ≤ b.degree * ∑ s, d s := by
      rw [hW, Finsupp.degree_eq_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun s _ => ?_
      exact Nat.mul_le_mul_left _ (Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ s))
    have h2 : b.degree * ∑ s, d s ≤ M * ∑ s, d s := Nat.mul_le_mul_right _ hb.le
    omega
  have hwt : exponentWeight (fun s => (d s : ℝ)) b = (W : ℝ) := by
    simp only [exponentWeight, hW, Nat.cast_sum, Nat.cast_mul]
  have hscale : ∀ i, MvPowerSeries.coeff b (weightedScale d (t i) g) =
      t i ^ W * MvPowerSeries.coeff b g := fun i => rfl
  have hpart : MvPowerSeries.coeff b (weightedPart (fun s => (d s : ℝ)) (j : ℝ) g) =
      if W = j then MvPowerSeries.coeff b g else 0 := by
    show (if exponentWeight (fun s => (d s : ℝ)) b = (j : ℝ) then _ else _) = _
    rw [hwt]
    exact if_congr Nat.cast_inj rfl rfl
  have hsum : ∑ i, x i * t i ^ W = if W = j then 1 else 0 := by
    have := hx ⟨W, hWlt⟩
    simp only [Fin.mk.injEq] at this
    exact this
  rw [map_sub, map_sum, hpart]
  simp only [MvPowerSeries.coeff_smul, hscale]
  have : ∑ i, x i * (t i ^ W * MvPowerSeries.coeff b g) =
      (∑ i, x i * t i ^ W) * MvPowerSeries.coeff b g := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this, hsum]
  split_ifs <;> simp

theorem scaling_infinite_of_isSepClosed [IsSepClosed k] : Infinite k := by
  classical
  by_contra h
  rw [not_infinite_iff_finite] at h
  have := Fintype.ofFinite k
  set q := Fintype.card k with hq
  have hq1 : 1 < q := Fintype.one_lt_card
  let P : Polynomial k := Polynomial.X ^ q - Polynomial.X - 1
  have hq0 : (q : k) = 0 := FiniteField.cast_card_eq_zero k
  have hder : Polynomial.derivative P = -1 := by
    simp [P, Polynomial.derivative_X_pow, hq0]
  have hsep : P.Separable := by
    rw [Polynomial.separable_def, hder]
    exact isCoprime_one_right.neg_right
  have hdeg : P.degree ≠ 0 := by
    have h1 : (Polynomial.X + Polynomial.C 1 : Polynomial k).degree <
        (Polynomial.X ^ q : Polynomial k).degree := by
      rw [Polynomial.degree_X_pow, Polynomial.degree_X_add_C]
      exact_mod_cast hq1
    have : P = Polynomial.X ^ q - (Polynomial.X + Polynomial.C 1) := by
      simp only [P, Polynomial.C_1]; ring
    rw [this, Polynomial.degree_sub_eq_left_of_degree_lt h1, Polynomial.degree_X_pow]
    exact_mod_cast (by omega : q ≠ 0)
  obtain ⟨x, hx⟩ := IsSepClosed.exists_root P hdeg hsep
  have : x ^ q - x - 1 = 0 := by simpa [P] using hx
  rw [FiniteField.pow_card, sub_self, zero_sub, neg_eq_zero] at this
  exact one_ne_zero this

theorem scaling_mem_ideal_of_approx [Finite σ] (I : Ideal (MvPowerSeries σ k))
    {g : MvPowerSeries σ k} (h : ∀ M : ℕ, ∃ x ∈ I, g - x ∈ seriesMaximalIdeal σ k ^ M) :
    g ∈ I := by
  classical
  have hbot := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (R := MvPowerSeries σ k)
    (M := MvPowerSeries σ k ⧸ I) (I := seriesMaximalIdeal σ k)
    (by rw [Ne, Ideal.eq_top_iff_one]; exact one_notMem_seriesMaximalIdeal)
  have hmem : Ideal.Quotient.mk I g ∈ (⨅ i : ℕ, (seriesMaximalIdeal σ k) ^ i • ⊤ :
      Submodule (MvPowerSeries σ k) (MvPowerSeries σ k ⧸ I)) := by
    rw [Submodule.mem_iInf]
    intro M
    obtain ⟨x, hx, hgx⟩ := h M
    have : Ideal.Quotient.mk I g = (g - x) • (1 : MvPowerSeries σ k ⧸ I) := by
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, mul_one, map_sub,
        Ideal.Quotient.eq_zero_iff_mem.2 hx, sub_zero]
    rw [this]
    exact Submodule.smul_mem_smul hgx Submodule.mem_top
  rw [hbot, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hmem
  exact hmem

theorem scaling_coeff_weightedPart (w : σ → ℝ) (a : ℝ) (g : MvPowerSeries σ k) (b : σ →₀ ℕ) :
    MvPowerSeries.coeff b (weightedPart w a g) =
      if exponentWeight w b = a then MvPowerSeries.coeff b g else 0 := rfl

theorem scaling_sub_sum_weightedPart_mem (d : σ → ℕ) (g : MvPowerSeries σ k) (M D : ℕ)
    (hD : M * ∑ s, d s < D) :
    g - ∑ j ∈ Finset.range D, weightedPart (fun s => (d s : ℝ)) (j : ℝ) g ∈
      seriesMaximalIdeal σ k ^ M := by
  classical
  rw [← le_seriesOrder_iff_mem_pow]
  refine MvPowerSeries.nat_le_order fun b hb => ?_
  set W : ℕ := ∑ s, b s * d s with hW
  have hWlt : W < D := by
    have h1 : W ≤ b.degree * ∑ s, d s := by
      rw [hW, Finsupp.degree_eq_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun s _ => ?_
      exact Nat.mul_le_mul_left _ (Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ s))
    have h2 : b.degree * ∑ s, d s ≤ M * ∑ s, d s := Nat.mul_le_mul_right _ hb.le
    omega
  have hwt : exponentWeight (fun s => (d s : ℝ)) b = (W : ℝ) := by
    simp only [exponentWeight, hW, Nat.cast_sum, Nat.cast_mul]
  rw [map_sub, map_sum]
  simp only [scaling_coeff_weightedPart, hwt, Nat.cast_inj]
  rw [Finset.sum_ite_eq (Finset.range D) W, if_pos (Finset.mem_range.2 hWlt), sub_self]

theorem scaling_linearPart_weightedPart (d : σ → ℕ) (j : ℕ) (g : MvPowerSeries σ k) (t : σ) :
    linearPart (weightedPart (fun s => (d s : ℝ)) (j : ℝ) g) t =
      if d t = j then linearPart g t else 0 := by
  classical
  show MvPowerSeries.coeff (Finsupp.single t 1) (weightedPart _ _ g) = _
  rw [scaling_coeff_weightedPart, exponentWeight_single]
  exact if_congr Nat.cast_inj rfl rfl

theorem scaling_weightedPart_mem_maximalIdeal (w : σ → ℝ) (a : ℝ) {g : MvPowerSeries σ k}
    (hg : g ∈ seriesMaximalIdeal σ k) : weightedPart w a g ∈ seriesMaximalIdeal σ k := by
  rw [mem_seriesMaximalIdeal] at hg ⊢
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, scaling_coeff_weightedPart,
    MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hg]
  simp

theorem scaling_exists_homogeneous_parameters (d : σ → ℕ) {Y : σ → MvPowerSeries σ k}
    (hY : IsParameters Y) :
    ∃ (r : σ → ℕ) (π : σ ≃ σ),
      IsParameters (fun s => weightedPart (fun s => (d s : ℝ)) (r s : ℝ) (Y s)) ∧
        ∀ s, d (π s) = r s := by
  classical
  let J : Finset ℕ := Finset.univ.image d
  let A : Matrix σ σ k := fun s t => linearPart (Y s) t
  have hA : IsUnit A := Matrix.linearIndependent_rows_iff_isUnit.1 hY.linearIndependent
  let P : ℕ → (σ → k) → (σ → k) := fun j v t => if d t = j then v t else 0
  have hsum : ∀ s, A s = ∑ j ∈ J, P j (A s) := by
    intro s
    funext t
    rw [Finset.sum_apply]
    simp only [P]
    rw [Finset.sum_ite_eq J (d t), if_pos (Finset.mem_image_of_mem d (Finset.mem_univ t))]
  have hdet : A.det = ∑ r ∈ Fintype.piFinset (fun _ : σ => J),
      (Matrix.of fun s => P (r s) (A s)).det := by
    have h1 : A.det = (Matrix.detRowAlternating (n := σ) (R := k)).toMultilinearMap
        (fun s => ∑ j ∈ J, P j (A s)) := by
      rw [← funext hsum]
      rfl
    rw [h1, MultilinearMap.map_sum_finset]
    rfl
  obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hdet ▸ (Matrix.isUnit_iff_isUnit_det A).1 hA |>.ne_zero)
  let B : Matrix σ σ k := Matrix.of fun s => P (r s) (A s)
  have hB : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).2 (isUnit_iff_ne_zero.2 hr)
  have hr' := hr
  rw [Matrix.det_apply] at hr'
  obtain ⟨π, -, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr'
  have hprod : ∏ i, B (π i) i ≠ 0 := by
    intro h
    apply hπ
    rw [h, smul_zero]
  have hdπ : ∀ i, d i = r (π i) := by
    intro i
    have := (Finset.prod_ne_zero_iff.1 hprod) i (Finset.mem_univ i)
    simp only [B, P, Matrix.of_apply] at this
    by_contra h
    exact this (if_neg h)
  refine ⟨r, π.symm, ⟨fun s => scaling_weightedPart_mem_maximalIdeal _ _ (hY.mem_maximalIdeal s), ?_⟩, fun s => ?_⟩
  · have : (fun s => linearPart (weightedPart (fun s => (d s : ℝ)) (r s : ℝ) (Y s))) = B.row := by
      funext s t
      rw [scaling_linearPart_weightedPart]
      rfl
    rw [this]
    exact Matrix.linearIndependent_rows_iff_isUnit.2 hB
  · rw [hdπ, Equiv.apply_symm_apply]

theorem scaling_weightedPart_mem_standard [Finite σ] (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s) (a : ℝ)
    (g : MvPowerSeries σ k) : weightedPart w a g ∈ (Centre.standard w hw).ideal a := by
  classical
  rw [(Centre.standard (k := k) w hw).mem_ideal_iff (φ := AlgEquiv.refl) (fun _ => rfl)]
  intro b hb
  have hb' : (if exponentWeight w b = a then MvPowerSeries.coeff b g else 0) ≠ 0 := hb
  split_ifs at hb' with h
  · exact h.ge
  · exact absurd rfl hb'

theorem scaling_centre_equiv_comp (C C' : Centre σ k) (e : σ ≃ σ) (hY : C'.Y = C.Y ∘ e)
    (hw : C'.w = C.w ∘ e) : C'.Equiv C := by
  classical
  have hfm : ∀ b : σ →₀ ℕ, familyMonomial (C.Y ∘ e) b =
      familyMonomial C.Y (Finsupp.equivMapDomain e b) := by
    intro b
    unfold familyMonomial
    refine Fintype.prod_equiv e _ _ fun s => ?_
    simp [Finsupp.equivMapDomain_apply]
  have hew : ∀ b : σ →₀ ℕ, exponentWeight (C.w ∘ e) b =
      exponentWeight C.w (Finsupp.equivMapDomain e b) := by
    intro b
    unfold exponentWeight
    refine Fintype.sum_equiv e _ _ fun s => ?_
    simp [Finsupp.equivMapDomain_apply]
  have hcancel : ∀ b : σ →₀ ℕ, Finsupp.equivMapDomain e (Finsupp.equivMapDomain e.symm b) = b := by
    intro b
    ext s
    simp [Finsupp.equivMapDomain_apply]
  intro a
  rw [Centre.ideal, Centre.ideal, hY, hw]
  congr 1
  ext g
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨Finsupp.equivMapDomain e b, by rwa [← hew], (hfm b).symm⟩
  · rintro ⟨b, hb, rfl⟩
    refine ⟨Finsupp.equivMapDomain e.symm b, ?_, ?_⟩
    · rw [hew, hcancel]
      exact hb
    · rw [hfm, hcancel]

theorem scaling_weightedPart_nat (w : σ → ℝ) (d : σ → ℕ) (n : ℕ) (hn : 0 < n)
    (hd : ∀ s, (n : ℝ) * w s = d s) (a : ℝ) (g : MvPowerSeries σ k) :
    weightedPart (fun s => (d s : ℝ)) a g = weightedPart w (a / n) g := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hew : ∀ b : σ →₀ ℕ, exponentWeight (fun s => (d s : ℝ)) b = n * exponentWeight w b := by
    intro b
    simp only [exponentWeight, Finset.mul_sum, ← hd]
    exact Finset.sum_congr rfl fun s _ => by ring
  funext b
  show (if _ then _ else _) = (if _ then _ else _)
  rw [hew]
  refine if_congr ?_ rfl rfl
  rw [eq_div_iff hn'.ne']
  constructor <;> intro h <;> linarith

theorem scaling_ideal_closed [Finite σ] (I : Ideal (MvPowerSeries σ k)) :
    ∀ g, (∀ M : ℕ, ∃ h ∈ I.restrictScalars k, g - h ∈ seriesMaximalIdeal σ k ^ M) →
      g ∈ I.restrictScalars k := by
  intro g hg
  exact scaling_mem_ideal_of_approx I hg

theorem scaling_exists_homogeneous_centre [Infinite k] (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (d : σ → ℕ) (n : ℕ) (hn : 0 < n) (hd : ∀ s, (n : ℝ) * w s = d s) (v : Centre σ k)
    (hst : ∀ t : k, t ≠ 0 → ∀ (a : ℝ), ∀ g ∈ v.ideal a, weightedScale d t g ∈ v.ideal a) :
    ∃ (Z : σ → MvPowerSeries σ k) (hZ : IsParameters Z) (π : σ ≃ σ),
      (∀ s, Z s ∈ (Centre.standard (k := k) w hw).ideal (w (π s))) ∧
      (⟨Z, v.w, hZ, v.nonneg⟩ : Centre σ k).Equiv v ∧
      (⟨Z, w ∘ π, hZ, fun s => hw (π s)⟩ : Centre σ k).Equiv (Centre.standard w hw) := by
  classical
  obtain ⟨r, π, hZ, hπ⟩ := scaling_exists_homogeneous_parameters d v.isParameters
  set Z : σ → MvPowerSeries σ k := fun s => weightedPart (fun s => (d s : ℝ)) (r s : ℝ) (v.Y s)
    with hZdef
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hZstd : ∀ s, Z s ∈ (Centre.standard (k := k) w hw).ideal (w (π s)) := by
    intro s
    have : Z s = weightedPart w (w (π s)) (v.Y s) := by
      rw [hZdef]
      dsimp only
      rw [scaling_weightedPart_nat w d n hn hd, ← hπ s, ← hd (π s)]
      congr 1
      field_simp
    rw [this]
    exact scaling_weightedPart_mem_standard w hw _ _
  refine ⟨Z, hZ, π, hZstd, ?_, ?_⟩
  · refine Centre.equiv_of_mem_ideal v hZ fun s => ?_
    have hmem := scaling_weightedPart_mem d ((v.ideal (v.w s)).restrictScalars k)
      (scaling_ideal_closed _) (fun t ht g hg => hst t ht _ g hg) (v.Y_mem_ideal s) (r s)
    exact hmem
  · let Y' : σ → MvPowerSeries σ k := fun t => Z (π.symm t)
    have hY' : IsParameters Y' :=
      ⟨fun t => hZ.mem_maximalIdeal _, hZ.linearIndependent.comp _ π.symm.injective⟩
    have h1 : (⟨Y', w, hY', hw⟩ : Centre σ k).Equiv (Centre.standard w hw) := by
      refine Centre.equiv_of_mem_ideal (Centre.standard w hw) hY' fun t => ?_
      have := hZstd (π.symm t)
      rwa [Equiv.apply_symm_apply] at this
    refine (scaling_centre_equiv_comp ⟨Y', w, hY', hw⟩ ⟨Z, w ∘ π, hZ, fun s => hw (π s)⟩ π ?_
      rfl).trans h1
    funext s
    simp [Y']

theorem scaling_weightedPart_zero (w : σ → ℝ) (a : ℝ) :
    weightedPart w a (0 : MvPowerSeries σ k) = 0 := by
  funext b
  show (if _ then _ else _) = (0 : MvPowerSeries σ k) b
  split_ifs <;> rfl

theorem scaling_weightedPart_sum {α : Type*} (w : σ → ℝ) (a : ℝ) (s : Finset α)
    (f : α → MvPowerSeries σ k) :
    weightedPart w a (∑ x ∈ s, f x) = ∑ x ∈ s, weightedPart w a (f x) := by
  classical
  ext b
  rw [scaling_coeff_weightedPart, map_sum, map_sum]
  simp only [scaling_coeff_weightedPart]
  split_ifs <;> simp

theorem scaling_weightedPart_sub (w : σ → ℝ) (a : ℝ) (f g : MvPowerSeries σ k) :
    weightedPart w a (f - g) = weightedPart w a f - weightedPart w a g := by
  ext b
  simp only [scaling_coeff_weightedPart, map_sub]
  split_ifs <;> simp

def ScalingHomogeneous (w : σ → ℝ) (e : ℝ) (h : MvPowerSeries σ k) : Prop :=
  ∀ b, MvPowerSeries.coeff b h ≠ 0 → exponentWeight w b = e

theorem scalingHomogeneous_mul {w : σ → ℝ} {e e' : ℝ} {g h : MvPowerSeries σ k}
    (hg : ScalingHomogeneous w e g) (hh : ScalingHomogeneous w e' h) :
    ScalingHomogeneous w (e + e') (g * h) := by
  classical
  intro b hb
  rw [MvPowerSeries.coeff_mul] at hb
  obtain ⟨q, hq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, exponentWeight_add, hg _ (left_ne_zero_of_mul hne),
    hh _ (right_ne_zero_of_mul hne)]

theorem scalingHomogeneous_pow {w : σ → ℝ} {e : ℝ} {h : MvPowerSeries σ k}
    (hh : ScalingHomogeneous w e h) (j : ℕ) : ScalingHomogeneous w (j * e) (h ^ j) := by
  classical
  induction j with
  | zero =>
    intro b hb
    rw [pow_zero, MvPowerSeries.coeff_one] at hb
    split_ifs at hb with h0
    · simp [h0]
    · exact absurd rfl hb
  | succ j ih =>
    rw [pow_succ]
    have := scalingHomogeneous_mul ih hh
    push_cast
    convert this using 1
    ring

theorem scalingHomogeneous_natCast_mul {w : σ → ℝ} {e : ℝ} {h : MvPowerSeries σ k}
    (hh : ScalingHomogeneous w e h) (m : ℕ) : ScalingHomogeneous w e ((m : MvPowerSeries σ k) * h) := by
  intro b hb
  rw [← map_natCast (MvPowerSeries.C (σ := σ) (R := k)), MvPowerSeries.coeff_C_mul] at hb
  exact hh b (right_ne_zero_of_mul hb)

theorem scaling_weightedPart_mul_homogeneous {w : σ → ℝ} {e : ℝ} (a : ℝ) (g : MvPowerSeries σ k)
    {h : MvPowerSeries σ k} (hh : ScalingHomogeneous w e h) :
    weightedPart w a (g * h) = weightedPart w (a - e) g * h := by
  classical
  ext b
  rw [scaling_coeff_weightedPart, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  split_ifs with hb
  · refine Finset.sum_congr rfl fun q hq => ?_
    rw [scaling_coeff_weightedPart]
    by_cases hq2 : MvPowerSeries.coeff q.2 h = 0
    · simp [hq2]
    · have h2 := hh _ hq2
      have : exponentWeight w q.1 = a - e := by
        rw [← hb, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, exponentWeight_add, h2]
        ring
      rw [if_pos this]
  · symm
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [scaling_coeff_weightedPart]
    split_ifs with h1
    · by_cases hq2 : MvPowerSeries.coeff q.2 h = 0
      · simp [hq2]
      · exfalso
        apply hb
        rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, exponentWeight_add, h1, hh _ hq2]
        ring
    · simp

theorem scaling_initialSystem_coeff_le (F : MonicSystem (MvPowerSeries σ k) ι) (w : σ → ℝ)
    (i : ι) {m : ℕ} (hm : m ≤ F.deg) :
    ((F.initialSystem w).f i).coeff m =
      weightedPart w ((F.deg : ℝ) - m) ((F.f i).coeff m) := by
  classical
  rcases hm.lt_or_eq with hm | rfl
  · simp only [initialSystem, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [if_neg (by omega), zero_add,
      Finset.sum_eq_single (⟨m, hm⟩ : Fin F.deg)]
    · rw [if_pos rfl]
    · intro j _ hj
      rw [if_neg]
      intro h
      exact hj (Fin.ext h.symm)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have h1 : ((F.initialSystem w).f i).coeff F.deg = 1 := by
      have := ((F.initialSystem w).monic i).coeff_natDegree
      rwa [(F.initialSystem w).natDegree_eq i] at this
    have h2 : (F.f i).coeff F.deg = 1 := by
      have := (F.monic i).coeff_natDegree
      rwa [F.natDegree_eq i] at this
    rw [h1, h2, sub_self]
    ext b
    rw [scaling_coeff_weightedPart, MvPowerSeries.coeff_one]
    split_ifs with hb hb' <;> simp_all

theorem scaling_taylor_initialSystem_coeff (F : MonicSystem (MvPowerSeries σ k) ι) (w : σ → ℝ)
    {c : MvPowerSeries σ k} (hc : ScalingHomogeneous w 1 c) (i : ι) {l : ℕ}
    (hl : l ≤ F.deg) :
    (Polynomial.taylor c ((F.initialSystem w).f i)).coeff (F.deg - l) =
      weightedPart w (l : ℝ) ((Polynomial.taylor c (F.f i)).coeff (F.deg - l)) := by
  classical
  have hd1 : ((F.initialSystem w).f i).natDegree = F.deg := (F.initialSystem w).natDegree_eq i
  have hd2 : (F.f i).natDegree = F.deg := F.natDegree_eq i
  rw [Polynomial.taylor_coeff, Polynomial.taylor_coeff,
    Polynomial.eval_eq_sum_range' (n := F.deg + 1)
      (lt_of_le_of_lt (Polynomial.natDegree_hasseDeriv_le _ _) (by omega)),
    Polynomial.eval_eq_sum_range' (n := F.deg + 1)
      (lt_of_le_of_lt (Polynomial.natDegree_hasseDeriv_le _ _) (by omega)),
    scaling_weightedPart_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.hasseDeriv_coeff, Polynomial.hasseDeriv_coeff]
  by_cases hjl : j + (F.deg - l) ≤ F.deg
  · rw [scaling_initialSystem_coeff_le F w i hjl]
    have hh : ScalingHomogeneous w (j : ℝ) (((j + (F.deg - l)).choose (F.deg - l) : ℕ) *
        c ^ j : MvPowerSeries σ k) := by
      have := scalingHomogeneous_natCast_mul (scalingHomogeneous_pow hc j)
        ((j + (F.deg - l)).choose (F.deg - l))
      simpa using this
    have e1 : ((((j + (F.deg - l)).choose (F.deg - l) : ℕ) : MvPowerSeries σ k) *
        (F.f i).coeff (j + (F.deg - l)) * c ^ j) =
        (F.f i).coeff (j + (F.deg - l)) * ((((j + (F.deg - l)).choose (F.deg - l) : ℕ) :
          MvPowerSeries σ k) * c ^ j) := by ring
    rw [e1, scaling_weightedPart_mul_homogeneous _ _ hh]
    have e2 : (F.deg : ℝ) - ((j + (F.deg - l) : ℕ) : ℝ) = (l : ℝ) - j := by
      push_cast [Nat.cast_sub hl]
      ring
    rw [e2]
    ring
  · push Not at hjl
    have h1 : ((F.initialSystem w).f i).coeff (j + (F.deg - l)) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have h2 : (F.f i).coeff (j + (F.deg - l)) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h1, h2]
    simp [scaling_weightedPart_zero]

theorem scaling_exists_pow_ne [Infinite k] {j n : ℕ} (hjn : j ≠ n) :
    ∃ t : k, t ≠ 0 ∧ t ^ j ≠ t ^ n := by
  classical
  let P : Polynomial k := Polynomial.X ^ j - Polynomial.X ^ n
  have hP : P ≠ 0 := by
    intro h
    have := congrArg (fun q : Polynomial k => q.coeff j) h
    simp [P, Polynomial.coeff_X_pow, hjn] at this
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (insert (0 : k) P.roots.toFinset)
  rw [Finset.mem_insert, Multiset.mem_toFinset, not_or] at ht
  refine ⟨t, ht.1, fun h => ht.2 ?_⟩
  rw [Polynomial.mem_roots hP, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_pow, Polynomial.eval_X, h, sub_self]

theorem scaling_sub_weightedPart_mem [Infinite k] (d : σ → ℕ) (n : ℕ) (v : Centre σ k)
    (hst : ∀ t : k, t ≠ 0 → ∀ (a : ℝ), ∀ g ∈ v.ideal a, weightedScale d t g ∈ v.ideal a)
    {g : MvPowerSeries σ k} (hg : ∀ t : k, t ≠ 0 → weightedScale d t g - t ^ n • g ∈ v.ideal 1) :
    g - weightedPart (fun s => (d s : ℝ)) (n : ℝ) g ∈ v.ideal 1 := by
  classical
  have hj : ∀ j : ℕ, j ≠ n → weightedPart (fun s => (d s : ℝ)) (j : ℝ) g ∈ v.ideal 1 := by
    intro j hjn
    obtain ⟨t, ht0, htj⟩ := scaling_exists_pow_ne (k := k) hjn
    have hmem := scaling_weightedPart_mem d ((v.ideal 1).restrictScalars k)
      (scaling_ideal_closed _) (fun t ht g hg => hst t ht _ g hg) (hg t ht0) j
    have heq : weightedPart (fun s => (d s : ℝ)) (j : ℝ) (weightedScale d t g - t ^ n • g) =
        (t ^ j - t ^ n) • weightedPart (fun s => (d s : ℝ)) (j : ℝ) g := by
      ext b
      rw [MvPowerSeries.coeff_smul, scaling_coeff_weightedPart, scaling_coeff_weightedPart]
      split_ifs with hb
      · have hW : ∑ s, b s * d s = j := by
          have : ((∑ s, b s * d s : ℕ) : ℝ) = j := by
            rw [← hb]
            simp [exponentWeight]
          exact_mod_cast this
        rw [map_sub, MvPowerSeries.coeff_smul]
        show t ^ (∑ s, b s * d s) * _ - _ = _
        rw [hW]
        ring
      · simp
    have : (t ^ j - t ^ n)⁻¹ • ((t ^ j - t ^ n) • weightedPart (fun s => (d s : ℝ)) (j : ℝ) g) ∈
        (v.ideal 1).restrictScalars k := by
      rw [← heq]
      exact Submodule.smul_mem _ _ hmem
    rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 htj), one_smul] at this
  refine scaling_mem_ideal_of_approx _ fun M => ?_
  set D : ℕ := n + 1 + M * ∑ s, d s
  refine ⟨∑ j ∈ (Finset.range D).erase n, weightedPart (fun s => (d s : ℝ)) (j : ℝ) g,
    Ideal.sum_mem _ fun j hj' => hj j (Finset.ne_of_mem_erase hj'), ?_⟩
  have hsplit := Finset.add_sum_erase (Finset.range D)
    (fun j : ℕ => weightedPart (fun s => (d s : ℝ)) (j : ℝ) g)
    (Finset.mem_range.2 (by omega : n < D))
  have := scaling_sub_sum_weightedPart_mem d g M D (by omega)
  rw [← hsplit] at this
  convert this using 1
  ring

theorem scaling_initialSystem_coeff (F : MonicSystem (MvPowerSeries σ k) ι) (w : σ → ℝ) (i : ι) {l : ℕ} (hl1 : 1 ≤ l)
    (hl : l ≤ F.deg) :
    ((F.initialSystem w).f i).coeff (F.deg - l) =
      weightedPart w (l : ℝ) ((F.f i).coeff (F.deg - l)) := by
  classical
  simp only [initialSystem, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [if_neg (by omega), zero_add,
    Finset.sum_eq_single (⟨F.deg - l, by omega⟩ : Fin F.deg)]
  · rw [if_pos rfl]
    congr 1
    push_cast [Nat.cast_sub hl]
    ring
  · intro m _ hm
    rw [if_neg]
    intro h
    exact hm (Fin.ext h.symm)
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem scaling_initialSystem_admissible_zero (F : MonicSystem (MvPowerSeries σ k) ι) (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hw1 : ∀ s, w s ≤ 1) : (F.initialSystem w).Admissible 0 (Centre.standard w hw) := by
  refine ⟨hw1, fun i l hl1 hl => ?_⟩
  simp only [Pi.zero_apply, Polynomial.taylor_zero]
  rw [show (F.initialSystem w).deg = F.deg from rfl] at hl ⊢
  rw [scaling_initialSystem_coeff F w i hl1 hl]
  exact scaling_weightedPart_mem_standard w hw _ _

theorem scaling_monicSystem_ext {V : Type*} [CommRing V] {F G : MonicSystem V ι}
    (hd : F.deg = G.deg) (hf : F.f = G.f) : F = G := by
  cases F
  cases G
  simp only at hd hf
  subst hd hf
  rfl

theorem scaling_inv_map_ringEquiv_le {σ' : Type*} [Fintype σ'] {N' : ℕ} (g : Gauge N')
    (F : MonicSystem (MvPowerSeries σ k) ι) (α : MvPowerSeries σ k ≃+* MvPowerSeries σ' k)
    (e : σ ≃ σ') : (F.map α.toRingHom).inv g ≤ F.inv g := by
  refine le_iInf₂ fun c v => le_iInf fun h => ?_
  obtain ⟨v', -, hw', -, hadm'⟩ := transport_admissible_ringEquiv F α e h
  refine (inv_le _ g hadm').trans ?_
  rw [hw']
  exact le_of_eq (congrArg ENNReal.ofReal (g.psi_comp_equiv e.symm v.w))

theorem scaling_inv_map_ringEquiv {σ' : Type*} [Fintype σ'] {N' : ℕ} (g : Gauge N')
    (F : MonicSystem (MvPowerSeries σ k) ι) (α : MvPowerSeries σ k ≃+* MvPowerSeries σ' k)
    (e : σ ≃ σ') : (F.map α.toRingHom).inv g = F.inv g := by
  refine le_antisymm (scaling_inv_map_ringEquiv_le g F α e) ?_
  have h := scaling_inv_map_ringEquiv_le g (F.map α.toRingHom) α.symm e.symm
  rwa [map_map, RingEquiv.symm_toRingHom_comp_toRingHom, map_id] at h

theorem scaling_coeff_rename {τ : Type*} (e : σ ≃ τ) (g : MvPowerSeries σ k) (x : τ →₀ ℕ) :
    MvPowerSeries.coeff x (MvPowerSeries.renameEquiv k e g) =
      MvPowerSeries.coeff (Finsupp.equivMapDomain e.symm x) g := by
  have hx : x = Finsupp.embDomain e.toEmbedding (Finsupp.equivMapDomain e.symm x) := by
    ext t
    obtain ⟨s, rfl⟩ := e.surjective t
    rw [show e s = e.toEmbedding s from rfl, Finsupp.embDomain_apply]
    simp [Finsupp.equivMapDomain_apply]
  conv_lhs => rw [hx]
  exact MvPowerSeries.coeff_embDomain_rename e.toEmbedding g _

theorem scaling_exponentWeight_equivMapDomain {τ : Type*} [Fintype τ] (e : σ ≃ τ) (w : σ → ℝ)
    (x : τ →₀ ℕ) :
    exponentWeight w (Finsupp.equivMapDomain e.symm x) = exponentWeight (w ∘ e.symm) x := by
  unfold exponentWeight
  refine Fintype.sum_equiv e _ _ fun s => ?_
  simp [Finsupp.equivMapDomain_apply]

theorem scaling_rename_weightedPart {τ : Type*} [Fintype τ] (e : σ ≃ τ) (w : σ → ℝ) (a : ℝ)
    (g : MvPowerSeries σ k) :
    MvPowerSeries.renameEquiv k e (weightedPart w a g) =
      weightedPart (w ∘ e.symm) a (MvPowerSeries.renameEquiv k e g) := by
  ext x
  rw [scaling_coeff_rename, scaling_coeff_weightedPart, scaling_coeff_weightedPart,
    scaling_coeff_rename, scaling_exponentWeight_equivMapDomain]

theorem scaling_initialSystem_map_rename {τ : Type*} [Fintype τ] (F : MonicSystem (MvPowerSeries σ k) ι)
    (e : σ ≃ τ) (w : σ → ℝ) :
    (F.initialSystem w).map (MvPowerSeries.renameEquiv k e).toRingEquiv.toRingHom =
      (F.map (MvPowerSeries.renameEquiv k e).toRingEquiv.toRingHom).initialSystem (w ∘ e.symm) := by
  refine scaling_monicSystem_ext rfl ?_
  funext i
  show Polynomial.map _ (Polynomial.X ^ F.deg + ∑ m : Fin F.deg, _) =
    Polynomial.X ^ F.deg + ∑ m : Fin F.deg, _
  rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_f,
    Polynomial.coeff_map]
  congr 2
  exact scaling_rename_weightedPart e w _ _

theorem scaling_exists_common_denom (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hrat : ∀ s, ∃ q : ℚ, w s = q) :
    ∃ (N : ℕ) (d : σ → ℕ), 0 < N ∧ ∀ s, (N : ℝ) * w s = d s := by
  classical
  choose q hq using hrat
  refine ⟨∏ s, (q s).den, fun s => ((q s).num * ((∏ t, (q t).den : ℕ) / (q s).den : ℕ)).toNat,
    Finset.prod_pos fun s _ => (q s).den_pos, fun s => ?_⟩
  have hdvd : (q s).den ∣ ∏ t, (q t).den := Finset.dvd_prod_of_mem _ (Finset.mem_univ s)
  have hnum : 0 ≤ (q s).num := by
    have : (0 : ℝ) ≤ (q s : ℝ) := hq s ▸ hw s
    exact Rat.num_nonneg.2 (by exact_mod_cast this)
  have hpos : 0 ≤ (q s).num * ((∏ t, (q t).den : ℕ) / (q s).den : ℕ) :=
    mul_nonneg hnum (Nat.cast_nonneg _)
  rw [show (((q s).num * ((∏ t, (q t).den : ℕ) / (q s).den : ℕ)).toNat : ℝ) =
      (((q s).num * ((∏ t, (q t).den : ℕ) / (q s).den : ℕ) : ℤ) : ℝ) by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hpos]]
  set M : ℕ := (∏ t, (q t).den : ℕ) / (q s).den with hMdef
  have hM : ((∏ t, (q t).den : ℕ) : ℝ) = (M : ℝ) * (q s).den := by
    exact_mod_cast (Nat.div_mul_cancel hdvd).symm
  have hqs : ((q s : ℚ) : ℝ) = ((q s).num : ℝ) / (q s).den := Rat.cast_def (q s)
  have hden : ((q s).den : ℝ) ≠ 0 := by exact_mod_cast (q s).den_ne_zero
  rw [hq s, hqs, hM, Int.cast_mul, Int.cast_natCast]
  field_simp

theorem scaling_centre_eq {σ' : Type*} [Fintype σ'] {C C' : Centre σ' k} (hY : C.Y = C'.Y)
    (hw : C.w = C'.w) : C = C' := by
  cases C
  cases C'
  simp only at hY hw
  subst hY hw
  rfl

theorem scaling_weightedPart_idem (w : σ → ℝ) (a : ℝ) (g : MvPowerSeries σ k) :
    weightedPart w a (weightedPart w a g) = weightedPart w a g := by
  ext b
  simp only [scaling_coeff_weightedPart]
  split_ifs <;> rfl

theorem scaling_initialSystem_idem (F : MonicSystem (MvPowerSeries σ k) ι) (w : σ → ℝ) :
    (F.initialSystem w).initialSystem w = F.initialSystem w := by
  refine scaling_monicSystem_ext rfl (funext fun i => ?_)
  show Polynomial.X ^ F.deg + ∑ m : Fin F.deg, Polynomial.C (weightedPart w ((F.deg : ℝ) - (m : ℕ))
      (((F.initialSystem w).f i).coeff m)) * Polynomial.X ^ (m : ℕ) =
    Polynomial.X ^ F.deg + ∑ m : Fin F.deg, Polynomial.C (weightedPart w ((F.deg : ℝ) - (m : ℕ))
      ((F.f i).coeff m)) * Polynomial.X ^ (m : ℕ)
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [scaling_initialSystem_coeff_le F w i m.2.le, scaling_weightedPart_idem]

theorem scaling_admissible_rename {n : ℕ} (F : MonicSystem (MvPowerSeries σ k) ι) (e : σ ≃ Fin n)
    (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s) (hadm : F.Admissible 0 (Centre.standard w hw)) :
    (F.map (MvPowerSeries.renameEquiv k e).toRingEquiv.toRingHom).Admissible 0
      (Centre.standard (w ∘ e.symm) fun s => hw _) := by
  obtain ⟨v', hY, hw', -, hadm'⟩ :=
    transport_admissible_ringEquiv F (MvPowerSeries.renameEquiv k e).toRingEquiv e hadm
  have hv' : v' = Centre.standard (w ∘ e.symm) fun s => hw _ := by
    refine scaling_centre_eq ?_ hw'
    rw [hY]
    funext s
    show MvPowerSeries.rename e (MvPowerSeries.X (e.symm s)) = MvPowerSeries.X s
    rw [MvPowerSeries.rename_X, Equiv.apply_symm_apply]
  rw [hv'] at hadm'
  convert hadm' using 1
  funext i
  simp

variable (F : MonicSystem (MvPowerSeries σ k) ι)

theorem scaling_inv_initialSystem_le_fin {n : ℕ} {k : Type*} [Field k] [CharP k p]
    (F : MonicSystem (MvPowerSeries (Fin n) k) ι) [NeZero N] [Finite ι] (hk : IsSaturatedField k)
    (g : Gauge N) (hg : g.Good p) (hn : n ≤ N) (w : Fin n → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hrat : ∀ s, ∃ q : ℚ, w s = q) (hadm : F.Admissible 0 (Centre.standard w hw)) :
    (F.initialSystem w).inv g ≤ F.inv g := by
  have := hk.isSepClosed
  obtain ⟨M, d, hM, hd⟩ := scaling_exists_common_denom w hw hrat
  refine le_iInf₂ fun c v => le_iInf fun h => ?_
  have hred := scaling_lift_red (p := p) F (scalingCentre d v) w hw d M hM hd hadm
  have hadmG := scaling_transport_admissible (p := p) F w hw d M hM hd hadm h
  rcases reduction_alternative g hg hn (scalingSetting p k (scalingCentre d v)) (scalingLift F d M)
      hred.2 _ hadmG with hI | ⟨Xc, -, -, -, ĉ, -, -, ⟨V, -, hVw, hVadm⟩, -⟩
  · rw [hred.1] at hI
    exact hI.le
  · rw [hred.1] at hVadm
    have := inv_le _ g hVadm
    rw [hVw] at this
    exact this

theorem scaling_inv_initialSystem_le [NeZero N] [Finite ι] (hk : IsSaturatedField k)
    (g : Gauge N) (hg : g.Good p) (hσ : Fintype.card σ ≤ N) (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hrat : ∀ s, ∃ q : ℚ, w s = q) (hadm : F.Admissible 0 (Centre.standard w hw)) :
    (F.initialSystem w).inv g ≤ F.inv g := by
  set e := Fintype.equivFin σ
  rw [← scaling_inv_map_ringEquiv g (F.initialSystem w) (MvPowerSeries.renameEquiv k e).toRingEquiv e,
    ← scaling_inv_map_ringEquiv g F (MvPowerSeries.renameEquiv k e).toRingEquiv e,
    scaling_initialSystem_map_rename]
  exact scaling_inv_initialSystem_le_fin _ hk g hg hσ (w ∘ e.symm) (fun s => hw _)
    (fun s => hrat _) (scaling_admissible_rename F e w hw hadm)

theorem scaling_psi_le_of_isScalingStable [NeZero N] [Finite ι] (hk : IsSaturatedField k)
    (g : Gauge N) (hg : g.Good p) (hσ : Fintype.card σ ≤ N) (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hopt : F.IsOptimal g 0 (Centre.standard w hw)) (d : σ → ℕ) (n : ℕ) (hn : 0 < n)
    (hd : ∀ s, (n : ℝ) * w s = d s) {c : ι → MvPowerSeries σ k} {v : Centre σ k}
    (hst : IsScalingStable d n c v) (hadm : (F.initialSystem w).Admissible c v) :
    g.psi w ≤ g.psi v.w ∧
      (g.psi v.w = g.psi w → PairEquiv c v 0 (Centre.standard w hw)) := by
  classical
  have := hk.isSepClosed
  have : Infinite k := scaling_infinite_of_isSepClosed
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hst1 : ∀ t : k, t ≠ 0 → ∀ (a : ℝ), ∀ g ∈ v.ideal a, weightedScale d t g ∈ v.ideal a :=
    fun t ht => (hst t ht).1
  obtain ⟨Z, hZ, π, -, hZv, hZw⟩ := scaling_exists_homogeneous_centre w hw d n hn hd v hst1
  set u : σ → ℝ := w ∘ π with hu
  have hu0 : ∀ s, 0 ≤ u s := fun s => hw (π s)
  have hu1 : ∀ s, u s ≤ 1 := fun s => hopt.1.1 (π s)
  have hv1 : ∀ s, v.w s ≤ 1 := hadm.1

  set c' : ι → MvPowerSeries σ k := fun i => weightedPart (fun s => (d s : ℝ)) (n : ℝ) (c i)
    with hc'
  have hcc' : ∀ i, c i - c' i ∈ v.ideal 1 := fun i =>
    scaling_sub_weightedPart_mem d n v hst1 (fun t ht => (hst t ht).2 i)
  have hc'w : ∀ i, c' i = weightedPart w 1 (c i) := fun i => by
    show weightedPart _ _ (c i) = _
    rw [scaling_weightedPart_nat w d n hn hd, div_self hn'.ne']
  have hc'hom : ∀ i, ScalingHomogeneous w 1 (c' i) := by
    intro i b hb
    rw [hc'w, scaling_coeff_weightedPart] at hb
    split_ifs at hb with h
    · exact h
    · exact absurd rfl hb
  have hc'std : ∀ i, c' i ∈ (Centre.standard (k := k) w hw).ideal 1 := fun i => by
    rw [hc'w]
    exact scaling_weightedPart_mem_standard w hw 1 _
  have hadmF : (F.initialSystem w).Admissible c' v :=
    admissible_of_sub_mem _ hadm fun i => by
      rw [← neg_sub]
      exact (v.ideal 1).neg_mem (hcc' i)
  have hadmf : F.Admissible c' (Centre.standard w hw) :=
    admissible_of_sub_mem F hopt.1 fun i => by
      simpa using hc'std i

  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable Z).1 hZ
  have memφ : ∀ (w' : σ → ℝ) (hw' : ∀ s, 0 ≤ w' s) (a : ℝ) (x : MvPowerSeries σ k),
      x ∈ (⟨Z, w', hZ, hw'⟩ : Centre σ k).ideal a ↔
        ∀ b, MvPowerSeries.coeff b (φ x) ≠ 0 → a ≤ exponentWeight w' b :=
    fun w' hw' a x => Centre.mem_ideal_iff (C := ⟨Z, w', hZ, hw'⟩) (φ := φ) hφ a x
  set A : ι → ℕ → MvPowerSeries σ k := fun i l => (Polynomial.taylor (c' i) (F.f i)).coeff (F.deg - l)
    with hA
  have hAstd : ∀ i (l : ℕ), 1 ≤ l → l ≤ F.deg → A i l ∈ (Centre.standard (k := k) w hw).ideal l :=
    fun i l hl1 hl => hadmf.2 i l hl1 hl
  have hK1 : ∀ i (l : ℕ), 1 ≤ l → l ≤ F.deg → ∀ b, MvPowerSeries.coeff b (φ (A i l)) ≠ 0 →
      (l : ℝ) ≤ exponentWeight u b := by
    intro i l hl1 hl
    have := hAstd i l hl1 hl
    rw [← hZw l] at this
    exact (memφ u hu0 l _).1 this
  have hK2 : ∀ i (l : ℕ), 1 ≤ l → l ≤ F.deg → ∀ b, MvPowerSeries.coeff b (φ (A i l)) ≠ 0 →
      exponentWeight u b < l + 1 / n → (l : ℝ) ≤ exponentWeight v.w b := by
    intro i l hl1 hl b hb hlt
    set AF := weightedPart w (l : ℝ) (A i l) with hAF
    have hAFv : AF ∈ v.ideal l := by
      have := hadmF.2 i l hl1 hl
      rw [show (F.initialSystem w).deg = F.deg from rfl,
        scaling_taylor_initialSystem_coeff F w (hc'hom i) i hl] at this
      exact this
    rw [← hZv l] at hAFv
    have hΔ : A i l - AF ∈ (Centre.standard (k := k) w hw).ideal ((l : ℝ) + 1 / n) := by
      rw [(Centre.standard (k := k) w hw).mem_ideal_iff (φ := AlgEquiv.refl) (fun _ => rfl)]
      intro β hβ
      have hβ' : MvPowerSeries.coeff β (A i l) - (if exponentWeight w β = l then
          MvPowerSeries.coeff β (A i l) else 0) ≠ 0 := by
        simpa [hAF, scaling_coeff_weightedPart] using hβ
      split_ifs at hβ' with hβl
      · exact absurd (sub_self _) hβ'
      · rw [sub_zero] at hβ'
        have hge : (l : ℝ) ≤ exponentWeight w β :=
          ((Centre.standard (k := k) w hw).mem_ideal_iff (φ := AlgEquiv.refl) (fun _ => rfl) _ _).1
            (hAstd i l hl1 hl) β hβ'
        have hW : exponentWeight w β * n = ((∑ s, β s * d s : ℕ) : ℝ) := by
          simp only [exponentWeight, Finset.sum_mul, Nat.cast_sum, Nat.cast_mul, ← hd]
          exact Finset.sum_congr rfl fun s _ => by ring
        have h1 : ((l * n : ℕ) : ℝ) ≤ ((∑ s, β s * d s : ℕ) : ℝ) := by
          rw [← hW]
          push_cast
          nlinarith
        have h2 : ((∑ s, β s * d s : ℕ) : ℝ) ≠ ((l * n : ℕ) : ℝ) := by
          rw [← hW]
          push_cast
          intro h
          apply hβl
          have := mul_right_cancel₀ hn'.ne' h
          exact this
        have h3 : l * n + 1 ≤ ∑ s, β s * d s := by
          have h1' : l * n ≤ ∑ s, β s * d s := by exact_mod_cast h1
          have h2' : ∑ s, β s * d s ≠ l * n := fun h => h2 (by rw [h])
          omega
        have h4 : ((l * n + 1 : ℕ) : ℝ) ≤ exponentWeight w β * n := by
          rw [hW]
          exact_mod_cast h3
        push_cast at h4
        show (l : ℝ) + 1 / n ≤ exponentWeight w β
        have e : (l : ℝ) + 1 / n = ((l : ℝ) * n + 1) / n := by field_simp
        rw [e, div_le_iff₀ hn']
        linarith
    rw [← hZw _] at hΔ
    have hΔ0 : MvPowerSeries.coeff b (φ (A i l - AF)) = 0 := by
      by_contra h
      exact absurd ((memφ u hu0 _ _).1 hΔ b h) (not_le.2 hlt)
    have hAF0 : MvPowerSeries.coeff b (φ AF) ≠ 0 := by
      rw [map_sub, map_sub, sub_eq_zero] at hΔ0
      rwa [← hΔ0]
    exact (memφ v.w v.nonneg l AF).1 hAFv b hAF0

  set t : ℝ := 1 / ((n : ℝ) * F.deg + 1) with ht
  have hdeg0 : (0 : ℝ) ≤ F.deg := Nat.cast_nonneg _
  have hden : (0 : ℝ) < (n : ℝ) * F.deg + 1 := by positivity
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one hden]
    nlinarith
  set wt : σ → ℝ := fun s => (1 - t) * u s + t * v.w s with hwt
  have hwt0 : ∀ s, 0 ≤ wt s := fun s => by
    have := hu0 s; have := v.nonneg s
    simp only [hwt]; nlinarith
  have hwt1 : ∀ s, wt s ≤ 1 := fun s => by
    have := hu1 s; have := hv1 s
    simp only [hwt]; nlinarith
  have hewt : ∀ b, exponentWeight wt b = (1 - t) * exponentWeight u b + t * exponentWeight v.w b := by
    intro b
    simp only [exponentWeight, hwt, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hew0 : ∀ (w' : σ → ℝ), (∀ s, 0 ≤ w' s) → ∀ b, 0 ≤ exponentWeight w' b := fun w' hw' b =>
    Finset.sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (hw' s)
  have hKt : ∀ i (l : ℕ), 1 ≤ l → l ≤ F.deg → ∀ b, MvPowerSeries.coeff b (φ (A i l)) ≠ 0 →
      (l : ℝ) ≤ exponentWeight wt b := by
    intro i l hl1 hl b hb
    rw [hewt]
    have h1 := hK1 i l hl1 hl b hb
    by_cases hlt : exponentWeight u b < l + 1 / n
    · have h2 := hK2 i l hl1 hl b hb hlt
      nlinarith
    · push Not at hlt
      have h0 := hew0 v.w v.nonneg b
      have hl' : (l : ℝ) ≤ F.deg := by exact_mod_cast hl
      have key : t * ((l : ℝ) + 1 / n) ≤ 1 / n := by
        rw [ht, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hden hn']
        have : (l : ℝ) + 1 / n = ((l : ℝ) * n + 1) / n := by field_simp
        rw [this, div_mul_cancel₀ _ hn'.ne']
        nlinarith
      have : (l : ℝ) ≤ (1 - t) * ((l : ℝ) + 1 / n) := by nlinarith
      nlinarith

  have hadm' : ∀ (w' : σ → ℝ) (hw'0 : ∀ s, 0 ≤ w' s), (∀ s, w' s ≤ 1) →
      (∀ i (l : ℕ), 1 ≤ l → l ≤ F.deg → ∀ b, MvPowerSeries.coeff b (φ (A i l)) ≠ 0 →
        (l : ℝ) ≤ exponentWeight w' b) →
      g.psi w ≤ g.psi w' := by
    intro w' hw'0 hw'1 hcoef
    have hadmw : F.Admissible c' ⟨Z, w', hZ, hw'0⟩ :=
      ⟨hw'1, fun i l hl1 hl => (memφ w' hw'0 l _).2 (hcoef i l hl1 hl)⟩
    have h := F.inv_le g hadmw
    rw [← hopt.2] at h
    exact (ENNReal.ofReal_le_ofReal_iff (g.psi_nonneg hw'0)).1 h
  have hψu : g.psi u = g.psi w := g.psi_comp_equiv π w
  have hψt : g.psi w ≤ g.psi wt := hadm' wt hwt0 hwt1 hKt
  have hconv : g.psi wt ≤ (1 - t) * g.psi u + t * g.psi v.w := by
    have := (g.psi_convexOn (σ := σ)).2 (Set.mem_univ u) (Set.mem_univ v.w)
      (by linarith : (0 : ℝ) ≤ 1 - t) ht0.le (by ring)
    have e : (1 - t) • u + t • v.w = wt := by
      funext s
      simp [hwt, smul_eq_mul]
    rw [e] at this
    simpa [smul_eq_mul] using this
  have hle : g.psi w ≤ g.psi v.w := by
    rw [hψu] at hconv
    nlinarith
  refine ⟨hle, fun heq => ?_⟩

  let EE : Set ((σ →₀ ℕ) × ℕ) := {x | ∃ i, ∃ l : ℕ, 1 ≤ l ∧ l ≤ F.deg ∧ x.2 = l ∧
    MvPowerSeries.coeff x.1 (φ (A i l)) ≠ 0}
  have hmemP : ∀ w', (∀ s, 0 ≤ w' s) → (∀ s, w' s ≤ 1) →
      (∀ i (l : ℕ), 1 ≤ l → l ≤ F.deg → ∀ b, MvPowerSeries.coeff b (φ (A i l)) ≠ 0 →
        (l : ℝ) ≤ exponentWeight w' b) → w' ∈ gaugePolytope EE := by
    intro w' h0 h1 hc
    refine ⟨fun s => ⟨h0 s, h1 s⟩, ?_⟩
    rintro x ⟨i, l, hl1, hl, hx2, hx⟩
    rw [hx2]
    exact hc i l hl1 hl x.1 hx
  have hPmin : ∀ w' ∈ gaugePolytope EE, g.psi w ≤ g.psi w' := by
    intro w' hw'
    refine hadm' w' (fun s => (hw'.1 s).1) (fun s => (hw'.1 s).2) ?_
    intro i l hl1 hl b hb
    exact hw'.2 (b, l) ⟨i, l, hl1, hl, rfl, hb⟩
  have huP : u ∈ gaugePolytope EE := hmemP u hu0 hu1 hK1
  have hwtP : wt ∈ gaugePolytope EE := hmemP wt hwt0 hwt1 hKt
  have hψwt : g.psi wt = g.psi w := by
    rw [hψu, heq] at hconv
    linarith
  obtain ⟨w0, -, huniq⟩ := g.existsUnique_isMinOn_gaugePolytope hσ
    ⟨F.deg, by
      rintro x ⟨i, l, hl1, hl, hx2, hx⟩
      rw [hx2]
      exact hl⟩ ⟨u, huP⟩
  have hu_eq : u = w0 := huniq u ⟨huP, fun w' hw' => hψu ▸ hPmin w' hw'⟩
  have hwt_eq : wt = w0 := huniq wt ⟨hwtP, fun w' hw' => hψwt ▸ hPmin w' hw'⟩
  have hvw : ∀ s, v.w s = u s := by
    intro s
    have := congrFun (hwt_eq.trans hu_eq.symm) s
    simp only [hwt] at this
    have h' : t * (v.w s - u s) = 0 := by linarith
    rcases mul_eq_zero.1 h' with h | h
    · exact absurd h ht0.ne'
    · linarith
  have hCeq : (⟨Z, v.w, hZ, v.nonneg⟩ : Centre σ k).Equiv ⟨Z, u, hZ, hu0⟩ := fun a =>
    le_antisymm
      (Centre.ideal_mono_of_le ⟨Z, v.w, hZ, v.nonneg⟩ ⟨Z, u, hZ, hu0⟩ rfl (fun s => (hvw s).le) a)
      (Centre.ideal_mono_of_le ⟨Z, u, hZ, hu0⟩ ⟨Z, v.w, hZ, v.nonneg⟩ rfl (fun s => (hvw s).ge) a)
  have hvstd : v.Equiv (Centre.standard w hw) := (hZv.symm.trans hCeq).trans hZw
  refine ⟨hvstd, fun i => ?_⟩
  rw [Pi.zero_apply, sub_zero, ← sub_add_cancel (c i) (c' i)]
  refine (v.ideal 1).add_mem (hcc' i) ?_
  rw [hvstd 1]
  exact hc'std i

theorem scaling_inv_initialSystem_eq_fin {n : ℕ} {k : Type*} [Field k] [CharP k p]
    (F : MonicSystem (MvPowerSeries (Fin n) k) ι) [NeZero N] [Finite ι] (hk : IsSaturatedField k)
    (g : Gauge N) (hg : g.Good p) (hn : Fintype.card (Fin n) ≤ N) (w : Fin n → ℝ)
    (hw : ∀ s, 0 ≤ w s) (hopt : F.IsOptimal g 0 (Centre.standard w hw)) :
    (F.initialSystem w).inv g = F.inv g := by
  have := hk.isSepClosed
  have hn' : n ≤ N := by simpa using hn
  have hrat : ∀ s, ∃ q : ℚ, w s = q := fun s => attain_weights_rational F g hn hopt s
  refine le_antisymm (scaling_inv_initialSystem_le_fin F hk g hg hn' w hw hrat hopt.1) ?_
  by_cases htop : (F.initialSystem w).inv g = ⊤
  · rw [htop]
    exact le_top
  obtain ⟨c1, v1, hopt1⟩ := attain_exists_isOptimal (F.initialSystem w) hk g hn htop
  set Fs := F.initialSystem w with hFs
  have h0s : Fs.Admissible 0 (Centre.standard w hw) :=
    scaling_initialSystem_admissible_zero F w hw hopt.1.1
  obtain ⟨M, d, hM, hd⟩ := scaling_exists_common_denom w hw hrat
  have hred := scaling_lift_red (p := p) Fs (scalingCentre d v1) w hw d M hM hd h0s
  rw [hFs, scaling_initialSystem_idem] at hred
  have hadmG := scaling_transport_admissible (p := p) Fs w hw d M hM hd h0s hopt1.1
  rcases reduction_alternative g hg hn' (scalingSetting p k (scalingCentre d v1)) (scalingLift Fs d M)
      hred.2 _ hadmG with hI | ⟨Xc, hX, hev, ⟨C', hY, hCw, hE⟩, ĉ, -, hĉ, ⟨V, hVY, hVw, hVadm⟩, -⟩
  · rw [hred.1] at hI
    exact absurd hI (by rw [← hopt1.2]; exact lt_irrefl _)
  · rw [hred.1] at hVadm
    have hstab := scaling_limit_stable (p := p) d M v1 c1 Xc hX hev C' hY hCw hE ĉ hĉ V hVY hVw
    have hst : IsScalingStable d M (fun i => (scalingSetting p k (scalingCentre d v1)).red (ĉ i)) V :=
      fun t ht => hstab t ht
    have hU1 := scaling_psi_le_of_isScalingStable F hk g hg hn w hw hopt d M hM hd hst hVadm
    rw [← hopt.2, ← hopt1.2]
    refine ENNReal.ofReal_le_ofReal ?_
    have : V.w = v1.w := hVw
    rw [← this]
    exact hU1.1

theorem scaling_inv_initialSystem_eq [NeZero N] [Finite ι] (hk : IsSaturatedField k)
    (g : Gauge N) (hg : g.Good p) (hσ : Fintype.card σ ≤ N) (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hopt : F.IsOptimal g 0 (Centre.standard w hw)) :
    (F.initialSystem w).inv g = F.inv g := by
  set e := Fintype.equivFin σ
  rw [← scaling_inv_map_ringEquiv g (F.initialSystem w) (MvPowerSeries.renameEquiv k e).toRingEquiv e,
    ← scaling_inv_map_ringEquiv g F (MvPowerSeries.renameEquiv k e).toRingEquiv e,
    scaling_initialSystem_map_rename]
  refine scaling_inv_initialSystem_eq_fin _ hk g hg (by simpa using hσ) (w ∘ e.symm) (fun s => hw _)
    ⟨scaling_admissible_rename F e w hw hopt.1, ?_⟩
  rw [scaling_inv_map_ringEquiv g F (MvPowerSeries.renameEquiv k e).toRingEquiv e, ← hopt.2]
  exact congrArg ENNReal.ofReal (g.psi_comp_equiv e.symm w)

theorem scaling_exists_min_degree (d : σ → ℕ) {g : MvPowerSeries σ k} (hg : g ≠ 0) :
    ∃ (j : ℕ) (b₀ : σ →₀ ℕ), MvPowerSeries.coeff b₀ g ≠ 0 ∧ ∑ s, b₀ s * d s = j ∧
      ∀ b, MvPowerSeries.coeff b g ≠ 0 → j ≤ ∑ s, b s * d s := by
  classical
  have hex : ∃ j, ∃ b, MvPowerSeries.coeff b g ≠ 0 ∧ ∑ s, b s * d s = j := by
    by_contra h
    push Not at h
    exact hg (MvPowerSeries.ext fun b => by
      by_contra hb
      exact h _ b hb rfl)
  obtain ⟨b₀, hb₀, hj⟩ := Nat.find_spec hex
  exact ⟨Nat.find hex, b₀, hb₀, hj, fun b hb => Nat.find_min' hex ⟨b, hb, rfl⟩⟩

theorem scaling_exponentWeight_eq_div (w : σ → ℝ) (d : σ → ℕ) (N : ℕ) (hN : 0 < N)
    (hd : ∀ s, (N : ℝ) * w s = d s) (b : σ →₀ ℕ) :
    exponentWeight w b = ((∑ s, b s * d s : ℕ) : ℝ) / N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [eq_div_iff hN'.ne']
  simp only [exponentWeight, Finset.sum_mul, Nat.cast_sum, Nat.cast_mul, ← hd]
  exact Finset.sum_congr rfl fun s _ => by ring

theorem scaling_optimal_le_standard_fin {n : ℕ} {k : Type*} [Field k] [CharP k p]
    (F : MonicSystem (MvPowerSeries (Fin n) k) ι) [NeZero N] [Finite ι] (hk : IsSaturatedField k)
    (g : Gauge N) (hg : g.Good p) (hn : Fintype.card (Fin n) ≤ N) (w : Fin n → ℝ)
    (hw : ∀ s, 0 ≤ w s) (hopt : F.IsOptimal g 0 (Centre.standard w hw))
    {c' : ι → MvPowerSeries (Fin n) k} {v' : Centre (Fin n) k} (h' : F.IsOptimal g c' v') :
    (∀ a, v'.ideal a ≤ (Centre.standard w hw).ideal a) ∧
      ∀ i, c' i ∈ (Centre.standard w hw).ideal 1 := by
  classical
  have := hk.isSepClosed
  have hn' : n ≤ N := by simpa using hn
  have hrat : ∀ s, ∃ q : ℚ, w s = q := fun s => attain_weights_rational F g hn hopt s
  obtain ⟨M, d, hM, hd⟩ := scaling_exists_common_denom w hw hrat
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  set S := scalingSetting p k (scalingCentre d v') with hS
  have hred := scaling_lift_red (p := p) F (scalingCentre d v') w hw d M hM hd hopt.1
  have hadmG := scaling_transport_admissible (p := p) F w hw d M hM hd hopt.1 h'.1
  have hU2 := scaling_inv_initialSystem_eq_fin F hk g hg hn w hw hopt
  rcases reduction_alternative g hg hn' S (scalingLift F d M) hred.2 _ hadmG with
    hI | ⟨Xc, hX, hev, ⟨C', hY, hCw, hE⟩, ĉ, -, hĉ, ⟨V, hVY, hVw, hVadm⟩, -⟩
  · rw [hred.1, hU2] at hI
    exact absurd hI (by rw [← h'.2]; exact lt_irrefl _)
  rw [hred.1] at hVadm
  have hstab := scaling_limit_stable (p := p) d M v' c' Xc hX hev C' hY hCw hE ĉ hĉ V hVY hVw
  have hst : IsScalingStable d M (fun i => S.red (ĉ i)) V := fun t ht => hstab t ht
  have hU1 := scaling_psi_le_of_isScalingStable F hk g hg hn w hw hopt d M hM hd hst hVadm
  have hVw' : V.w = v'.w := hVw
  have hψ : g.psi v'.w = g.psi w := by
    have h1 := h'.2
    rw [← hopt.2] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (g.psi_nonneg v'.nonneg) (g.psi_nonneg hw)).1 h1
  have hVstd := (hU1.2 (by rw [hVw', hψ])).1
  have hFbar : ∀ a, S.Fbar a = (Centre.standard (k := k) w hw).ideal a := fun a =>
    (LimitLemma.Setting.Fbar_eq_of_goodReduction S hX hev C' hY hCw hE V hVY hVw a).trans (hVstd a)
  have hstdmem : ∀ (a : ℝ) (x : MvPowerSeries (Fin n) k),
      x ∈ (Centre.standard (k := k) w hw).ideal a ↔
        ∀ b, MvPowerSeries.coeff b x ≠ 0 → a ≤ exponentWeight w b :=
    fun a x => (Centre.standard (k := k) w hw).mem_ideal_iff (φ := AlgEquiv.refl) (fun _ => rfl) a x

  have hlow : ∀ (x : MvPowerSeries (Fin n) k) (j : ℕ) (b₀ : Fin n →₀ ℕ),
      MvPowerSeries.coeff b₀ x ≠ 0 → ∑ s, b₀ s * d s = j →
      (∀ b, MvPowerSeries.coeff b x ≠ 0 → j ≤ ∑ s, b s * d s) →
      x ∈ (Centre.standard (k := k) w hw).ideal ((j : ℝ) / M) ∧
        MvPowerSeries.coeff b₀ (weightedPart w ((j : ℝ) / M) x) ≠ 0 := by
    intro x j b₀ hb₀ hj hmin
    refine ⟨(hstdmem _ x).2 fun b hb => ?_, ?_⟩
    · rw [scaling_exponentWeight_eq_div w d M hM hd]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hmin b hb) hM'.le
    · rw [scaling_coeff_weightedPart, scaling_exponentWeight_eq_div w d M hM hd, hj, if_pos rfl]
      exact hb₀
  refine ⟨fun a x hx => ?_, fun i => ?_⟩
  · by_cases hx0 : x = 0
    · rw [hx0]
      exact Submodule.zero_mem _
    obtain ⟨j, b₀, hb₀, hj, hmin⟩ := scaling_exists_min_degree d hx0
    obtain ⟨hxj, hcoef⟩ := hlow x j b₀ hb₀ hj hmin
    obtain ⟨hio, hrd⟩ := scaling_liftCoeff_io_red (p := p) (scalingCentre d v') w hw d M hM hd j hxj
    have hL : scalingLiftCoeff d j x ∈ S.idealL a := by
      show S.io _ ∈ S.centre.ideal a
      rw [hio]
      exact Ideal.mul_mem_left _ _ (scaling_si_mem_ideal d v' hx)
    have hF : weightedPart w ((j : ℝ) / M) x ∈ (Centre.standard (k := k) w hw).ideal a := by
      rw [← hFbar, ← hrd]
      exact Ideal.mem_map_of_mem _ hL
    have haj : a ≤ (j : ℝ) / M := by
      have := (hstdmem a _).1 hF b₀ hcoef
      rwa [scaling_exponentWeight_eq_div w d M hM hd, hj] at this
    exact Centre.ideal_antitone _ haj hxj
  · by_cases hx0 : c' i = 0
    · rw [hx0]
      exact Submodule.zero_mem _
    obtain ⟨j, b₀, hb₀, hj, hmin⟩ := scaling_exists_min_degree d hx0
    obtain ⟨hxj, hcoef⟩ := hlow (c' i) j b₀ hb₀ hj hmin
    by_cases hjM : M ≤ j
    · refine Centre.ideal_antitone _ ?_ hxj
      rw [le_div_iff₀ hM', one_mul]
      exact_mod_cast hjM
    push Not at hjM
    obtain ⟨hio, hrd⟩ := scaling_liftCoeff_io_red (p := p) (scalingCentre d v') w hw d M hM hd j hxj
    set z : S.Lam := MvPowerSeries.C (PowerSeries.X ^ (M - j)) * ĉ i - scalingLiftCoeff d j (c' i)
    have hlam : scalingUnif k ≠ 0 := by simp [scalingUnif]
    have hio' : S.io (scalingLiftCoeff d j (c' i)) =
        MvPowerSeries.C ((scalingUnif k ^ j)⁻¹) * scalingSi d (scalingEmb (c' i)) := hio
    have hioC : S.io (MvPowerSeries.C (PowerSeries.X ^ (M - j))) =
        MvPowerSeries.C (scalingUnif k ^ (M - j)) := by
      show (scalingSetting p k (scalingCentre d v')).io (MvPowerSeries.C (PowerSeries.X ^ (M - j))) = _
      rw [scaling_io_eq, MvPowerSeries.map_C, map_pow, ← scaling_unif_eq]
    have hz : z ∈ S.idealL 1 := by
      show S.io z ∈ S.centre.ideal 1
      have e1 : S.io z = MvPowerSeries.C (scalingUnif k ^ (M - j)) * (S.io (ĉ i) -
          MvPowerSeries.C ((scalingUnif k ^ M)⁻¹) * scalingSi d (scalingEmb (c' i))) := by
        show S.io (MvPowerSeries.C (PowerSeries.X ^ (M - j)) * ĉ i - scalingLiftCoeff d j (c' i)) = _
        rw [map_sub, map_mul, hioC, hio', mul_sub, ← mul_assoc, ← map_mul]
        congr 2
        have hpow : scalingUnif k ^ M = scalingUnif k ^ (M - j) * scalingUnif k ^ j := by
          rw [← pow_add]
          congr 1
          omega
        rw [hpow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hlam), one_mul]
      rw [e1]
      exact Ideal.mul_mem_left _ _ (hĉ i)
    have hrd' : S.red (scalingLiftCoeff d j (c' i)) = weightedPart w ((j : ℝ) / M) (c' i) := hrd
    have hrz : S.red z = -weightedPart w ((j : ℝ) / M) (c' i) := by
      show S.red (MvPowerSeries.C (PowerSeries.X ^ (M - j)) * ĉ i - scalingLiftCoeff d j (c' i)) = _
      rw [map_sub, map_mul, hrd']
      have : S.red (MvPowerSeries.C (PowerSeries.X ^ (M - j))) = 0 := by
        show MvPowerSeries.map _ (MvPowerSeries.C _) = 0
        rw [MvPowerSeries.map_C, map_pow, PowerSeries.constantCoeff_X,
          zero_pow (by omega), map_zero]
      rw [this, zero_mul, zero_sub]
    have hF : weightedPart w ((j : ℝ) / M) (c' i) ∈ (Centre.standard (k := k) w hw).ideal 1 := by
      have hF' : S.red z ∈ S.Fbar 1 := Ideal.mem_map_of_mem S.red hz
      rw [hrz, hFbar] at hF'
      exact (Ideal.neg_mem_iff _).1 hF'
    have := (hstdmem 1 _).1 hF b₀ hcoef
    rw [scaling_exponentWeight_eq_div w d M hM hd, hj, le_div_iff₀ hM', one_mul] at this
    exact absurd this (not_le.2 (by exact_mod_cast hjM))

def scalingTranslate (F : MonicSystem (MvPowerSeries σ k) ι) (c : ι → MvPowerSeries σ k) :
    MonicSystem (MvPowerSeries σ k) ι where
  deg := F.deg
  f i := Polynomial.taylor (c i) (F.f i)
  monic i := by
    unfold Polynomial.Monic
    rw [Polynomial.leadingCoeff_taylor]
    exact F.monic i
  natDegree_eq i := by rw [Polynomial.natDegree_taylor, F.natDegree_eq i]
  deg_pos := F.deg_pos

theorem scaling_translate_admissible_iff (F : MonicSystem (MvPowerSeries σ k) ι)
    (c c'' : ι → MvPowerSeries σ k) (v : Centre σ k) :
    (scalingTranslate F c).Admissible c'' v ↔ F.Admissible (fun i => c'' i + c i) v := by
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, fun i l hl1 hl => ?_⟩
  · have := h2 i l hl1 hl
    simpa [scalingTranslate, Polynomial.taylor_taylor] using this
  · have := h2 i l hl1 hl
    simpa [scalingTranslate, Polynomial.taylor_taylor] using this

theorem scaling_translate_inv {N' : ℕ} (g : Gauge N') (F : MonicSystem (MvPowerSeries σ k) ι)
    (c : ι → MvPowerSeries σ k) : (scalingTranslate F c).inv g = F.inv g := by
  refine le_antisymm (le_iInf₂ fun c₁ v => le_iInf fun h => ?_)
    (le_iInf₂ fun c₁ v => le_iInf fun h => ?_)
  · refine inv_le _ g ((scaling_translate_admissible_iff F c (fun i => c₁ i - c i) v).2 ?_)
    simpa using h
  · exact inv_le F g ((scaling_translate_admissible_iff F c c₁ v).1 h)

theorem scaling_optimal_le (F : MonicSystem (MvPowerSeries σ k) ι) [NeZero N] [Finite ι]
    (hk : IsSaturatedField k) (g : Gauge N) (hg : g.Good p) (hσ : Fintype.card σ ≤ N)
    {c c' : ι → MvPowerSeries σ k} {v v' : Centre σ k}
    (h : F.IsOptimal g c v) (h' : F.IsOptimal g c' v') :
    (∀ a, v'.ideal a ≤ v.ideal a) ∧ ∀ i, c' i - c i ∈ v.ideal 1 := by
  classical
  set G := scalingTranslate F c
  have hG0 : G.IsOptimal g 0 v :=
    ⟨(scaling_translate_admissible_iff F c 0 v).2 (by simpa using h.1),
      by rw [scaling_translate_inv]; exact h.2⟩
  have hG1 : G.IsOptimal g (fun i => c' i - c i) v' :=
    ⟨(scaling_translate_admissible_iff F c _ v').2 (by simpa using h'.1),
      by rw [scaling_translate_inv]; exact h'.2⟩
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable v.Y).1 v.isParameters
  set e := Fintype.equivFin σ
  set α : MvPowerSeries σ k ≃+* MvPowerSeries (Fin (Fintype.card σ)) k :=
    φ.toRingEquiv.trans (MvPowerSeries.renameEquiv k e).toRingEquiv with hα
  obtain ⟨v0, hY0, hw0, hI0, hadm0⟩ := transport_admissible_ringEquiv G α e hG0.1
  have hv0 : v0 = Centre.standard (v.w ∘ e.symm) fun s => v.nonneg _ := by
    refine scaling_centre_eq ?_ hw0
    rw [hY0]
    funext s
    show MvPowerSeries.rename e (φ (v.Y (e.symm s))) = MvPowerSeries.X s
    rw [hφ, MvPowerSeries.rename_X, Equiv.apply_symm_apply]
  have hinv : (G.map α.toRingHom).inv g = G.inv g := scaling_inv_map_ringEquiv g G α e
  have hG0' : (G.map α.toRingHom).IsOptimal g 0 (Centre.standard (v.w ∘ e.symm) fun s => v.nonneg _) := by
    refine ⟨?_, ?_⟩
    · rw [← hv0]
      convert hadm0 using 1
      funext i
      simp
    · rw [hinv, ← hG0.2]
      exact congrArg ENNReal.ofReal (g.psi_comp_equiv e.symm v.w)
  obtain ⟨v1, -, hw1, hI1, hadm1⟩ := transport_admissible_ringEquiv G α e hG1.1
  have hG1' : (G.map α.toRingHom).IsOptimal g (fun i => α (c' i - c i)) v1 := by
    refine ⟨hadm1, ?_⟩
    rw [hinv, ← hG1.2, hw1]
    exact congrArg ENNReal.ofReal (g.psi_comp_equiv e.symm v'.w)
  obtain ⟨hA1, hA2⟩ := scaling_optimal_le_standard_fin (G.map α.toRingHom) hk g hg
    (by simpa using hσ) (v.w ∘ e.symm) (fun s => v.nonneg _) hG0' hG1'
  have hback : ∀ (a : ℝ) (x : MvPowerSeries σ k),
      α x ∈ (Centre.standard (k := k) (v.w ∘ e.symm) fun s => v.nonneg _).ideal a → x ∈ v.ideal a := by
    intro a x hx
    rw [← hv0, hI0] at hx
    rw [← Ideal.comap_map_of_bijective α.toRingHom α.bijective (I := v.ideal a)]
    exact hx
  refine ⟨fun a x hx => hback a x (hA1 a ?_), fun i => hback 1 _ (hA2 i)⟩
  rw [hI1]
  exact Ideal.mem_map_of_mem _ hx

theorem scaling_isOptimal_unique [NeZero N] [Finite ι] (hk : IsSaturatedField k)
    (g : Gauge N) (hg : g.Good p) (hσ : Fintype.card σ ≤ N)
    {c c' : ι → MvPowerSeries σ k} {v v' : Centre σ k}
    (h : F.IsOptimal g c v) (h' : F.IsOptimal g c' v') : PairEquiv c v c' v' := by
  obtain ⟨h1, h2⟩ := scaling_optimal_le F hk g hg hσ h h'
  obtain ⟨h3, -⟩ := scaling_optimal_le F hk g hg hσ h' h
  refine ⟨fun a => le_antisymm (h3 a) (h1 a), fun i => ?_⟩
  rw [← neg_sub]
  exact (v.ideal 1).neg_mem (h2 i)

theorem scaling_initialSystem_isOptimal [NeZero N] [Finite ι] (hk : IsSaturatedField k)
    (g : Gauge N) (hg : g.Good p) (hσ : Fintype.card σ ≤ N) (w : σ → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hopt : F.IsOptimal g 0 (Centre.standard w hw)) :
    (F.initialSystem w).IsOptimal g 0 (Centre.standard w hw) := by
  refine ⟨scaling_initialSystem_admissible_zero F w hw hopt.1.1, ?_⟩
  rw [scaling_inv_initialSystem_eq F hk g hg hσ w hw hopt]
  exact hopt.2

theorem scaling_rescale_eq_weightedScale (d : σ → ℕ) (u : k) (g : MvPowerSeries σ k) :
    MvPowerSeries.rescale (fun s => u ^ d s) g = weightedScale d u g := by
  classical
  ext b
  rw [MvPowerSeries.coeff_rescale]
  show _ = u ^ (∑ s, b s * d s) * _
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun s => pow_zero _), ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [← pow_mul, mul_comm]

def scalingScaleEquiv (d : σ → ℕ) {u : k} (hu : u ≠ 0) :
    MvPowerSeries σ k ≃+* MvPowerSeries σ k :=
  RingEquiv.ofRingHom (MvPowerSeries.rescale (fun s => u ^ d s))
    (MvPowerSeries.rescale (fun s => u⁻¹ ^ d s))
    (by
      ext g b
      simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply,
        scaling_rescale_eq_weightedScale]
      show u ^ (∑ s, b s * d s) * (u⁻¹ ^ (∑ s, b s * d s) * MvPowerSeries.coeff b g) =
        MvPowerSeries.coeff b g
      rw [← mul_assoc, ← mul_pow]
      simp [hu])
    (by
      ext g b
      simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply,
        scaling_rescale_eq_weightedScale]
      show u⁻¹ ^ (∑ s, b s * d s) * (u ^ (∑ s, b s * d s) * MvPowerSeries.coeff b g) =
        MvPowerSeries.coeff b g
      rw [← mul_assoc, ← mul_pow]
      simp [hu])

theorem scalingScaleEquiv_apply (d : σ → ℕ) {u : k} (hu : u ≠ 0) (g : MvPowerSeries σ k) :
    scalingScaleEquiv d hu g = weightedScale d u g := by
  show (MvPowerSeries.rescale (fun s => u ^ d s)) g = _
  exact scaling_rescale_eq_weightedScale d u g

def scalingSomeEmb (σ : Type*) : σ ↪ Option σ :=
  ⟨some, Option.some_injective σ⟩

theorem scaling_extendVar_eq_rename (g : MvPowerSeries σ k) :
    extendVar σ k g = MvPowerSeries.rename (scalingSomeEmb σ) g := by
  rw [MvPowerSeries.rename_eq_subst]
  unfold extendVar
  rw [MvPowerSeries.coe_substAlgHom]
  rfl

theorem scaling_coeff_extendVar_eq_zero (g : MvPowerSeries σ k) {y : Option σ →₀ ℕ}
    (hy : y none ≠ 0) : MvPowerSeries.coeff y (extendVar σ k g) = 0 := by
  rw [scaling_extendVar_eq_rename]
  refine MvPowerSeries.coeff_rename_eq_zero _ _ ?_
  rintro ⟨x, rfl⟩
  apply hy
  exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨s, hs⟩; cases hs)

theorem scaling_killCompl_extendVar (g : MvPowerSeries σ k) :
    MvPowerSeries.killCompl (R := k) (scalingSomeEmb σ) (extendVar σ k g) = g := by
  rw [scaling_extendVar_eq_rename, MvPowerSeries.killCompl_rename_app]

theorem scaling_extendVar_killCompl {x : MvPowerSeries (Option σ) k}
    (hx : ∀ y, MvPowerSeries.coeff y x ≠ 0 → y none = 0) :
    extendVar σ k (MvPowerSeries.killCompl (R := k) (scalingSomeEmb σ) x) = x := by
  classical
  ext y
  by_cases hy : y none = 0
  · have hyx : y = Finsupp.embDomain (scalingSomeEmb σ)
        (Finsupp.equivFunOnFinite.symm fun s => y (some s)) := by
      ext o
      cases o with
      | none =>
        rw [hy, Finsupp.embDomain_of_notMem_range]
        rintro ⟨s, hs⟩
        cases hs
      | some s =>
        rw [show (some s : Option σ) = scalingSomeEmb σ s from rfl, Finsupp.embDomain_apply_self]
        rfl
    rw [scaling_extendVar_eq_rename, hyx, MvPowerSeries.coeff_embDomain_rename,
      MvPowerSeries.coeff_killCompl]
  · rw [scaling_coeff_extendVar_eq_zero _ hy]
    by_contra h
    exact hy (hx y (Ne.symm h))

set_option maxHeartbeats 700000 in
private theorem scaling_descend_centre [Infinite k] (v' : Centre (Option σ) k)
    (hstable : ∀ u : k, u ≠ 0 → ∀ (a : ℝ), ∀ x ∈ v'.ideal a,
      weightedScale (fun (o : Option σ) => o.elim 1 (fun _ => 0)) u x ∈ v'.ideal a) :
    ∃ (CV : Centre σ k) (v₀ : Centre (Option σ) k) (τ : Option σ ≃ Option σ),
      v₀.Equiv v' ∧ v₀.w = v'.w ∘ τ ∧ CV.w = (fun s => v₀.w (some s)) ∧
        ∀ a, v₀.ideal a ≤ Ideal.comap (MvPowerSeries.killCompl (R := k) (scalingSomeEmb σ)).toRingHom
          (CV.ideal a) := by
  classical
  set d : Option σ → ℕ := fun o => o.elim 1 (fun _ => 0) with hd
  have hewd : ∀ b : Option σ →₀ ℕ, exponentWeight (fun o => (d o : ℝ)) b = b none := by
    intro b
    simp [exponentWeight, Fintype.sum_option, hd]
  obtain ⟨r, π, hZ, hπ⟩ := scaling_exists_homogeneous_parameters d v'.isParameters
  set Z : Option σ → MvPowerSeries (Option σ) k :=
    fun o => weightedPart (fun o => (d o : ℝ)) (r o : ℝ) (v'.Y o) with hZdef
  have hZv : (⟨Z, v'.w, hZ, v'.nonneg⟩ : Centre (Option σ) k).Equiv v' := by
    refine Centre.equiv_of_mem_ideal v' hZ fun o => ?_
    exact scaling_weightedPart_mem d ((v'.ideal (v'.w o)).restrictScalars k)
      (scaling_ideal_closed _) (fun t ht x hx => hstable t ht _ x hx) (v'.Y_mem_ideal o) (r o)
  set o₀ := π.symm none with ho₀
  have hr0 : ∀ o, o ≠ o₀ → r o = 0 := by
    intro o ho
    rw [← hπ o]
    have : π o ≠ none := by
      intro h
      apply ho
      rw [ho₀, ← h, Equiv.symm_apply_apply]
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 this
    rw [hs]
    rfl
  have hr1 : r o₀ = 1 := by
    rw [← hπ o₀, ho₀, Equiv.apply_symm_apply]
    rfl
  have hfree : ∀ o, o ≠ o₀ → ∀ y, MvPowerSeries.coeff y (Z o) ≠ 0 → y none = 0 := by
    intro o ho y hy
    rw [hZdef, scaling_coeff_weightedPart] at hy
    split_ifs at hy with h
    · rw [hewd, hr0 o ho] at h
      exact_mod_cast h
    · exact absurd rfl hy
  have hdeg1 : ∀ y, MvPowerSeries.coeff y (Z o₀) ≠ 0 → y none = 1 := by
    intro y hy
    rw [hZdef, scaling_coeff_weightedPart] at hy
    split_ifs at hy with h
    · rw [hewd, hr1] at h
      exact_mod_cast h
    · exact absurd rfl hy

  set τ := Equiv.swap o₀ none with hτ
  set Z' : Option σ → MvPowerSeries (Option σ) k := Z ∘ τ with hZ'def
  set w' : Option σ → ℝ := v'.w ∘ τ with hw'def
  have hZ' : IsParameters Z' :=
    ⟨fun o => hZ.mem_maximalIdeal _, hZ.linearIndependent.comp _ τ.injective⟩
  have hw'0 : ∀ o, 0 ≤ w' o := fun o => v'.nonneg _
  have hZ'v : (⟨Z', w', hZ', hw'0⟩ : Centre (Option σ) k).Equiv v' :=
    (scaling_centre_equiv_comp ⟨Z, v'.w, hZ, v'.nonneg⟩ ⟨Z', w', hZ', hw'0⟩ τ rfl rfl).trans hZv
  have hτs : ∀ s : σ, τ (some s) ≠ o₀ := by
    intro s h
    have : some s = τ o₀ := by rw [← h, hτ, Equiv.swap_apply_self]
    rw [hτ, Equiv.swap_apply_left] at this
    cases this
  have hfree' : ∀ s : σ, ∀ y, MvPowerSeries.coeff y (Z' (some s)) ≠ 0 → y none = 0 :=
    fun s => hfree _ (hτs s)
  have hZ'none : Z' none = Z o₀ := by
    show Z (τ none) = Z o₀
    rw [hτ, Equiv.swap_apply_right]

  set ρ0 := MvPowerSeries.killCompl (R := k) (scalingSomeEmb σ) with hρ0
  have hρ0none : ρ0 (Z' none) = 0 := by
    rw [hZ'none]
    ext x
    rw [MvPowerSeries.coeff_killCompl, map_zero]
    by_contra h
    have := hdeg1 _ h
    rw [Finsupp.embDomain_of_notMem_range] at this
    · exact zero_ne_one this
    · rintro ⟨s, hs⟩
      cases hs
  set YV : σ → MvPowerSeries σ k := fun s => ρ0 (Z' (some s)) with hYV
  have hYVext : ∀ s, extendVar σ k (YV s) = Z' (some s) := fun s =>
    scaling_extendVar_killCompl (hfree' s)
  have hYV : IsParameters YV := by
    refine ⟨fun s => ?_, ?_⟩
    · rw [mem_seriesMaximalIdeal, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hYV]
      dsimp only
      rw [MvPowerSeries.coeff_killCompl, Finsupp.embDomain_zero,
        MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact mem_seriesMaximalIdeal.1 (hZ'.mem_maximalIdeal _)
    · rw [Fintype.linearIndependent_iff]
      intro a ha
      have hsome : LinearIndependent k (fun s : σ => linearPart (Z' (some s))) :=
        hZ'.linearIndependent.comp _ (Option.some_injective σ)
      refine (Fintype.linearIndependent_iff.1 hsome) a ?_
      funext o
      rw [Finset.sum_apply, Pi.zero_apply]
      cases o with
      | none =>
        refine Finset.sum_eq_zero fun s _ => ?_
        show a s * MvPowerSeries.coeff (Finsupp.single none 1) (Z' (some s)) = 0
        by_contra h
        have := hfree' s _ (right_ne_zero_of_mul h)
        simp at this
      | some t =>
        have := congrFun ha t
        rw [Finset.sum_apply, Pi.zero_apply] at this
        rw [← this]
        refine Finset.sum_congr rfl fun s _ => ?_
        show a s * MvPowerSeries.coeff (Finsupp.single (some t) 1) (Z' (some s)) =
          a s * MvPowerSeries.coeff (Finsupp.single t 1) (ρ0 (Z' (some s)))
        rw [MvPowerSeries.coeff_killCompl, Finsupp.embDomain_single]
        rfl
  set wV : σ → ℝ := fun s => w' (some s) with hwV
  set CV : Centre σ k := ⟨YV, wV, hYV, fun s => hw'0 _⟩ with hCV

  have hmapI : ∀ a, (⟨Z', w', hZ', hw'0⟩ : Centre (Option σ) k).ideal a ≤
      Ideal.comap ρ0.toRingHom (CV.ideal a) := by
    intro a
    rw [Centre.ideal, Ideal.span_le]
    rintro _ ⟨b, hb, rfl⟩
    show ρ0 (familyMonomial Z' b) ∈ CV.ideal a
    unfold familyMonomial
    rw [Fintype.prod_option, map_mul, map_prod, map_pow, hρ0none]
    by_cases hb0 : b none = 0
    · rw [hb0, pow_zero, one_mul]
      have := CV.familyMonomial_mem_ideal (b := Finsupp.equivFunOnFinite.symm fun s => b (some s))
        (by
          refine hb.trans (le_of_eq ?_)
          simp [exponentWeight, Fintype.sum_option, hb0]
          rfl)
      convert this using 1
      unfold familyMonomial
      refine Finset.prod_congr rfl fun s _ => ?_
      simp
      rfl
    · rw [zero_pow hb0, zero_mul]
      exact Submodule.zero_mem _

  exact ⟨CV, ⟨Z', w', hZ', hw'0⟩, τ, hZ'v, rfl, rfl, hmapI⟩

private theorem scaling_extendVar_fixed (u : k) (hu : u ≠ 0) :
    let F' := F.map (extendVar σ k).toRingHom
    let d : Option σ → ℕ := fun o => o.elim 1 (fun _ => 0)
    F'.map (scalingScaleEquiv d hu).toRingHom = F' := by
  classical
  dsimp only
  set d : Option σ → ℕ := fun o => o.elim 1 (fun _ => 0) with hd
  refine scaling_monicSystem_ext rfl (funext fun i => ?_)
  show ((F.f i).map (extendVar σ k).toRingHom).map (scalingScaleEquiv d hu).toRingHom =
    (F.f i).map (extendVar σ k).toRingHom
  rw [Polynomial.map_map]
  congr 1
  ext a : 1
  show scalingScaleEquiv d hu (extendVar σ k a) = extendVar σ k a
  rw [scalingScaleEquiv_apply]
  ext y
  show u ^ (∑ o, y o * d o) * _ = _
  by_cases hy : y none = 0
  · have : ∑ o, y o * d o = 0 := by simp [Fintype.sum_option, hd, hy]
    rw [this, pow_zero, one_mul]
  · rw [scaling_coeff_extendVar_eq_zero a hy, mul_zero]

set_option maxHeartbeats 800000 in
private theorem scaling_optimal_stable_of_fixed {α : Type*} [Fintype α] [NeZero N] [Finite ι]
    (G : MonicSystem (MvPowerSeries α k) ι)
    (g : Gauge N) (d : α → ℕ)
    (c' : ι → MvPowerSeries α k) (v' : Centre α k) (h' : G.IsOptimal g c' v')
    (hunique : ∀ {c v}, G.IsOptimal g c v → PairEquiv c v c' v')
    (hfix : ∀ (u : k) (hu : u ≠ 0), G.map (scalingScaleEquiv d hu).toRingHom = G)
    (u : k) (hu : u ≠ 0) :
    (∀ (a : ℝ), ∀ x ∈ v'.ideal a, weightedScale d u x ∈ v'.ideal a) ∧
      ∀ i, weightedScale d u (c' i) - u ^ (0 : ℕ) • c' i ∈ v'.ideal 1 := by
  classical
  obtain ⟨v'', -, hw'', hI'', hadm''⟩ :=
    transport_admissible_ringEquiv G (scalingScaleEquiv d hu) (Equiv.refl _) h'.1
  rw [hfix u hu] at hadm''
  have hopt'' : G.IsOptimal g (fun i => scalingScaleEquiv d hu (c' i)) v'' := by
    refine ⟨hadm'', ?_⟩
    rw [← h'.2, hw'']
    rfl
  have hpe := hunique hopt''
  refine ⟨fun a x hx => ?_, fun i => ?_⟩
  · rw [← hpe.1 a, hI'', ← scalingScaleEquiv_apply d hu]
    exact Ideal.mem_map_of_mem _ hx
  · rw [pow_zero, one_smul, ← scalingScaleEquiv_apply d hu, ← hpe.1 1]
    exact hpe.2 i

set_option maxHeartbeats 400000 in
private theorem scaling_extendVar_admissible
    (c'' : ι → MvPowerSeries (Option σ) k) (cV : ι → MvPowerSeries σ k)
    (v' v₀ : Centre (Option σ) k) (CV : Centre σ k)
    (hadm'' : (F.map (extendVar σ k).toRingHom).Admissible c'' v')
    (hcVext : ∀ i, extendVar σ k (cV i) = c'' i)
    (hZ'v : v₀.Equiv v') (hwV : ∀ s, CV.w s ≤ 1)
    (hmapI : ∀ a, v₀.ideal a ≤ Ideal.comap (MvPowerSeries.killCompl (R := k) (scalingSomeEmb σ)).toRingHom
      (CV.ideal a)) : F.Admissible cV CV := by
  classical
  let F' := F.map (extendVar σ k).toRingHom
  let ρ0 := MvPowerSeries.killCompl (R := k) (scalingSomeEmb σ)
  refine ⟨hwV, fun i l hl1 hl => ?_⟩
  have hmem := hadm''.2 i l hl1 hl
  rw [← hZ'v l] at hmem
  have hA : (Polynomial.taylor (c'' i) (F'.f i)).coeff (F'.deg - l) =
      extendVar σ k ((Polynomial.taylor (cV i) (F.f i)).coeff (F.deg - l)) := by
    rw [← hcVext i]
    show (Polynomial.taylor ((extendVar σ k).toRingHom (cV i))
      ((F.f i).map (extendVar σ k).toRingHom)).coeff (F.deg - l) = _
    rw [← Polynomial.map_taylor, Polynomial.coeff_map]
    rfl
  rw [hA] at hmem
  have := hmapI l hmem
  rw [Ideal.mem_comap] at this
  have e2 : ρ0.toRingHom (extendVar σ k ((Polynomial.taylor (cV i) (F.f i)).coeff (F.deg - l))) =
      (Polynomial.taylor (cV i) (F.f i)).coeff (F.deg - l) :=
    scaling_killCompl_extendVar _
  rw [e2] at this
  exact this

set_option maxHeartbeats 700000 in
theorem scaling_inv_le_inv_extendVar_of_unique [NeZero N] [Finite ι] (hk : IsSaturatedField k)
    (g : Gauge N) (hσ : Fintype.card σ + 1 ≤ N)
    (hunique : let G := F.map (extendVar σ k).toRingHom
      ∀ {c c' v v'}, G.IsOptimal g c v → G.IsOptimal g c' v' → PairEquiv c v c' v') :
    F.inv g ≤ (F.map (extendVar σ k).toRingHom).inv g := by
  classical
  have := hk.isSepClosed
  have : Infinite k := scaling_infinite_of_isSepClosed
  set F' := F.map (extendVar σ k).toRingHom with hF'
  have hσ' : Fintype.card (Option σ) ≤ N := by rw [Fintype.card_option]; exact hσ
  by_cases htop : F'.inv g = ⊤
  · rw [htop]
    exact le_top
  obtain ⟨c', v', h'⟩ := attain_exists_isOptimal F' hk g hσ' htop

  set d : Option σ → ℕ := fun o => o.elim 1 (fun _ => 0) with hd
  have hewd : ∀ b : Option σ →₀ ℕ, exponentWeight (fun o => (d o : ℝ)) b = b none := by
    intro b
    simp [exponentWeight, Fintype.sum_option, hd]

  have hfix (u : k) (hu : u ≠ 0) : F'.map (scalingScaleEquiv d hu).toRingHom = F' :=
    scaling_extendVar_fixed F u hu
  have hst := scaling_optimal_stable_of_fixed F' g d c' v' h' (fun h => hunique h h') hfix
  have hst1 : ∀ u : k, u ≠ 0 → ∀ (a : ℝ), ∀ x ∈ v'.ideal a, weightedScale d u x ∈ v'.ideal a :=
    fun u hu => (hst u hu).1

  obtain ⟨CV, v₀, τ, hZ'v, hw', hCVw, hmapI⟩ := scaling_descend_centre v' hst1
  let ρ0 := MvPowerSeries.killCompl (R := k) (scalingSomeEmb σ)

  set c'' : ι → MvPowerSeries (Option σ) k :=
    fun i => weightedPart (fun o => (d o : ℝ)) ((0 : ℕ) : ℝ) (c' i) with hc''
  have hcc : ∀ i, c' i - c'' i ∈ v'.ideal 1 := fun i =>
    scaling_sub_weightedPart_mem d 0 v' hst1 (fun u hu => (hst u hu).2 i)
  have hc''free : ∀ i y, MvPowerSeries.coeff y (c'' i) ≠ 0 → y none = 0 := by
    intro i y hy
    rw [hc'', scaling_coeff_weightedPart] at hy
    split_ifs at hy with h
    · rw [hewd] at h
      exact_mod_cast h
    · exact absurd rfl hy
  set cV : ι → MvPowerSeries σ k := fun i => ρ0 (c'' i) with hcV
  have hcVext : ∀ i, extendVar σ k (cV i) = c'' i := fun i => scaling_extendVar_killCompl (hc''free i)
  have hadm'' : F'.Admissible c'' v' :=
    admissible_of_sub_mem F' h'.1 fun i => by
      rw [← neg_sub]
      exact (v'.ideal 1).neg_mem (hcc i)
  have hwV : ∀ s, CV.w s ≤ 1 := by
    intro s
    rw [hCVw, hw']
    exact h'.1.1 _
  have hadmV : F.Admissible cV CV :=
    scaling_extendVar_admissible F c'' cV v' v₀ CV hadm'' hcVext hZ'v hwV hmapI
  have h1 := inv_le F g hadmV
  have h2 : g.psi CV.w ≤ g.psi v'.w := by
    rw [← transport_psi_option_zero g hσ CV.w]
    calc g.psi (fun o : Option σ => o.elim 0 CV.w) ≤ g.psi v₀.w :=
          (g.psi_strictMono hσ').monotone fun o => by
            cases o with
            | none => exact v₀.nonneg none
            | some s => rw [hCVw]; exact le_rfl
      _ = g.psi v'.w := by rw [hw']; exact g.psi_comp_equiv τ v'.w
  refine h1.trans ?_
  rw [← h'.2]
  exact ENNReal.ofReal_le_ofReal h2

theorem scaling_inv_le_inv_extendVar [NeZero N] [Finite ι] (hk : IsSaturatedField k)
    (g : Gauge N) (hg : g.Good p) (hσ : Fintype.card σ + 1 ≤ N) :
    F.inv g ≤ (F.map (extendVar σ k).toRingHom).inv g :=
  scaling_inv_le_inv_extendVar_of_unique F hk g hσ
    (fun h h' => scaling_isOptimal_unique _ hk g hg (by simpa only [Fintype.card_option] using hσ) h h')

end MonicSystem

end LargeCharacteristic

end

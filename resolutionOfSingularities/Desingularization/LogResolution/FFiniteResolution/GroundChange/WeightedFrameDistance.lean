import Desingularization.LogResolution.FFiniteResolution.GroundChange.OrthoPBasisSeparableExtension
import Desingularization.LogResolution.FFiniteResolution.GroundChange.RelationGap
import Desingularization.LogResolution.FFiniteResolution.GroundChange.DenseAdjoin
import Desingularization.LogResolution.OrthonormalFrames.BaseChangeSpanImage
open scoped NNReal
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.WeightedFrameDistance
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AdditivePolynomials Desingularization.PowerSeriesHomomorphisms Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {m : ℕ}

theorem matrix_map_inv {R S : Type u} [Field R] [Field S] (f : R →+* S) (A : Matrix (Fin m) (Fin m) R) :
    (A⁻¹).map f = (A.map f)⁻¹ := by
  rw [Matrix.inv_def, Matrix.inv_def]
  have h1 := RingHom.map_det f A
  have h2 := RingHom.map_adjugate f A
  simp only [RingHom.mapMatrix_apply] at h1 h2
  rw [← h1, ← h2]
  ext a l
  simp [Matrix.map_apply, Matrix.smul_apply, Ring.inverse_eq_inv', map_inv₀]

def WeightedClose (c : Fin m → ℝ) (X Y : Matrix (Fin m) (Fin m) E) (ρ : ℝ) : Prop :=
  ∀ a l, ‖(X * Y⁻¹) a l‖ ≤ ρ * (c a / c l) ∧ ‖(Y * X⁻¹) a l‖ ≤ ρ * (c a / c l)

theorem norm_mul_apply_le_weighted (c : Fin m → ℝ) (hc : ∀ a, 0 < c a) {X Y : Matrix (Fin m) (Fin m) E} {r s : ℝ} (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hX : ∀ a b, ‖X a b‖ ≤ r * (c a / c b)) (hY : ∀ b l, ‖Y b l‖ ≤ s * (c b / c l)) (a l : Fin m) :
    ‖(X * Y) a l‖ ≤ r * s * (c a / c l) := by
  rw [Matrix.mul_apply]
  have ha := hc a
  have hl := hc l
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro b _
  have hb := hc b
  rw [norm_mul]
  calc ‖X a b‖ * ‖Y b l‖ ≤ (r * (c a / c b)) * (s * (c b / c l)) :=
        mul_le_mul (hX a b) (hY b l) (norm_nonneg _) (by positivity)
    _ = r * s * (c a / c l) := by field_simp

theorem weightedClose_trans (c : Fin m → ℝ) (hc : ∀ a, 0 < c a) {X Y Z : Matrix (Fin m) (Fin m) E} {r s : ℝ} (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hY : IsUnit Y.det) (h1 : WeightedClose c X Y r) (h2 : WeightedClose c Y Z s) : WeightedClose c X Z (r * s) := by
  have e1 : X * Z⁻¹ = (X * Y⁻¹) * (Y * Z⁻¹) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Y⁻¹, Matrix.nonsing_inv_mul _ hY, Matrix.one_mul]
  have e2 : Z * X⁻¹ = (Z * Y⁻¹) * (Y * X⁻¹) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Y⁻¹, Matrix.nonsing_inv_mul _ hY, Matrix.one_mul]
  intro a l
  refine ⟨?_, ?_⟩
  · rw [e1]; exact norm_mul_apply_le_weighted c hc hr hs (fun a b => (h1 a b).1) (fun a b => (h2 a b).1) a l
  · rw [e2, mul_comm r s]; exact norm_mul_apply_le_weighted c hc hs hr (fun a b => (h2 a b).2) (fun a b => (h1 a b).2) a l

theorem weightedClose_map_iff {E' : Type u} [NormedField E'] (f : E →+* E') (hf : ∀ x, ‖f x‖ = ‖x‖) (c : Fin m → ℝ)
    {X Y : Matrix (Fin m) (Fin m) E} {ρ : ℝ} : WeightedClose c (X.map f) (Y.map f) ρ ↔ WeightedClose c X Y ρ := by
  have e : ∀ U V : Matrix (Fin m) (Fin m) E, U.map f * (V.map f)⁻¹ = (U * V⁻¹).map f := by
    intro U V; rw [← matrix_map_inv, Matrix.map_mul]
  unfold WeightedClose
  simp only [e, Matrix.map_apply, hf]

theorem weightedClose_one_of_forall_one_lt (c : Fin m → ℝ) (hc : ∀ a, 0 < c a) {X Y : Matrix (Fin m) (Fin m) E}
    (h : ∀ ρ : ℝ, 1 < ρ → WeightedClose c X Y ρ) : WeightedClose c X Y 1 := by
  have key : ∀ x w : ℝ, 0 < w → (∀ ρ : ℝ, 1 < ρ → x ≤ ρ * w) → x ≤ 1 * w := by
    intro x w hw hx
    by_contra hlt
    rw [not_le] at hlt
    have h1 : 1 < x / w := by rw [lt_div_iff₀ hw]; linarith
    have h2 := hx ((1 + x / w) / 2) (by linarith)
    have h3 : (1 + x / w) / 2 * w = (w + x) / 2 := by field_simp
    linarith
  intro a l
  have hw : 0 < c a / c l := div_pos (hc a) (hc l)
  exact ⟨key _ _ hw fun ρ hρ => (h ρ hρ a l).1, key _ _ hw fun ρ hρ => (h ρ hρ a l).2⟩

theorem isFrameDistLE_iff_weightedClose_one {X Y : Matrix (Fin m) (Fin m) E} {ρ : ℝ} : IsFrameDistLE X Y ρ ↔ WeightedClose (fun _ => (1 : ℝ)) X Y ρ := by
  unfold IsFrameDistLE WeightedClose; simp

theorem isFrameDistLE_diagonal_mul_of_weightedClose (c : Fin m → ℝ) (hc : ∀ a, 0 < c a) (D : Fin m → E) (hD : ∀ a, ‖D a‖ = (c a)⁻¹)
    {X Y : Matrix (Fin m) (Fin m) E} {ρ : ℝ} (h : WeightedClose c X Y ρ) :
    IsFrameDistLE (Matrix.diagonal D * X) (Matrix.diagonal D * Y) ρ := by
  have hD0 : ∀ a, D a ≠ 0 := fun a h0 => by
    have := hD a
    rw [h0, norm_zero] at this
    exact (inv_pos.2 (hc a)).ne' this.symm
  have hED : Matrix.diagonal (fun a => (D a)⁻¹) * Matrix.diagonal D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun a => inv_mul_cancel₀ (hD0 a))
  have hDinv : (Matrix.diagonal D)⁻¹ = Matrix.diagonal (fun a => (D a)⁻¹) := Matrix.inv_eq_left_inv hED
  have e : ∀ U V : Matrix (Fin m) (Fin m) E, (Matrix.diagonal D * U) * (Matrix.diagonal D * V)⁻¹ =
      Matrix.diagonal D * (U * V⁻¹) * Matrix.diagonal (fun a => (D a)⁻¹) := by
    intro U V
    rw [Matrix.mul_inv_rev, hDinv, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  have hb : ∀ (U V : Matrix (Fin m) (Fin m) E) a l, ‖(U * V⁻¹) a l‖ ≤ ρ * (c a / c l) →
      ‖((Matrix.diagonal D * U) * (Matrix.diagonal D * V)⁻¹) a l‖ ≤ ρ := by
    intro U V a l hUV
    rw [e, Matrix.mul_diagonal, Matrix.diagonal_mul, norm_mul, norm_mul, norm_inv, hD, hD, inv_inv]
    have ha := hc a
    have hl := hc l
    calc (c a)⁻¹ * ‖(U * V⁻¹) a l‖ * c l ≤ (c a)⁻¹ * (ρ * (c a / c l)) * c l := by gcongr
      _ = ρ := by field_simp
  intro a l
  exact ⟨hb X Y a l (h a l).1, hb Y X a l (h a l).2⟩

end


section
variable (p : ℕ) [Fact p.Prime]

theorem monomial_mul_pow_char {N : Type u} [Field N] {n : ℕ} (z w : Fin n → N) (I : Fin n → Fin p) :
    monomial p (fun a => z a * w a ^ p) I = monomial p z I * (∏ a, w a ^ (I a : ℕ)) ^ p := by
  unfold monomial
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm p]

theorem isOrthonormalPBasis_div_section_of_orthogonal {N : Type u} [NormedField N] {n : ℕ} (t : Fin n → N) (π : Multiplicative ℝ →* Nˣ)
    (hπ : ∀ a, ‖((π a : Nˣ) : N)‖ = Real.exp (Multiplicative.toAdd a)) (ht0 : ∀ a, t a ≠ 0)
    (hspan : ∀ x : N, ∃ b : (Fin n → Fin p) → N, x = ∑ I, monomial p t I * b I ^ p)
    (horth : ∀ (c : (Fin n → Fin p) → N) J, ‖monomial p t J‖ * ‖c J‖ ^ p ≤ ‖∑ I, monomial p t I * c I ^ p‖) :
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun a => t a / ((π (Multiplicative.ofAdd (Real.log ‖t a‖)) : Nˣ) : N)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  set w : Fin n → N := fun a => ((π (Multiplicative.ofAdd (Real.log ‖t a‖ / p)) : Nˣ) : N) with hw
  have hwp : ∀ a, w a ^ p = ((π (Multiplicative.ofAdd (Real.log ‖t a‖)) : Nˣ) : N) := by
    intro a
    simp only [hw]
    rw [← Units.val_pow_eq_pow_val, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]
    congr 3
    field_simp
  have hw0 : ∀ a, w a ≠ 0 := fun a => Units.ne_zero _
  have hwn : ∀ a, ‖w a‖ ^ p = ‖t a‖ := by
    intro a
    rw [← norm_pow, hwp, hπ, toAdd_ofAdd, Real.exp_log (norm_pos_iff.2 (ht0 a))]
  set z : Fin n → N := fun a => t a / ((π (Multiplicative.ofAdd (Real.log ‖t a‖)) : Nˣ) : N) with hz
  have htz : t = fun a => z a * w a ^ p := by
    funext a
    simp only [hz, hwp]
    rw [div_mul_cancel₀ _ (Units.ne_zero _)]
  have hmon : ∀ I, monomial p t I = monomial p z I * (∏ a, w a ^ (I a : ℕ)) ^ p := by
    intro I; rw [htz]; exact monomial_mul_pow_char p z w I
  have hW0 : ∀ I : Fin n → Fin p, (∏ a, w a ^ (I a : ℕ)) ≠ 0 :=
    fun I => Finset.prod_ne_zero_iff.2 fun a _ => pow_ne_zero _ (hw0 a)
  have hnm : ∀ I : Fin n → Fin p, ‖monomial p t I‖ = ‖∏ a, w a ^ (I a : ℕ)‖ ^ p := by
    intro I
    unfold monomial
    rw [norm_prod, norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [norm_pow, norm_pow, ← pow_mul, mul_comm, pow_mul, hwn]
  refine ⟨fun x => ?_, fun a J => ⟨?_, fun mm => ?_⟩⟩
  · obtain ⟨b, hb⟩ := hspan x
    refine ⟨fun I => (∏ a, w a ^ (I a : ℕ)) * b I, ?_⟩
    rw [hb]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hmon I, mul_pow]
    unfold monomial
    ring
  · have h := horth (fun I => a I / ∏ a, w a ^ (I a : ℕ)) J
    have e : ∑ I, monomial p t I * (a I / ∏ a, w a ^ (I a : ℕ)) ^ p =
        ∑ I, (∏ mm, z mm ^ (I mm : ℕ)) * a I ^ p := by
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [hmon I, div_pow]
      unfold monomial
      have hW := pow_ne_zero p (hW0 I)
      field_simp
    rw [e, hnm J, norm_div, div_pow, mul_div_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.2 (hW0 J)))] at h
    exact h
  · simp only [hz, norm_div, hπ, toAdd_ofAdd]
    by_cases h0 : t mm = 0
    · exact absurd h0 (ht0 mm)
    · rw [Real.exp_log (norm_pos_iff.2 h0), div_self (norm_ne_zero_iff.2 h0)]

theorem isOrthonormalPBasis_comp_equiv {E : Type u} [NormedField E] {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ]
    [DecidableEq τ] (e : τ ≃ σ) (u : σ → E) (h : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (u ∘ e) := by
  let Φ : (τ → Fin p) ≃ (σ → Fin p) := e.arrowCongr (Equiv.refl _)
  have hm : ∀ J : τ → Fin p, (∏ s, (u ∘ e) s ^ (J s : ℕ)) = ∏ s, u s ^ (Φ J s : ℕ) := by
    intro J
    refine Fintype.prod_equiv e _ _ fun s => ?_
    simp [Φ, Equiv.arrowCongr_apply]
  refine ⟨fun x => ?_, fun a J => ⟨?_, fun s => h.2 (fun _ => 0) (fun _ => 0) |>.2 (e s)⟩⟩
  · obtain ⟨b, hb⟩ := h.1 x
    refine ⟨fun J => b (Φ J), ?_⟩
    rw [hb]
    refine (Fintype.sum_equiv Φ _ _ fun J => ?_).symm
    rw [hm]
  · have e1 : ∑ I, (∏ s, (u ∘ e) s ^ (I s : ℕ)) * a I ^ p = ∑ I, (∏ s, u s ^ (I s : ℕ)) * a (Φ.symm I) ^ p := by
      refine Fintype.sum_equiv Φ _ _ fun J => ?_
      rw [hm, Equiv.symm_apply_apply]
    rw [e1]
    have := (h.2 (fun I => a (Φ.symm I)) (Φ J)).1
    rwa [Equiv.symm_apply_apply] at this

theorem isOrthonormalPBasis_sumElim_fin_zero {E : Type u} [NormedField E] {n : ℕ} (u : Fin n → E) (h : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (b : Fin 0 → E) :
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim u b) := by
  have e : Sum.elim u b = u ∘ (Equiv.sumEmpty (Fin n) (Fin 0)) := by
    funext x
    rcases x with x | x
    · rfl
    · exact x.elim0
  rw [e]
  exact isOrthonormalPBasis_comp_equiv p _ u h

theorem isPBasis_map_ringEquiv {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) {n : ℕ} (t : Fin n → R)
    (h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (fun i => e (t i)) := by
  intro f
  obtain ⟨a, ha, hu⟩ := h (e.symm f)
  refine ⟨fun I => e (a I), ?_, fun b hb => ?_⟩
  · have := congrArg e ha
    rw [RingEquiv.apply_symm_apply] at this
    rw [this, map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp [map_prod, map_pow]
  · have h2 : e.symm f = ∑ I, (∏ i, t i ^ (I i : ℕ)) * (e.symm (b I)) ^ p := by
      rw [hb, map_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      simp [map_prod, map_pow]
    have h3 := hu (fun I => e.symm (b I)) h2
    funext I
    have := congrFun h3 I
    rw [← this, RingEquiv.apply_symm_apply]

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

theorem mem_valuationSubring_iff_norm_le_one {x : E} : x ∈ (NormedField.valuation (K := E)).valuationSubring ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe]
  simp

theorem exists_isReduction_C_of_norm_eq_one {m : ℕ} (d : E) (hd : ‖d‖ = 1) :
    ∃ db : Desingularization.NonarchimedeanAnalysis.NormResidueField E, db ≠ 0 ∧ Desingularization.NonarchimedeanAnalysis.IsReduction (MvPowerSeries.C d : MvPowerSeries (Fin m) E) (MvPolynomial.C db) := by
  have hd0 : d ≠ 0 := fun h => by rw [h, norm_zero] at hd; exact zero_ne_one hd
  let a : (NormedField.valuation (K := E)).valuationSubring := ⟨d, mem_valuationSubring_iff_norm_le_one.2 hd.le⟩
  let b : (NormedField.valuation (K := E)).valuationSubring := ⟨d⁻¹, mem_valuationSubring_iff_norm_le_one.2 (by rw [norm_inv, hd, inv_one])⟩
  have hu : IsUnit a := ⟨⟨a, b, Subtype.ext (mul_inv_cancel₀ hd0), Subtype.ext (inv_mul_cancel₀ hd0)⟩, rfl⟩
  refine ⟨IsLocalRing.residue _ a, (IsLocalRing.residue_ne_zero_iff_isUnit a).2 hu, fun I => ?_⟩
  by_cases hI : I = 0
  · subst hI
    exact ⟨a, by simp [a], by simp⟩
  · exact ⟨0, by simp [MvPowerSeries.coeff_C, hI], by simp [MvPolynomial.coeff_C, Ne.symm hI]⟩

end

section
variable (p : ℕ) [Fact p.Prime]

theorem exists_pow_eq_of_mem_closure_range_units {N : Type u} [Field N] [CharP N p] (π : Multiplicative ℝ →* Nˣ) :
    ∀ x ∈ Subfield.closure (Set.range fun a => ((π a : Nˣ) : N)),
      ∃ y ∈ Subfield.closure (Set.range fun a => ((π a : Nˣ) : N)), y ^ p = x := by
  set S := Subfield.closure (Set.range fun a => ((π a : Nˣ) : N))
  have hle : S ≤ S.map (frobenius N p) := by
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨a, rfl⟩
    refine ⟨((π (Multiplicative.ofAdd (Multiplicative.toAdd a / p)) : Nˣ) : N),
      Subfield.subset_closure ⟨_, rfl⟩, ?_⟩
    rw [frobenius_def, ← Units.val_pow_eq_pow_val, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]
    have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    congr 3
    field_simp
    rfl
  intro x hx
  obtain ⟨y, hy, hyx⟩ := hle hx
  exact ⟨y, hy, by rw [← hyx, frobenius_def]⟩

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.WeightedFrameDistance

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AdditivePolynomials Desingularization.PowerSeriesHomomorphisms Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

def GaussExtensionIsometricEmbedding : Prop :=
  ∀ (A B : Type u) [NormedField A] [IsUltrametricDist A] [NormedField B] [IsUltrametricDist B] [CompleteSpace B]
    (K : Subfield A) (πA : Multiplicative ℝ →* Aˣ) (πB : Multiplicative ℝ →* Bˣ) (σ : K →+* B),
    (∀ x, ‖σ x‖ = ‖(x : A)‖) →
    (∀ a, ‖((πA a : Aˣ) : A)‖ = Real.exp (Multiplicative.toAdd a)) →
    (∀ a, ‖((πB a : Bˣ) : B)‖ = Real.exp (Multiplicative.toAdd a)) →
    IsGaussSection K πA → IsGaussSection σ.fieldRange πB →
    ∃ f : (K ⊔ Subfield.closure (Set.range fun a => ((πA a : Aˣ) : A))).topologicalClosure →+* B,
      ∀ y, ‖f y‖ = ‖(y : A)‖ ∧ (∀ x : K, (y : A) = x → f y = σ x) ∧
        ∀ a, (y : A) = ((πA a : Aˣ) : A) → f y = ((πB a : Bˣ) : B)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.WeightedFrameDistance
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AdditivePolynomials Desingularization.PowerSeriesHomomorphisms Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

variable (p : ℕ) [Fact p.Prime]

theorem ne_zero_of_isPBasis {N : Type u} [Field N] {n : ℕ} (t : Fin n → N) (h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) (a : Fin n) : t a ≠ 0 := by
  intro h0
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  let I0 : Fin n → Fin p := Function.update 0 a ⟨1, hp⟩
  obtain ⟨c, _, hu⟩ := h 0
  have h1 : (0 : N) = ∑ I : Fin n → Fin p, (∏ i, t i ^ (I i : ℕ)) * (0 : N) ^ p := by simp [(Fact.out : p.Prime).ne_zero]
  have h2 : (0 : N) = ∑ I : Fin n → Fin p, (∏ i, t i ^ (I i : ℕ)) * (if I = I0 then (1 : N) else 0) ^ p := by
    rw [Finset.sum_eq_single I0]
    · simp only [if_pos rfl, one_pow, mul_one]
      have hI : (I0 a : ℕ) = 1 := by simp [I0]
      rw [Finset.prod_eq_zero (Finset.mem_univ a) (by rw [hI, pow_one, h0])]
      simp
    · intro b _ hb; simp [hb, (Fact.out : p.Prime).ne_zero]
    · simp
  have e1 := hu _ h1
  have e2 := hu _ h2
  have := congrFun (e2.trans e1.symm) I0
  simp at this

theorem det_eq_one_of_lower_unitriangular {E : Type u} [Field E] {m : ℕ} (X : Matrix (Fin m) (Fin m) E) (h1 : ∀ a, X a a = 1)
    (h2 : ∀ a l, a < l → X a l = 0) : X.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular X (fun i j hij => h2 i j hij)]
  simp [h1]

theorem isUnit_det_of_lowerTriangular {E : Type u} [Field E] {m : ℕ} (X : Matrix (Fin m) (Fin m) E) (h1 : ∀ a, X a a ≠ 0)
    (h2 : ∀ a l, a < l → X a l = 0) : IsUnit X.det := by
  rw [Matrix.det_of_isLowerTriangular X (fun i j hij => h2 i j hij)]
  exact isUnit_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun a _ => h1 a)


theorem charP_of_ringHom {R S : Type u} [Field R] [Field S] (f : R →+* S) [CharP S p] : CharP R p :=
  ⟨fun x => by rw [← CharP.cast_eq_zero_iff S p x, ← map_natCast f x, map_eq_zero_iff f f.injective]⟩

theorem weightedClose_symm {E : Type u} [NormedField E] {m : ℕ} {c : Fin m → ℝ} {X Y : Matrix (Fin m) (Fin m) E} {ρ : ℝ}
    (h : WeightedClose c X Y ρ) : WeightedClose c Y X ρ := fun a l => ⟨(h a l).2, (h a l).1⟩

theorem weightedClose_mono {E : Type u} [NormedField E] {m : ℕ} {c : Fin m → ℝ} (hc : ∀ a, 0 < c a)
    {X Y : Matrix (Fin m) (Fin m) E} {ρ ρ' : ℝ} (h : WeightedClose c X Y ρ) (hρ : ρ ≤ ρ') : WeightedClose c X Y ρ' := by
  intro a l
  have hw : 0 ≤ c a / c l := (div_pos (hc a) (hc l)).le
  exact ⟨(h a l).1.trans (mul_le_mul_of_nonneg_right hρ hw), (h a l).2.trans (mul_le_mul_of_nonneg_right hρ hw)⟩

theorem map_monomial {R S : Type u} [Field R] [Field S] (f : R →+* S) {n : ℕ} (t : Fin n → R) (I : Fin n → Fin p) :
    f (monomial p t I) = monomial p (fun i => f (t i)) I := by
  simp [monomial, map_prod, map_pow]

theorem map_intMonomial {R S : Type u} [Field R] [Field S] (f : R →+* S) {r : ℕ} (x : Fin r → R) (b : Fin r → ℤ) :
    f (intMonomial x b) = intMonomial (fun l => f (x l)) b := by
  simp [intMonomial, map_prod, map_zpow₀]

theorem norm_monomial_mul_le_norm_sum_map_of_isometry {R S : Type u} [NormedField R] [NormedField S] (f : R →+* S) (hf : ∀ x, ‖f x‖ = ‖x‖) {n : ℕ}
    (t : Fin n → R)
    (horth : ∀ (c : (Fin n → Fin p) → R) J, ‖monomial p t J‖ * ‖c J‖ ^ p ≤ ‖∑ I, monomial p t I * c I ^ p‖)
    (c : (Fin n → Fin p) → S) (hc : ∀ I, ∃ y, f y = c I) (J : Fin n → Fin p) :
    ‖monomial p (fun i => f (t i)) J‖ * ‖c J‖ ^ p ≤ ‖∑ I, monomial p (fun i => f (t i)) I * c I ^ p‖ := by
  choose y hy using hc
  have e : ∑ I, monomial p (fun i => f (t i)) I * c I ^ p = f (∑ I, monomial p t I * y I ^ p) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [map_mul, map_pow, map_monomial, hy]
  rw [e, hf, ← map_monomial, hf, ← hy J, hf]
  exact horth y J

theorem exists_one_add_inv_succ_le (s : ℝ) (hs : 1 < s) : ∃ k : ℕ, ∀ k' : ℕ, k ≤ k' → 1 + 1 / ((k' : ℝ) + 1) ≤ s := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < s - 1 by linarith)
  refine ⟨k, fun k' hk' => ?_⟩
  have : 1 / ((k' : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk' 1)
  linarith

theorem totalDegreeBounded_image_map {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) {m : ℕ} (I : Set (MvPolynomial (Fin m) R))
    (h : TotalDegreeBounded I) : TotalDegreeBounded (MvPolynomial.map f '' I) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, ?_⟩
  rintro _ ⟨G, hG, rfl⟩
  exact (Finset.sup_mono (MvPolynomial.support_map_subset f G)).trans (hN G hG)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.WeightedFrameDistance

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.WeightedFrameDistance
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AdditivePolynomials Desingularization.PowerSeriesHomomorphisms Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

variable (p : ℕ) [Fact p.Prime]

theorem exists_lowerTriangular_isFrameDistLE_diagonal_mul (hUnitriangularApprox : UnitriangularApproxOfPairWeightedBounds.{u} p) (hFrameLimit : WeightedFrameLimitExists.{u}) (hGaussSectionExt : ExistsGaussSectionExtension.{u}) (hOrthogonalPBasis : OrthogonalPBasisOfSphericallyCompleteImmediate.{u} p)
    (hOrthonormalPBasis : NormalizedPBasisOrthonormalInSectionClosure.{u} p) (hImm : ImmediateSectionClosureCompositum.{u}) (hNW : DistLtOneOfAdditiveSystemCompositumClosureOfGauss.{u} p) (hD : WoundFrameDescentImmediate.{u} p) (hTriangularFrame : ExistsAmalgamationOrthoPBasis.{u} p)
    (hWoundTransfer : WoundnessTransfer.{u} p) (hFrameReductionDiag : FrameReductionDiagonalMulEq.{u}) (hWD : IsWoundLinearSubstDiagonalIff.{u}) (hGaussExtIsometric : GaussExtensionIsometricEmbedding.{u})
    {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] [CharP E p]
    (K₂ : Subfield E) (hK₂ : IsClosed (K₂ : Set E))
    (π : Multiplicative ℝ →* Eˣ) (hπn : ∀ a, ‖((π a : Eˣ) : E)‖ = Real.exp (Multiplicative.toAdd a))
    (hG : IsGaussSection K₂ π)
    {n : ℕ} (t : Fin n → K₂) (htPB : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t)
    (htO : ∀ (c : (Fin n → Fin p) → K₂) (J : Fin n → Fin p),
      ‖monomial p t J‖ * ‖c J‖ ^ p ≤ ‖∑ I, monomial p t I * c I ^ p‖)
    (htPB' : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (fun i => (t i : E)))
    (htO' : ∀ (c : (Fin n → Fin p) → E) (J : Fin n → Fin p),
      ‖monomial p (fun i => (t i : E)) J‖ * ‖c J‖ ^ p ≤ ‖∑ I, monomial p (fun i => (t i : E)) I * c I ^ p‖)
    {m : ℕ} (A : Matrix (Fin m) (Fin m) E) (hAd : ∀ a, A a a ≠ 0) (hAt : ∀ a l, a < l → A a l = 0)
    (hZC : ForallIsometricEmbeddingPairs K₂ (fun _ _ ι₁ ι₂ => PairAgreesWithWeightedTransition (fun _ : Fin 0 => (0 : E)) (fun a => ‖A a a‖⁻¹)
      (Matrix.of fun a l => (A a a)⁻¹ * A a l) ι₁ ι₂))
    (F' : Subfield E) (r : ℕ) (x'' : Fin r → E) (hF'K : F' ≤ K₂) (hx'' : ∀ l, x'' l ∈ K₂)
    (hF'1 : ∀ f ∈ F', f ≠ 0 → ‖f‖ = 1)
    (hmax : ∀ (N : ℕ) (f : Fin N → F') (b : Fin N → Fin r → ℤ), Function.Injective b →
      ‖∑ i, (f i : E) * intMonomial x'' (b i)‖ = ⨆ i, ‖(f i : E)‖ * ‖intMonomial x'' (b i)‖)
    (hinj : ∀ b : Fin r → ℤ, ‖intMonomial x'' b‖ = 1 → b = 0)
    (hdens : ∀ y ∈ K₂, ∀ ε > 0, ∃ z ∈ Subfield.closure ((F' : Set E) ∪ Set.range x''), ‖y - z‖ < ε)
    (I₂ : Set (MvPolynomial (Fin m) K₂)) (hI₂ : TotalDegreeBounded I₂)
    (hWd : IsWound (frameReduction A (MvPolynomial.map K₂.subtype '' I₂))) :
    ∃ A'' : Matrix (Fin m) (Fin m) E,
      (∀ a l, A'' a l ∈ (K₂ ⊔ Subfield.closure (Set.range fun a => ((π a : Eˣ) : E))).topologicalClosure) ∧
      (∀ a l, a < l → A'' a l = 0) ∧
      (∀ a, A'' a a = ((π (Multiplicative.ofAdd (Real.log ‖A a a‖)) : Eˣ) : E)) ∧
      IsFrameDistLE A'' (Matrix.diagonal (fun a => ((π (Multiplicative.ofAdd (Real.log ‖A a a‖)) : Eˣ) : E) * (A a a)⁻¹) * A)
        1 := by
  classical
  set c : Fin m → ℝ := fun a => ‖A a a‖⁻¹ with hc_def
  have hc : ∀ a, 0 < c a := fun a => inv_pos.2 (norm_pos_iff.2 (hAd a))
  set mm : Matrix (Fin m) (Fin m) E := Matrix.of fun a l => (A a a)⁻¹ * A a l with hmm_def
  have hmmd : ∀ a, mm a a = 1 := fun a => by simp [hmm_def, inv_mul_cancel₀ (hAd a)]
  have hmmt : ∀ a l, a < l → mm a l = 0 := fun a l h => by simp [hmm_def, hAt a l h]
  have : CharP K₂ p := charP_of_ringHom p K₂.subtype
  have : CompleteSpace K₂ := hK₂.isComplete.completeSpace_coe
  have ht0 : ∀ a, (t a : E) ≠ 0 := fun a => ne_zero_of_isPBasis p _ htPB' a
  have hρ₁ : ∀ k : ℕ, 1 < 1 + 1 / ((k : ℝ) + 1) := fun k => by
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have hρ₁a : ∀ k k' : ℕ, k ≤ k' → 1 + 1 / ((k' : ℝ) + 1) ≤ 1 + 1 / ((k : ℝ) + 1) := fun k k' h => by
    have : 1 / ((k' : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)
    linarith
  have hFI' := fun k : ℕ => hUnitriangularApprox E K₂ n m t c mm hK₂ htPB htPB' htO' hc hmmd hmmt hZC _ (hρ₁ k)
  choose mm1 hmm1K hmm1d hmm1t hmm1b using hFI'
  have hW1 : ∀ k, WeightedClose c (mm1 k) mm (1 + 1 / ((k : ℝ) + 1)) := hmm1b
  let mmK : ℕ → Matrix (Fin m) (Fin m) K₂ := fun k => Matrix.of fun a l => ⟨mm1 k a l, hmm1K k a l⟩
  have hmmK : ∀ k, (mmK k).map K₂.subtype = mm1 k := fun k => by ext a l; rfl
  have hmmKd : ∀ k a, mmK k a a = 1 := fun k a => Subtype.ext (hmm1d k a)
  have hmmKt : ∀ k a l, a < l → mmK k a l = 0 := fun k a l h => Subtype.ext (hmm1t k a l h)
  have hsub : ∀ x : K₂, ‖K₂.subtype x‖ = ‖x‖ := fun x => rfl
  have hmmu : IsUnit mm.det := by rw [det_eq_one_of_lower_unitriangular mm hmmd hmmt]; exact isUnit_one
  have hWk : ∀ k k', k ≤ k' → WeightedClose c (mmK k) (mmK k') ((1 + 1 / ((k : ℝ) + 1)) ^ 2) := by
    intro k k' h
    rw [← weightedClose_map_iff K₂.subtype hsub, hmmK, hmmK, sq]
    have h2 := weightedClose_trans c hc (by linarith [hρ₁ k]) (by linarith [hρ₁ k']) hmmu (hW1 k) (weightedClose_symm (hW1 k'))
    exact weightedClose_mono hc h2 (mul_le_mul_of_nonneg_left (hρ₁a k k' h) (by linarith [hρ₁ k]))
  obtain ⟨M, _, _, _, hMsph, hMimm⟩ := existsMaximalImmediate.{u} K₂
  let φ : K₂ →+* M := algebraMap K₂ M
  have hφ : ∀ x, ‖φ x‖ = ‖x‖ := fun x => norm_algebraMap' M x
  have : CharP M p := charP_of_injective_algebraMap (algebraMap K₂ M).injective p
  have : CompleteSpace M := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hMsph
  obtain ⟨B, hBf, hBlim⟩ := hFrameLimit M m c (fun _ => (1 : M)) (fun k => (mmK k).map φ)
    (fun k => (1 + 1 / ((k : ℝ) + 1)) ^ 2) hMsph hc (fun _ => one_ne_zero)
    (fun k => ⟨fun a => by simp [hmmKd k a], fun a l h => by simp [hmmKt k a l h], fun _ _ => Subfield.mem_top _⟩)
    (fun k k' h => pow_le_pow_left₀ (by linarith [hρ₁ k']) (hρ₁a k k' h) 2)
    (fun k => one_le_pow₀ (hρ₁ k).le)
    (fun r hr => by
      obtain ⟨k, hk⟩ := exists_one_add_inv_succ_le (Real.sqrt r) (by rw [Real.lt_sqrt zero_le_one]; simpa using hr)
      refine ⟨k, ?_⟩
      calc (1 + 1 / ((k : ℝ) + 1)) ^ 2 ≤ Real.sqrt r ^ 2 :=
            pow_le_pow_left₀ (by linarith [hρ₁ k]) (hk k le_rfl) 2
        _ = r := Real.sq_sqrt (by linarith))
    (fun k k' a l h => (weightedClose_map_iff φ hφ c).2 (hWk k k' h) a l)
  have hBlim' : ∀ s, 1 < s → ∃ k₀, ∀ k, k₀ ≤ k → WeightedClose c ((mmK k).map φ) B s := hBlim

  obtain ⟨MT, _, _, _, ι, πT, hιn, hπTn, hGT, hdensT⟩ := hGaussSectionExt M
  letI : Algebra M MT := ι.toAlgebra
  have : CharP MT p := charP_of_injective_algebraMap ι.injective p
  let ψ : K₂ →+* MT := ι.comp φ
  have hψ : ∀ x, ‖ψ x‖ = ‖x‖ := fun x => by
    show ‖ι (φ x)‖ = ‖x‖
    rw [hιn, hφ]
  set K2T : Subfield MT := ψ.fieldRange with hK2T_def
  set MM : Subfield MT := ι.fieldRange with hMM_def
  set K1T : Subfield MT := (K2T ⊔ Subfield.closure (Set.range fun a => ((πT a : MTˣ) : MT))).topologicalClosure
    with hK1T_def
  have hK2Tc : IsClosed (K2T : Set MT) := by
    rw [hK2T_def, RingHom.coe_fieldRange]
    exact (AddMonoidHomClass.isometry_of_norm ψ hψ).isUniformInducing.isComplete_range.isClosed
  have hMMc : IsClosed (MM : Set MT) := by
    rw [hMM_def, RingHom.coe_fieldRange]
    exact (AddMonoidHomClass.isometry_of_norm ι hιn).isUniformInducing.isComplete_range.isClosed
  have hKM : K2T ≤ MM := by
    rintro _ ⟨x, rfl⟩
    exact ⟨φ x, rfl⟩
  have hS1K1 : (K2T ⊔ Subfield.closure (Set.range fun a => ((πT a : MTˣ) : MT))) ≤ K1T :=
    Subfield.le_topologicalClosure _
  have hK2K1 : K2T ≤ K1T := le_sup_left.trans hS1K1
  have hπK1 : ∀ a, ((πT a : MTˣ) : MT) ∈ K1T := fun a =>
    hS1K1 (le_sup_right (a := K2T) (Subfield.subset_closure ⟨a, rfl⟩))
  have hψK1 : ∀ x, ψ x ∈ K1T := fun x => hK2K1 ⟨x, rfl⟩
  have hK1Tc : IsClosed (K1T : Set MT) := Subfield.isClosed_topologicalClosure _
  have : CompleteSpace MT := inferInstance
  have himmMM : ∀ x ∈ MM, x ≠ 0 → ∃ c ∈ K2T, ‖x - c‖ < ‖x‖ := by
    rintro _ ⟨y, rfl⟩ hy
    have hy0 : y ≠ 0 := fun h => hy (by rw [h, map_zero])
    obtain ⟨c0, hc0⟩ := hMimm y hy0
    refine ⟨ψ c0, ⟨c0, rfl⟩, ?_⟩
    show ‖ι y - ι (φ c0)‖ < ‖ι y‖
    rw [← map_sub, hιn, hιn]
    exact hc0
  have himmT : ∀ x : MT, x ≠ 0 → ∃ c ∈ K1T, ‖x - c‖ < ‖x‖ := fun x hx =>
    hImm MT K2T MM πT hKM himmMM hπTn hGT x (Metric.mem_closure_iff.2 fun ε hε => by
      obtain ⟨z, hz, hxz⟩ := hdensT x ε hε
      exact ⟨z, hz, by rwa [dist_eq_norm]⟩) hx

  let e2 : K₂ ≃+* K2T := ψ.rangeRestrictFieldEquiv
  have he2 : ∀ x : K₂, ((e2 x : K2T) : MT) = ψ x := fun x => rfl
  let tT : Fin n → K2T := fun a => e2 (t a)
  have htT : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p tT := isPBasis_map_ringEquiv p e2 t htPB
  have hψ0 : ∀ a, ψ (t a) ≠ 0 := fun a h => ht0 a (by
    have := hψ (t a); rw [h, norm_zero] at this; exact norm_eq_zero.1 this.symm)
  have htTo : ∀ (c : (Fin n → Fin p) → K2T) (J : Fin n → Fin p),
      ‖monomial p (fun i => (tT i : MT)) J‖ * ‖(c J : MT)‖ ^ p ≤
        ‖∑ I, monomial p (fun i => (tT i : MT)) I * (c I : MT) ^ p‖ :=
    fun c J => norm_monomial_mul_le_norm_sum_map_of_isometry p ψ hψ t htO (fun I => (c I : MT)) (fun I => RingHom.mem_fieldRange.1 (c I).2) J
  obtain ⟨hMPB1, hMPB2⟩ := hOrthogonalPBasis MT K2T MM n tT hKM hK2Tc htT (fun a => hψ0 a) htTo himmMM
    (Desingularization.LogResolution.DeckTransformations.CoefficientMaps.sphericallyComplete_fieldRange ι hιn hMsph)
  have hzT := hOrthonormalPBasis MT MM πT n (fun a => (⟨(tT a : MT), hKM (tT a).2⟩ : MM)) hMMc hMPB1 (fun a => hψ0 a) hMPB2
    hπTn hGT hdensT
  set zT : Fin n → MT := fun a => ψ (t a) / ((πT (Multiplicative.ofAdd (Real.log ‖(t a : E)‖)) : MTˣ) : MT)
    with hzT_def
  have hzT' : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p zT := by
    convert hzT using 2 with a
    simp only [hzT_def]
    rw [show ((⟨(tT a : MT), hKM (tT a).2⟩ : MM) : MT) = ψ (t a) from rfl, hψ]
    rfl
  have : CompleteSpace K1T := hK1Tc.isComplete.completeSpace_coe
  have : CharP K1T p := charP_of_ringHom p K1T.subtype
  set N1 : Subfield K1T := K2T.comap K1T.subtype with hN1_def
  have hN1c : IsClosed (N1 : Set K1T) := hK2Tc.preimage continuous_subtype_val
  let ψK : K₂ →+* K1T := ψ.codRestrict K1T hψK1
  have hψK : ∀ x, ‖ψK x‖ = ‖x‖ := fun x => hψ x
  let ψN : K₂ →+* N1 := ψK.codRestrict N1 (fun x => Subfield.mem_comap.2 ⟨x, rfl⟩)
  have hψNb : Function.Bijective ψN := by
    refine ⟨ψN.injective, fun y => ?_⟩
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 (Subfield.mem_comap.1 y.2)
    exact ⟨x, Subtype.ext (Subtype.ext hx)⟩
  let eN : K₂ ≃+* N1 := RingEquiv.ofBijective ψN hψNb
  let t1 : Fin n → N1 := fun a => eN (t a)
  have ht1 : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t1 := isPBasis_map_ringEquiv p eN t htPB
  have ht1c : ∀ a, (((t1 a : N1) : K1T) : MT) = ψ (t a) := fun a => rfl
  let ρ0 : Multiplicative ℝ →* K1T :=
    { toFun := fun a => ⟨((πT a : MTˣ) : MT), hπK1 a⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp) }
  let π1 : Multiplicative ℝ →* K1Tˣ := ρ0.toHomUnits
  have hπ1 : ∀ a, (((π1 a : K1Tˣ) : K1T) : MT) = ((πT a : MTˣ) : MT) := fun a => rfl
  have hS1N : (K2T ⊔ Subfield.closure (Set.range fun a => ((πT a : MTˣ) : MT))) ≤
      (N1 ⊔ Subfield.closure (Set.range fun a => ((π1 a : K1Tˣ) : K1T))).map K1T.subtype := by
    refine sup_le (fun x hx => ⟨⟨x, hK2K1 hx⟩, le_sup_left (a := N1) (Subfield.mem_comap.2 hx), rfl⟩) ?_
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨π1 a, le_sup_right (a := N1) (Subfield.subset_closure ⟨a, rfl⟩), rfl⟩
  have hz1 := hOrthonormalPBasis K1T N1 π1 n t1 hN1c ht1 (fun a h => hψ0 a (by rw [← ht1c, h]; rfl))
    (fun c J => norm_monomial_mul_le_norm_sum_map_of_isometry p ψK hψK t htO (fun I => (c I : K1T))
      (fun I => ⟨eN.symm (c I), by
        show ((ψN (eN.symm (c I)) : N1) : K1T) = c I
        exact congrArg Subtype.val (eN.apply_symm_apply (c I))⟩) J)
    (fun a => hπTn a)
    (fun nn a γ hγ => by
      have h := hGT nn (fun i => ⟨((a i : N1) : K1T), hKM (Subfield.mem_comap.1 (a i).2)⟩) γ hγ
      show ‖((∑ i, ((a i : N1) : K1T) * ((π1 (Multiplicative.ofAdd (γ i)) : K1Tˣ) : K1T) : K1T) : MT)‖ =
        ⨆ i, ‖(((a i : N1) : K1T) : MT)‖ * Real.exp (γ i)
      push_cast
      exact h)
    (fun y ε hε => by
      obtain ⟨b, hb, hyb⟩ := Metric.mem_closure_iff.1 y.2 ε hε
      obtain ⟨w, hw, hwb⟩ := hS1N hb
      refine ⟨w, hw, ?_⟩
      have hwb' : (w : MT) = b := hwb
      show ‖(y : MT) - (w : MT)‖ < ε
      rw [hwb', ← dist_eq_norm]
      exact hyb)
  set z1 : Fin n → K1T := fun a => (t1 a : K1T) / ((π1 (Multiplicative.ofAdd (Real.log ‖(t1 a : K1T)‖)) : K1Tˣ) : K1T)
    with hz1_def
  have hz1c : ∀ a, (z1 a : MT) = zT a := by
    intro a
    simp only [hz1_def, hzT_def, Subfield.coe_div]
    rw [ht1c, hπ1]
    congr 4
    exact congrArg Real.log (hψ (t a))

  set F'2 : Subfield K₂ := F'.comap K₂.subtype with hF'2_def
  set F'T : Subfield MT := F'2.map ψ with hF'T_def
  let x2 : Fin r → K₂ := fun l => ⟨x'' l, hx'' l⟩
  let x''T : Fin r → MT := fun l => ψ (x2 l)
  have hzmonT : ∀ b, intMonomial x''T b = ψ (intMonomial x2 b) := fun b => (map_intMonomial ψ x2 b).symm
  have hzmon2 : ∀ b, ((intMonomial x2 b : K₂) : E) = intMonomial x'' b := fun b => map_intMonomial K₂.subtype x2 b
  have hNWin : DistLtOneOfAdditiveSystem p K1T := by
    refine hNW MT K2T K1T MM πT F'T r x''T hπTn ?_ ?_ (fun l => ⟨x2 l, rfl⟩) hK2Tc ?_ ?_ ?_ hKM himmMM hGT hdensT
      rfl himmT
    · rintro _ ⟨y, hy, rfl⟩ hne
      rw [hψ]
      exact hF'1 (y : E) hy (fun h => hne (by rw [show y = 0 from Subtype.ext h, map_zero]))
    · rintro _ ⟨y, _, rfl⟩
      exact ⟨y, rfl⟩
    · rintro _ ⟨y, rfl⟩ ε hε
      obtain ⟨z, hz, hyz⟩ := hdens (y : E) y.2 ε hε
      have hcl : Subfield.closure ((F' : Set E) ∪ Set.range x'') ≤
          (Subfield.closure ({w : K₂ | (w : E) ∈ F'} ∪ Set.range x2)).map K₂.subtype := by
        refine Subfield.closure_le.2 ?_
        rintro w (hw | ⟨l, rfl⟩)
        · exact ⟨⟨w, hF'K hw⟩, Subfield.subset_closure (Or.inl hw), rfl⟩
        · exact ⟨x2 l, Subfield.subset_closure (Or.inr ⟨l, rfl⟩), rfl⟩
      obtain ⟨w, hw, rfl⟩ := hcl hz
      refine ⟨ψ w, ?_, ?_⟩
      · have h1 : ψ w ∈ (Subfield.closure ({w : K₂ | (w : E) ∈ F'} ∪ Set.range x2)).map ψ := ⟨w, hw, rfl⟩
        rw [RingHom.map_field_closure] at h1
        refine Subfield.closure_mono ?_ h1
        rintro _ ⟨v, hv | ⟨l, rfl⟩, rfl⟩
        · exact Or.inl ⟨v, hv, rfl⟩
        · exact Or.inr ⟨l, rfl⟩
      · rw [← map_sub, hψ]
        exact hyz
    · intro N f b hb
      choose y hy hyf using fun i => (f i).2
      have e : ∑ i, ((f i : F'T) : MT) * intMonomial x''T (b i) = ψ (∑ i, y i * intMonomial x2 (b i)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, hyf, hzmonT]
      rw [e, hψ]
      have h := hmax N (fun i => ⟨(y i : E), hy i⟩) b hb
      have e2 : ‖∑ i, y i * intMonomial x2 (b i)‖ = ‖∑ i, (y i : E) * intMonomial x'' (b i)‖ := by
        show ‖((∑ i, y i * intMonomial x2 (b i) : K₂) : E)‖ = _
        push_cast
        simp only [hzmon2]
      rw [e2, h]
      refine congrArg iSup (funext fun i => ?_)
      rw [← hyf i, hzmonT, hψ, hψ]
      show ‖(y i : E)‖ * ‖intMonomial x'' (b i)‖ = ‖(y i : E)‖ * ‖((intMonomial x2 (b i) : K₂) : E)‖
      rw [hzmon2]
    · intro b hb
      apply hinj
      rw [hzmonT, hψ] at hb
      rw [← hzmon2]
      exact hb

  let σ : K2T →+* E := K₂.subtype.comp e2.symm.toRingHom
  have hσe : ∀ x : K₂, σ (e2 x) = x := fun x => by
    show ((e2.symm (e2 x) : K₂) : E) = x
    rw [RingEquiv.symm_apply_apply]
  have hσ : ∀ x : K2T, ‖σ x‖ = ‖(x : MT)‖ := fun x => by
    obtain ⟨y, rfl⟩ := e2.surjective x
    rw [hσe, he2, hψ]
    rfl
  have hGK2T : IsGaussSection K2T πT := fun nn a γ hγ => hGT nn (fun i => ⟨(a i : MT), hKM (a i).2⟩) γ hγ
  have hGσ : IsGaussSection σ.fieldRange π := fun nn a γ hγ => by
    have hm : ∀ i, ((a i : σ.fieldRange) : E) ∈ K₂ := fun i => by
      obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 (a i).2
      rw [← hx]
      exact (e2.symm x).2
    exact hG nn (fun i => ⟨(a i : E), hm i⟩) γ hγ
  obtain ⟨f, hf⟩ := hGaussExtIsometric MT E K2T πT π σ hσ hπTn hπn hGK2T hGσ
  have hfn : ∀ y, ‖f y‖ = ‖y‖ := fun y => (hf y).1
  have hfψ : ∀ (k : K₂) (y : K1T), (y : MT) = ψ k → f y = (k : E) := fun k y h => by
    rw [(hf y).2.1 (e2 k) (h.trans (he2 k).symm), hσe]
  have hfπ : ∀ a (y : K1T), (y : MT) = ((πT a : MTˣ) : MT) → f y = ((π a : Eˣ) : E) := fun a y h =>
    (hf y).2.2 a h
  set zE : Fin n → E := fun a => (t a : E) / ((π (Multiplicative.ofAdd (Real.log ‖(t a : E)‖)) : Eˣ) : E)
    with hzE_def
  have hfz : ∀ a, f (z1 a) = zE a := by
    intro a
    simp only [hz1_def, hzE_def, map_div₀]
    rw [hfψ (t a) _ (ht1c a), hfπ _ _ (hπ1 _)]
    congr 4
    exact congrArg Real.log (hψ (t a))
  have hzE : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p zE := isOrthonormalPBasis_div_section_of_orthogonal p (fun i => (t i : E)) π hπn ht0
    (fun x => (htPB' x).exists) htO'
  obtain ⟨S, _, _, _, f', g', hf', hg', hcomp, hzS⟩ := hTriangularFrame K1T E MT f K1T.subtype n z1
    (fun x => ⟨hfn x, rfl⟩) hz1 (by simpa only [hfz] using hzE) (by
      have : (fun s => K1T.subtype (z1 s)) = zT := funext hz1c
      rw [this]; exact hzT')
  have : CharP S p := by
    letI : Algebra MT S := g'.toAlgebra
    exact charP_of_injective_algebraMap g'.injective p
  have hcp : ∀ y : K1T, f' (f y) = g' (y : MT) := fun y => RingHom.congr_fun hcomp y
  have hfgk : ∀ k : K₂, f' (k : E) = g' (ψ k) := fun k => by
    rw [← hfψ k (ψK k) rfl, hcp]; rfl
  have hfgπ : ∀ a, f' ((π a : Eˣ) : E) = g' ((πT a : MTˣ) : MT) := fun a => by
    rw [← hfπ a (ρ0 a) rfl, hcp]; rfl
  have hfgz : ∀ s, f' (zE s) = g' (zT s) := fun s => by
    rw [← hfz s, hcp, hz1c]
  have hzS' : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => f' (zE s)) := by simpa only [hfz] using hzS

  set πE : Fin m → E := fun a => ((π (Multiplicative.ofAdd (Real.log ‖A a a‖)) : Eˣ) : E) with hπE_def
  set D : Fin m → MT := fun a => ((πT (Multiplicative.ofAdd (Real.log ‖A a a‖)) : MTˣ) : MT) with hD_def
  have hπEn : ∀ a, ‖πE a‖ = (c a)⁻¹ := fun a => by
    simp only [hπE_def, hc_def, hπn, toAdd_ofAdd, inv_inv]
    exact Real.exp_log (norm_pos_iff.2 (hAd a))
  have hDn : ∀ a, ‖D a‖ = (c a)⁻¹ := fun a => by
    simp only [hD_def, hc_def, hπTn, toAdd_ofAdd, inv_inv]
    exact Real.exp_log (norm_pos_iff.2 (hAd a))
  set Api : Matrix (Fin m) (Fin m) E := Matrix.diagonal (fun a => πE a * (A a a)⁻¹) * A with hApi_def
  have hApi : Api = Matrix.diagonal πE * mm := by
    ext a l
    simp only [hApi_def, hmm_def, Matrix.diagonal_mul, Matrix.of_apply]
    ring
  set A'T : Matrix (Fin m) (Fin m) MT := Matrix.diagonal D * B.map ι with hA'T_def
  have hA'Td : ∀ a, A'T a a = D a := fun a => by
    simp [hA'T_def, Matrix.diagonal_mul, hBf.1 a]
  have hA'Tt : ∀ a l, a < l → A'T a l = 0 := fun a l h => by
    simp [hA'T_def, Matrix.diagonal_mul, hBf.2.1 a l h]
  have hApid : ∀ a, Api a a = πE a := fun a => by
    simp only [hApi_def, Matrix.diagonal_mul]
    field_simp [hAd a]
  have hApit : ∀ a l, a < l → Api a l = 0 := fun a l h => by
    simp [hApi_def, Matrix.diagonal_mul, hAt a l h]
  set DS : Fin m → S := fun a => f' (πE a) with hDS_def
  have hDSg : ∀ a, g' (D a) = DS a := fun a => (hfgπ _).symm
  have hDSn : ∀ a, ‖DS a‖ = (c a)⁻¹ := fun a => by rw [hDS_def]; simp only; rw [hf', hπEn]
  have hApiS : Api.map f' = Matrix.diagonal DS * mm.map f' := by
    rw [hApi, Matrix.map_mul, Matrix.diagonal_map (map_zero f')]
  have hA'TS : A'T.map g' = Matrix.diagonal DS * B.map (g'.comp ι) := by
    rw [hA'T_def, Matrix.map_mul, Matrix.diagonal_map (map_zero g'), Matrix.map_map]
    congr 1
    exact congrArg Matrix.diagonal (funext hDSg)
  have hWeightedClose : WeightedClose c (mm.map f') (B.map (g'.comp ι)) 1 := by
    refine weightedClose_one_of_forall_one_lt c hc fun ρ hρ => ?_
    have hs : 1 < Real.sqrt ρ := by rw [Real.lt_sqrt zero_le_one]; simpa using hρ
    obtain ⟨k₀, hk₀⟩ := hBlim' _ hs
    obtain ⟨k₁, hk₁⟩ := exists_one_add_inv_succ_le _ hs
    set k := max k₀ k₁
    have h1 : WeightedClose c (mm.map f') ((mmK k).map (g'.comp ψ)) (1 + 1 / ((k : ℝ) + 1)) := by
      have e : (mmK k).map (g'.comp ψ) = (mm1 k).map f' := by
        rw [← hmmK, Matrix.map_map]
        congr 1
        funext x
        exact (hfgk x).symm
      rw [e, weightedClose_map_iff f' hf']
      exact weightedClose_symm (hW1 k)
    have h2 : WeightedClose c ((mmK k).map (g'.comp ψ)) (B.map (g'.comp ι)) (Real.sqrt ρ) := by
      have e : (mmK k).map (g'.comp ψ) = ((mmK k).map φ).map (g'.comp ι) := by
        rw [Matrix.map_map]; rfl
      rw [e, weightedClose_map_iff (g'.comp ι) (fun x => by simp [hg', hιn])]
      exact hk₀ k (le_max_left _ _)
    have hu : IsUnit ((mmK k).map (g'.comp ψ)).det := by
      rw [det_eq_one_of_lower_unitriangular _ (fun a => by simp [hmmKd k a]) (fun a l h => by simp [hmmKt k a l h])]
      exact isUnit_one
    have h3 := weightedClose_trans c hc (by linarith [hρ₁ k]) (Real.sqrt_nonneg ρ) hu h1 h2
    refine weightedClose_mono hc h3 ?_
    calc (1 + 1 / ((k : ℝ) + 1)) * Real.sqrt ρ ≤ Real.sqrt ρ * Real.sqrt ρ :=
          mul_le_mul_of_nonneg_right (hk₁ k (le_max_right _ _)) (Real.sqrt_nonneg ρ)
      _ = ρ := Real.mul_self_sqrt (by linarith)
  have hWithinS : IsFrameDistLE (Api.map f') (A'T.map g') 1 := by
    rw [hApiS, hA'TS]
    exact isFrameDistLE_diagonal_mul_of_weightedClose c hc DS hDSn hWeightedClose

  set IE : Set (MvPolynomial (Fin m) E) := MvPolynomial.map K₂.subtype '' I₂ with hIE_def
  set IT : Set (MvPolynomial (Fin m) MT) := MvPolynomial.map ψ '' I₂ with hIT_def
  have hdn : ∀ a, ‖πE a * (A a a)⁻¹‖ = 1 := fun a => by
    rw [norm_mul, norm_inv, hπEn, hc_def]; simp only
    rw [inv_inv, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hAd a))]
  choose db hdb0 hdbR using fun a => exists_isReduction_C_of_norm_eq_one (m := m) (πE a * (A a a)⁻¹) (hdn a)
  have hW0 : IsWound (frameReduction Api IE) := by
    rw [hApi_def, hFrameReductionDiag E m A IE _ db hdn hdbR]
    exact (hWD (Desingularization.NonarchimedeanAnalysis.NormResidueField E) m (fun a => (db a)⁻¹) (fun a => inv_ne_zero (hdb0 a)) (frameReduction A IE)).1 hWd
  have hset : MvPolynomial.map g' '' IT = MvPolynomial.map f' '' IE := by
    rw [hIT_def, hIE_def, Set.image_image, Set.image_image]
    refine Set.image_congr fun G _ => ?_
    rw [MvPolynomial.map_map, MvPolynomial.map_map]
    exact congrArg (fun h => MvPolynomial.map h G) (RingHom.ext fun k => (hfgk k).symm)
  have hIEb : TotalDegreeBounded IE := totalDegreeBounded_image_map K₂.subtype I₂ hI₂
  have hITb : TotalDegreeBounded IT := totalDegreeBounded_image_map ψ I₂ hI₂
  have hW1' := ((hWoundTransfer.1 E S f' n 0 m zE Fin.elim0 Api IE hf' hzE (isOrthonormalPBasis_sumElim_fin_zero p _ hzS' _)
    (fun a => by rw [hApid]; exact Units.ne_zero _) hApit hIEb).1 hW0)
  have hW2' := (hWoundTransfer.2 S n m (fun s => f' (zE s)) DS (Api.map f') (A'T.map g') (MvPolynomial.map f' '' IE) hzS'
    (fun a => by rw [hDS_def]; simp only; rw [map_ne_zero]; exact Units.ne_zero _)
    ⟨fun a => by rw [Matrix.map_apply, hApid], fun a l h => by simp [hApit a l h], fun _ _ => Subfield.mem_top _⟩
    ⟨fun a => by simp [hA'Td, hDSg], fun a l h => by simp [hA'Tt a l h], fun _ _ => Subfield.mem_top _⟩
    hWithinS (totalDegreeBounded_image_map f' IE hIEb)).1 hW1'
  have hA'Td0 : ∀ a, A'T a a ≠ 0 := fun a => by rw [hA'Td]; exact Units.ne_zero _
  have hWT' : IsWound (frameReduction A'T IT) := by
    refine (hWoundTransfer.1 MT S g' n 0 m zT Fin.elim0 A'T IT hg' hzT' ?_ hA'Td0 hA'Tt hITb).2 ?_
    · have : (fun s => g' (zT s)) = fun s => f' (zE s) := funext fun s => (hfgz s).symm
      exact isOrthonormalPBasis_sumElim_fin_zero p _ (by rw [this]; exact hzS') _
    · rw [hset]; exact hW2'

  let FrT : PerfectPBasisTriangularFrame p MT :=
    { P := Subfield.closure (Set.range fun a => ((πT a : MTˣ) : MT))
      perf := exists_pow_eq_of_mem_closure_range_units p πT
      onto := fun ρ hρ => by
        rcases hρ.lt_or_eq with h | h
        · refine ⟨((πT (Multiplicative.ofAdd (Real.log ρ)) : MTˣ) : MT), Subfield.subset_closure ⟨_, rfl⟩, ?_⟩
          rw [hπTn, toAdd_ofAdd, Real.exp_log h]
        · exact ⟨0, zero_mem _, by rw [norm_zero, h]⟩
      j := n
      u := zT
      opb := hzT'
      B := K2T
      m := m
      M := A'T
      diag := fun a => ⟨by rw [hA'Td]; exact Subfield.subset_closure ⟨_, rfl⟩, hA'Td0 a⟩
      tri := hA'Tt
      I := IT
      rat := by
        rintro _ ⟨G, _, rfl⟩ α
        rw [MvPolynomial.coeff_map]
        exact ⟨_, rfl⟩
      deg := hITb }
  have happrox : ∀ ρ : ℝ, 1 < ρ → ∃ M', IsLowerTriangularOver K1T (fun a => FrT.M a a) M' ∧ IsFrameDistLE M' FrT.M ρ := by
    intro ρ hρ
    obtain ⟨k₀, hk₀⟩ := hBlim' ρ hρ
    have h1 : WeightedClose c ((mmK k₀).map ψ) (B.map ι) ρ := by
      have e : (mmK k₀).map ψ = ((mmK k₀).map φ).map ι := by rw [Matrix.map_map]; rfl
      rw [e, weightedClose_map_iff ι hιn]
      exact hk₀ k₀ le_rfl
    refine ⟨Matrix.diagonal D * (mmK k₀).map ψ, ⟨fun a => ?_, fun a l h => ?_, fun a l => ?_⟩,
      isFrameDistLE_diagonal_mul_of_weightedClose c hc D hDn h1⟩
    · show _ = A'T a a
      rw [hA'Td, Matrix.diagonal_mul, Matrix.map_apply, hmmKd, map_one, mul_one]
    · rw [Matrix.diagonal_mul, Matrix.map_apply, hmmKt k₀ a l h, map_zero, mul_zero]
    · rw [Matrix.diagonal_mul, Matrix.map_apply]
      exact mul_mem (hπK1 _) (hψK1 _)
  obtain ⟨M'', hM''f, hM''w⟩ := hD MT FrT K1T z1 hK1Tc
    (Subfield.closure_le.2 (by rintro _ ⟨a, rfl⟩; exact hπK1 a)) hK2K1 hz1c hz1 himmT hNWin hWT' happrox
  refine ⟨Matrix.of fun a l => f ⟨M'' a l, hM''f.2.2 a l⟩, ?_, ?_, ?_, ?_⟩
  · intro a l
    set T1 : Subfield E := K₂ ⊔ Subfield.closure (Set.range fun a => ((π a : Eˣ) : E)) with hT1_def
    have hW : K2T ⊔ Subfield.closure (Set.range fun a => ((πT a : MTˣ) : MT)) ≤ (T1.comap f).map K1T.subtype := by
      refine sup_le (fun x hx => ?_) (Subfield.closure_le.2 ?_)
      · obtain ⟨k, rfl⟩ := RingHom.mem_fieldRange.1 hx
        refine ⟨ψK k, Subfield.mem_comap.2 ?_, rfl⟩
        rw [hfψ k (ψK k) rfl]
        exact le_sup_left (a := K₂) k.2
      · rintro _ ⟨b, rfl⟩
        refine ⟨ρ0 b, Subfield.mem_comap.2 ?_, rfl⟩
        rw [hfπ b (ρ0 b) rfl]
        exact le_sup_right (a := K₂) (Subfield.subset_closure ⟨b, rfl⟩)
    have hfc : Continuous f := (AddMonoidHomClass.isometry_of_norm f hfn).continuous
    have hsub : {y : K1T | (y : MT) ∈ K2T ⊔ Subfield.closure (Set.range fun a => ((πT a : MTˣ) : MT))} ⊆ f ⁻¹' (T1.topologicalClosure : Set E) := by
      intro y hy
      obtain ⟨y', hy', hyy⟩ := hW hy
      have : y' = y := Subtype.ext hyy
      rw [← this]
      exact Subfield.le_topologicalClosure _ (Subfield.mem_comap.1 hy')
    have hcl : closure {y : K1T | (y : MT) ∈ K2T ⊔ Subfield.closure (Set.range fun a => ((πT a : MTˣ) : MT))} ⊆ f ⁻¹' (T1.topologicalClosure : Set E) :=
      closure_minimal hsub ((Subfield.isClosed_topologicalClosure T1).preimage hfc)
    refine hcl (closure_subtype.2 ?_)
    have hsv : ((K2T ⊔ Subfield.closure (Set.range fun a => ((πT a : MTˣ) : MT)) : Subfield MT) : Set MT) ⊆
        Subtype.val '' {y : K1T | (y : MT) ∈ K2T ⊔ Subfield.closure (Set.range fun a => ((πT a : MTˣ) : MT))} :=
      fun x hx => ⟨⟨x, hS1K1 hx⟩, hx, rfl⟩
    exact closure_mono hsv (hM''f.2.2 a l)
  · intro a l h
    simp only [Matrix.of_apply]
    rw [show (⟨M'' a l, hM''f.2.2 a l⟩ : K1T) = 0 from Subtype.ext (hM''f.2.1 a l h), map_zero]
  · intro a
    simp only [Matrix.of_apply]
    refine hfπ _ _ ?_
    show M'' a a = _
    rw [hM''f.1 a]
    exact hA'Td a
  · have hA : (Matrix.of fun a l => f ⟨M'' a l, hM''f.2.2 a l⟩).map f' = M''.map g' := by
      ext a l
      simp only [Matrix.map_apply, Matrix.of_apply]
      exact hcp _
    have h1 : WeightedClose (fun _ => (1 : ℝ)) (M''.map g') (A'T.map g') 1 :=
      (weightedClose_map_iff g' hg' _).2 (isFrameDistLE_iff_weightedClose_one.1 hM''w)
    have h2 : WeightedClose (fun _ => (1 : ℝ)) (A'T.map g') (Api.map f') 1 := weightedClose_symm (isFrameDistLE_iff_weightedClose_one.1 hWithinS)
    have hu : IsUnit (A'T.map g').det :=
      isUnit_det_of_lowerTriangular _ (fun a => by rw [Matrix.map_apply]; exact (map_ne_zero g').2 (hA'Td0 a))
        (fun a l h => by rw [Matrix.map_apply, hA'Tt a l h, map_zero])
    have h3 := weightedClose_trans (fun _ => (1 : ℝ)) (fun _ => one_pos) zero_le_one zero_le_one hu h1 h2
    rw [one_mul, ← hA, weightedClose_map_iff f' hf'] at h3
    exact isFrameDistLE_iff_weightedClose_one.2 h3

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.WeightedFrameDistance

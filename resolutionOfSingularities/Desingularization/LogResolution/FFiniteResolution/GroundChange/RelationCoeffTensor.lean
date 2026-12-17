import Desingularization.LogResolution.FFiniteResolution.GroundChange.SeparablePairAgreement
import Desingularization.LogResolution.OrthonormalPBasis.TensorSpectrumFrameDistance
import Desingularization.LogResolution.FFiniteResolution.WeierstrassDivision.RestrictedSystems
import Desingularization.LogResolution.SphericallyCompleteFields.GaussNormBoundedSeries
import Desingularization.LogResolution.OrthonormalPBasis.OrthonormalPBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AdditivePolynomials Desingularization.PowerSeriesHomomorphisms Desingularization.LogResolution.AdditivePolynomials.TaylorMatrixTensor MvPowerSeries
open Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames
open scoped TensorProduct

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.EndpointPairs.EmbeddingPairWindowEstimate

variable {p : ℕ} [hp : Fact p.Prime]

theorem isOrthonormalPBasis_comp_equiv {E : Type u} [NormedField E] {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ]
    [DecidableEq τ] (e : τ ≃ σ) (u : σ → E) (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => u (e s)) := by
  have hsum : ∀ a : (σ → Fin p) → E, ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p =
      ∑ I : τ → Fin p, (∏ m, u (e m) ^ (I m : ℕ)) * a (fun s => I (e.symm s)) ^ p := by
    intro a
    refine (Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl (Fin p))).symm _ _ fun I => ?_)
    simp only [Equiv.arrowCongr_symm, Equiv.arrowCongr_apply, Equiv.symm_symm, Equiv.refl_symm,
      Equiv.coe_refl, Function.comp_apply, id]
    congr 1
    · exact (Fintype.prod_equiv e _ _ fun m => by simp).symm
    · congr 2; funext s; simp
  refine ⟨fun x => ?_, fun a J => ?_⟩
  · obtain ⟨a, ha⟩ := hu.1 x
    exact ⟨fun I => a (fun s => I (e.symm s)), by rw [ha, hsum]⟩
  · have h := hu.2 (fun I => a (fun s => I (e s))) (fun s => J (e.symm s))
    refine ⟨?_, fun m => h.2 (e m)⟩
    have e1 : (fun s => J (e.symm (e s))) = J := by funext s; simp
    rw [e1, hsum] at h
    convert h.1 using 4; simp

theorem isAlmostOrthonormalPBasis_pow_mul_of_norm_eq_one {H : Type u} [NormedField H] [CharP H p] {σ : Type} [Fintype σ] [DecidableEq σ]
    (y c : σ → H) (hc : ∀ s, ‖c s‖ = 1) (ρ : ℝ) (h : IsAlmostOrthonormalPBasis p y ρ) :
    IsAlmostOrthonormalPBasis p (fun s => c s ^ p * y s) ρ := by
  set CI : (σ → Fin p) → H := fun I => ∏ s, c s ^ (I s : ℕ)
  have hNormCI : ∀ I, ‖CI I‖ = 1 := fun I => by simp [CI, norm_prod, norm_pow, hc]
  have hCI0 : ∀ I, CI I ≠ 0 := fun I => by
    intro h0; have := hNormCI I; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hmon : ∀ I : σ → Fin p, (∏ s, (c s ^ p * y s) ^ (I s : ℕ)) = CI I ^ p * ∏ s, y s ^ (I s : ℕ) := by
    intro I
    simp only [CI, mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow, ← pow_mul, mul_comm p]
  have hsum : ∀ a : (σ → Fin p) → H, ∑ I, (∏ s, (c s ^ p * y s) ^ (I s : ℕ)) * a I ^ p =
      ∑ I, (∏ s, y s ^ (I s : ℕ)) * (CI I * a I) ^ p := by
    intro a
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hmon, mul_pow]; ring
  refine ⟨fun s => ?_, fun x => ?_, fun a J => ?_⟩
  · rw [norm_mul, norm_pow, hc, one_pow, one_mul]; exact h.1 s
  · obtain ⟨a, ha⟩ := h.2.1 x
    refine ⟨fun I => a I / CI I, ?_⟩
    rw [hsum, ha]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [mul_div_cancel₀ _ (hCI0 I)]
  · rw [hsum]
    have := h.2.2 (fun I => CI I * a I) J
    simpa [norm_mul, hNormCI] using this

theorem exists_pow_pow_eq_of_forall_exists_pow_eq {E : Type u} [Field E] (P : Subfield E) (hP : ∀ x ∈ P, ∃ y ∈ P, y ^ p = x) :
    ∀ k : ℕ, ∀ x ∈ P, ∃ w ∈ P, w ^ (p ^ k) = x := by
  intro k
  induction k with
  | zero => intro x hx; exact ⟨x, hx, by simp⟩
  | succ k ih =>
    intro x hx
    obtain ⟨w, hw, rfl⟩ := ih x hx
    obtain ⟨v, hv, rfl⟩ := hP w hw
    exact ⟨v, hv, by rw [← pow_mul, pow_succ']⟩

theorem map_eq_C_of_forall_exists_pow_pow_eq {E : Type u} [Field E] [CharP E p] {n : ℕ} (tay : E →+* MvPowerSeries (Fin n) E)
    (htay0 : ∀ x, constantCoeff (tay x) = x) (y : E) (hy : ∀ k : ℕ, ∃ w, w ^ (p ^ k) = y) :
    tay y = C y := by
  have : CharP (MvPowerSeries (Fin n) E) p :=
    charP_of_injective_ringHom (MvPowerSeries.C_injective (σ := Fin n) (R := E)) p
  ext I
  by_cases hI : I = 0
  · subst hI; rw [coeff_zero_eq_constantCoeff_apply, htay0, coeff_zero_C]
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, I.degree < p ^ k := ⟨I.degree, Nat.lt_pow_self hp.out.one_lt⟩
    obtain ⟨w, rfl⟩ := hy k
    set g := tay w - C w with hg
    have hg0 : constantCoeff g = 0 := by rw [hg, map_sub, htay0, constantCoeff_C, sub_self]
    have e : tay (w ^ p ^ k) = C (w ^ p ^ k) + g ^ p ^ k := by
      rw [map_pow, show tay w = C w + g by rw [hg]; ring, add_pow_char_pow, map_pow]
    rw [e, map_add, coeff_C, if_neg hI, zero_add]
    apply coeff_of_lt_order
    refine lt_of_lt_of_le ?_ (le_order_pow_of_constantCoeff_eq_zero (p ^ k) hg0)
    exact_mod_cast hk

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.EndpointPairs.EmbeddingPairWindowEstimate

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.EndpointPairs.EmbeddingPairWindowEstimate
open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

variable {p : ℕ} [hp : Fact p.Prime]

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {n : ℕ}

theorem norm_finsuppProd_pow_eq_one (w : Fin n → Ω) (hw : ∀ s, ‖w s‖ = 1) (I : Fin n →₀ ℕ) :
    ‖I.prod fun s k => w s ^ k‖ = 1 := by
  simp [Finsupp.prod, norm_prod, norm_pow, hw]

noncomputable def boundedRescale (w : Fin n → Ω) (hw : ∀ s, ‖w s‖ = 1) :
    (boundedSubring : Subring (MvPowerSeries (Fin n) Ω)) →+* (boundedSubring : Subring (MvPowerSeries (Fin n) Ω)) :=
  RingHom.codRestrict ((rescale w).comp (boundedSubring : Subring (MvPowerSeries (Fin n) Ω)).subtype) boundedSubring
    fun f => by
      obtain ⟨Cb, hC⟩ := f.2
      refine ⟨Cb, fun I => ?_⟩
      simp only [RingHom.comp_apply, Subring.coe_subtype, coeff_rescale, norm_mul, norm_finsuppProd_pow_eq_one w hw, one_mul]
      exact hC I

theorem coe_boundedRescale (w : Fin n → Ω) (hw : ∀ s, ‖w s‖ = 1) (f : (boundedSubring : Subring (MvPowerSeries (Fin n) Ω))) :
    (boundedRescale w hw f : MvPowerSeries (Fin n) Ω) = rescale w (f : MvPowerSeries (Fin n) Ω) := rfl

noncomputable def boundedConst : Ω →+* (boundedSubring : Subring (MvPowerSeries (Fin n) Ω)) :=
  RingHom.codRestrict (C : Ω →+* MvPowerSeries (Fin n) Ω) boundedSubring fun c => ⟨‖c‖, fun I => by
    classical
    rw [coeff_C]; split_ifs <;> simp⟩

theorem coe_boundedConst (c : Ω) : ((boundedConst c : (boundedSubring : Subring (MvPowerSeries (Fin n) Ω))) : MvPowerSeries (Fin n) Ω) = C c :=
  rfl

variable {H : Type u} [NormedField H] (ψ : (boundedSubring : Subring (MvPowerSeries (Fin n) Ω)) →+* H) (r : ℝ)
  (hψ : ∀ f : (boundedSubring : Subring (MvPowerSeries (Fin n) Ω)),
    ‖ψ f‖ = ⨆ I : Fin n →₀ ℕ, ‖coeff I (f : MvPowerSeries (Fin n) Ω)‖ * r ^ I.degree)

include hψ in
theorem norm_le_of_coeff_mul_pow_degree_le (f : (boundedSubring : Subring (MvPowerSeries (Fin n) Ω))) (β : ℝ)
    (h : ∀ I, ‖coeff I (f : MvPowerSeries (Fin n) Ω)‖ * r ^ I.degree ≤ β) : ‖ψ f‖ ≤ β := by
  rw [hψ]
  by_cases hn : Nonempty (Fin n →₀ ℕ)
  · exact ciSup_le h
  · exact absurd ⟨0⟩ hn

include hψ in
theorem norm_coeff_mul_pow_degree_le (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (f : (boundedSubring : Subring (MvPowerSeries (Fin n) Ω))) (I : Fin n →₀ ℕ) :
    ‖coeff I (f : MvPowerSeries (Fin n) Ω)‖ * r ^ I.degree ≤ ‖ψ f‖ := by
  rw [hψ]; exact le_ciSup (bddAbove_weighted_coeff_norm_of_mem_boundedSubring f hr0 hr1) I

include hψ in
theorem norm_map_boundedConst (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (c : Ω) : ‖ψ (boundedConst c)‖ = ‖c‖ := by
  rw [hψ, coe_boundedConst]
  classical
  exact iSup_weighted_coeff_norm_eq_of_le_constantCoeff _ _ (by rw [coeff_zero_C]) (fun I => by rw [coeff_C]; split_ifs <;> simp) hr0 hr1

include hψ in
theorem eq_zero_of_map_eq_zero (hr0 : 0 < r) (hr1 : r ≤ 1) (f : (boundedSubring : Subring (MvPowerSeries (Fin n) Ω)))
    (h : ψ f = 0) : f = 0 := by
  apply Subtype.ext
  ext I
  have := norm_coeff_mul_pow_degree_le ψ r hψ hr0.le hr1 f I
  rw [h, norm_zero] at this
  have h2 : ‖coeff I (f : MvPowerSeries (Fin n) Ω)‖ * r ^ I.degree = 0 :=
    le_antisymm this (mul_nonneg (norm_nonneg _) (by positivity))
  rcases mul_eq_zero.mp h2 with h3 | h3
  · simpa using h3
  · exact absurd h3 (pow_ne_zero _ hr0.ne')

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.EndpointPairs.EmbeddingPairWindowEstimate

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.EndpointPairs.EmbeddingPairWindowEstimate
open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

variable {p : ℕ} [hp : Fact p.Prime]

def FrameDistWindowBound {E κ : Type u} [NormedField E] [IsUltrametricDist E] [Field κ] (F : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrobeniusFiniteFrame p E κ)
    (C₀ t₀ : ℝ) : Prop :=
  ∀ (H : Type u) [NormedField H] [IsUltrametricDist H]
    (T₁ T₂ : E →+* H) (b₁ b₂ : Fin 0 → H) (μ : ℝ), (∀ x, ‖T₁ x‖ = ‖x‖ ∧ ‖T₂ x‖ = ‖x‖) →
    (∀ r l, T₁ (F.a r l) = T₂ (F.a r l)) → F.AreLinkedOnGround T₁ T₂ → 0 ≤ μ →
    IsAlmostOrthonormalPBasis p (Sum.elim (fun s => T₁ (F.u s)) b₁) (Real.exp μ) →
    IsAlmostOrthonormalPBasis p (Sum.elim (fun s => T₂ (F.u s)) b₂) (Real.exp μ) →
    IsFrameDistLE (F.M.map T₁) (F.M.map T₂) (Real.exp t₀) →
    IsFrameDistLE (F.M.map T₁) (F.M.map T₂) (Real.exp (C₀ * μ))

theorem windowEstimateWithoutPerfectAgreement_zero_iff {E κ : Type u} [NormedField E] [IsUltrametricDist E] [Field κ] (F : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrobeniusFiniteFrame p E κ) :
    F.WindowEstimateWithoutPerfectAgreement 0 ↔ ∃ C₀ t₀ : ℝ, 0 < C₀ ∧ 0 < t₀ ∧ FrameDistWindowBound F C₀ t₀ := Iff.rfl

def RelationCoeffsEqOfClose {E κ : Type u} [NormedField E] [IsUltrametricDist E] [Field κ] (F : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrobeniusFiniteFrame p E κ)
    (R₁ ε₁ : ℝ) : Prop :=
  ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
    (T₁ T₂ : E →+* H), (∀ y, ‖T₁ y‖ = ‖y‖ ∧ ‖T₂ y‖ = ‖y‖) →
    (∀ i, T₁ (F.a (F.tIdx i) ⟨0, F.m_pos⟩) = T₂ (F.a (F.tIdx i) ⟨0, F.m_pos⟩)) → F.AreLinkedOnGround T₁ T₂ →
    (∀ l l', ‖((F.M.map T₁) * (F.M.map T₂)⁻¹) l l'‖ ≤ R₁) → (∀ r l, ‖T₁ (F.a r l) - T₂ (F.a r l)‖ ≤ ε₁) →
    ∀ r l, T₁ (F.a r l) = T₂ (F.a r l)

theorem embeddingPairsAgreeOnRelationCoeffs_iff {E κ : Type u} [NormedField E] [IsUltrametricDist E] [Field κ] (F : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrobeniusFiniteFrame p E κ) :
    EmbeddingPairsAgreeOnRelationCoeffs p F ↔ ∃ R₁ ε₁ : ℝ, 1 < R₁ ∧ 0 < ε₁ ∧ RelationCoeffsEqOfClose F R₁ ε₁ := Iff.rfl

structure FrameTaylorData (p : ℕ) [Fact p.Prime] (N : Type u) [NormedField N] [IsUltrametricDist N] (Kc : Subfield N)
    (E κ : Type u) [NormedField E] [IsUltrametricDist E] [Field κ] where
  F : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrobeniusFiniteFrame p E κ
  C₀ : ℝ
  t₀ : ℝ
  hC₀ : 0 < C₀
  ht₀ : 0 < t₀
  hW : FrameDistWindowBound F C₀ t₀
  R₁ : ℝ
  ε₁ : ℝ
  hR₁ : 1 < R₁
  hε₁ : 0 < ε₁
  hRel : RelationCoeffsEqOfClose F R₁ ε₁
  jE : E →+* N
  hj : ∀ x, ‖jE x‖ = ‖x‖
  taylor : E →+* MvPowerSeries (Fin F.j) E
  htay : ∀ x I, ‖coeff I (taylor x)‖ ≤ ‖x‖
  htay0 : ∀ x, constantCoeff (taylor x) = x
  htayu : ∀ s, taylor (F.u s) = C (F.u s) + X s
  lam : Fin F.j → E
  hlam : ∀ s, lam s ≠ 0
  hlamC : ∀ s, taylor (lam s) = C (lam s)
  ht : ∀ i, ∃ s, F.a (F.tIdx i) ⟨0, F.m_pos⟩ = lam s * F.u s ∧ jE (lam s * F.u s) ∈ Kc
  alp : κ → N
  halpK : ∀ c, alp c ∈ Kc
  ρ' : ℝ
  hρ' : ρ' < 1
  halp : ∀ c, ‖jE (F.al c) - alp c‖ ≤ ρ'

namespace FrameTaylorData
variable {N : Type u} [NormedField N] [IsUltrametricDist N] {Kc : Subfield N} {E κ : Type u} [NormedField E]
  [IsUltrametricDist E] [Field κ] (S : FrameTaylorData p N Kc E κ)

noncomputable def scalePow (J : Fin S.F.j →₀ ℕ) : E := J.prod fun s k => S.lam s ^ k

theorem scalePow_ne_zero (J : Fin S.F.j →₀ ℕ) : S.scalePow J ≠ 0 := by
  unfold scalePow Finsupp.prod
  exact Finset.prod_ne_zero_iff.mpr fun s _ => pow_ne_zero _ (S.hlam s)

theorem scalePow_zero : S.scalePow 0 = 1 := by simp [scalePow]

noncomputable def matrixRatioTensor (a l : Fin S.F.m) (J : Fin S.F.j →₀ ℕ) : N ⊗[Kc] N :=
  ∑ c, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal J, S.jE (coeff q.1 (S.taylor (S.F.M a c)) * S.scalePow q.2) ⊗ₜ[Kc]
    S.jE (coeff q.2 (S.taylor (S.F.M⁻¹ c l)) * (S.scalePow q.2)⁻¹)

noncomputable def swappedMatrixRatioTensor (a l : Fin S.F.m) (J : Fin S.F.j →₀ ℕ) : N ⊗[Kc] N :=
  ∑ c, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal J, S.jE (coeff q.2 (S.taylor (S.F.M⁻¹ c l)) * S.scalePow q.1) ⊗ₜ[Kc]
    S.jE (coeff q.1 (S.taylor (S.F.M a c)) * (S.scalePow q.1)⁻¹)

noncomputable def relationCoeffTensor (r : Fin S.F.M1) (l : Fin S.F.m) (J : Fin S.F.j →₀ ℕ) : N ⊗[Kc] N :=
  S.jE (coeff J (S.taylor (S.F.a r l))) ⊗ₜ[Kc] (1 : N) +
    (-S.jE (S.scalePow J)) ⊗ₜ[Kc] S.jE (coeff J (S.taylor (S.F.a r l)) * (S.scalePow J)⁻¹)

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

noncomputable def scaleRatio (ι₁ ι₂ : N →+* Ω) : Fin S.F.j → Ω := fun s => ι₁ (S.jE (S.lam s)) / ι₂ (S.jE (S.lam s))

theorem norm_scaleRatio (ι₁ ι₂ : N →+* Ω) (h₁ : ∀ x, ‖ι₁ x‖ = ‖x‖) (h₂ : ∀ x, ‖ι₂ x‖ = ‖x‖) (s : Fin S.F.j) :
    ‖S.scaleRatio ι₁ ι₂ s‖ = 1 := by
  have h0 : ‖S.lam s‖ ≠ 0 := norm_ne_zero_iff.mpr (S.hlam s)
  simp only [scaleRatio, norm_div, h₁, h₂, S.hj]
  exact div_self h0

noncomputable def boundedTaylorEmbedding (ι : N →+* Ω) (h : ∀ x, ‖ι x‖ = ‖x‖) :
    E →+* (boundedSubring : Subring (MvPowerSeries (Fin S.F.j) Ω)) :=
  boundedTaylorMap S.taylor S.htay (ι.comp S.jE) (fun x => by rw [RingHom.comp_apply, h, S.hj])

noncomputable def rescaledBoundedTaylorEmbedding (ι₁ ι₂ : N →+* Ω) (h₁ : ∀ x, ‖ι₁ x‖ = ‖x‖) (h₂ : ∀ x, ‖ι₂ x‖ = ‖x‖) :
    E →+* (boundedSubring : Subring (MvPowerSeries (Fin S.F.j) Ω)) :=
  (boundedRescale (S.scaleRatio ι₁ ι₂) (S.norm_scaleRatio ι₁ ι₂ h₁ h₂)).comp (S.boundedTaylorEmbedding ι₂ h₂)

theorem prod_scaleRatio_pow (ι₁ ι₂ : N →+* Ω) (J : Fin S.F.j →₀ ℕ) :
    (J.prod fun s k => S.scaleRatio ι₁ ι₂ s ^ k) = ι₁ (S.jE (S.scalePow J)) * ι₂ (S.jE (S.scalePow J)⁻¹) := by
  simp only [scalePow, Finsupp.prod, scaleRatio, map_prod, map_pow, map_inv₀, div_eq_mul_inv, mul_pow,
    Finset.prod_mul_distrib, inv_pow, Finset.prod_inv_distrib]

theorem coeff_boundedTaylorEmbedding (ι : N →+* Ω) (h : ∀ x, ‖ι x‖ = ‖x‖) (y : E) (I : Fin S.F.j →₀ ℕ) :
    coeff I (S.boundedTaylorEmbedding ι h y : MvPowerSeries (Fin S.F.j) Ω) = ι (S.jE (coeff I (S.taylor y))) := by
  simp [boundedTaylorEmbedding, coe_boundedTaylorMap, coeff_map]

theorem coeff_rescaledBoundedTaylorEmbedding (ι₁ ι₂ : N →+* Ω) (h₁ : ∀ x, ‖ι₁ x‖ = ‖x‖) (h₂ : ∀ x, ‖ι₂ x‖ = ‖x‖) (y : E)
    (I : Fin S.F.j →₀ ℕ) : coeff I (S.rescaledBoundedTaylorEmbedding ι₁ ι₂ h₁ h₂ y : MvPowerSeries (Fin S.F.j) Ω) =
      ι₁ (S.jE (S.scalePow I)) * ι₂ (S.jE (coeff I (S.taylor y) * (S.scalePow I)⁻¹)) := by
  simp only [rescaledBoundedTaylorEmbedding, RingHom.comp_apply, coe_boundedRescale, coeff_rescale, coeff_boundedTaylorEmbedding, prod_scaleRatio_pow, map_mul, map_inv₀]
  ring

theorem tensorProductMap_matrixRatioTensor (ι₁ ι₂ : N →+* Ω) (h₁ : ∀ x, ‖ι₁ x‖ = ‖x‖) (h₂ : ∀ x, ‖ι₂ x‖ = ‖x‖)
    (h : ∀ y ∈ Kc, ι₁ y = ι₂ y) (a l : Fin S.F.m) (J : Fin S.F.j →₀ ℕ) :
    tensorProductMap Kc ι₁ ι₂ h (S.matrixRatioTensor a l J) = coeff J (∑ c, (S.boundedTaylorEmbedding ι₁ h₁ (S.F.M a c) : MvPowerSeries (Fin S.F.j) Ω) *
      (S.rescaledBoundedTaylorEmbedding ι₁ ι₂ h₁ h₂ (S.F.M⁻¹ c l) : MvPowerSeries (Fin S.F.j) Ω)) := by
  simp only [matrixRatioTensor, map_sum, tensorProductMap_tmul, coeff_mul]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun q _ => ?_
  rw [coeff_boundedTaylorEmbedding, coeff_rescaledBoundedTaylorEmbedding]
  simp only [map_mul, map_inv₀]
  ring

theorem tensorProductMap_swappedMatrixRatioTensor (ι₁ ι₂ : N →+* Ω) (h₁ : ∀ x, ‖ι₁ x‖ = ‖x‖) (h₂ : ∀ x, ‖ι₂ x‖ = ‖x‖)
    (h : ∀ y ∈ Kc, ι₁ y = ι₂ y) (a l : Fin S.F.m) (J : Fin S.F.j →₀ ℕ) :
    tensorProductMap Kc ι₁ ι₂ h (S.swappedMatrixRatioTensor a l J) = coeff J (∑ c, (S.rescaledBoundedTaylorEmbedding ι₁ ι₂ h₁ h₂ (S.F.M a c) : MvPowerSeries (Fin S.F.j) Ω) *
      (S.boundedTaylorEmbedding ι₁ h₁ (S.F.M⁻¹ c l) : MvPowerSeries (Fin S.F.j) Ω)) := by
  simp only [swappedMatrixRatioTensor, map_sum, tensorProductMap_tmul, coeff_mul]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun q _ => ?_
  rw [coeff_boundedTaylorEmbedding, coeff_rescaledBoundedTaylorEmbedding]
  simp only [map_mul, map_inv₀]
  ring

theorem tensorProductMap_relationCoeffTensor (ι₁ ι₂ : N →+* Ω) (h₁ : ∀ x, ‖ι₁ x‖ = ‖x‖) (h₂ : ∀ x, ‖ι₂ x‖ = ‖x‖)
    (h : ∀ y ∈ Kc, ι₁ y = ι₂ y) (r : Fin S.F.M1) (l : Fin S.F.m) (J : Fin S.F.j →₀ ℕ) :
    tensorProductMap Kc ι₁ ι₂ h (S.relationCoeffTensor r l J) = coeff J ((S.boundedTaylorEmbedding ι₁ h₁ (S.F.a r l) : MvPowerSeries (Fin S.F.j) Ω) -
      (S.rescaledBoundedTaylorEmbedding ι₁ ι₂ h₁ h₂ (S.F.a r l) : MvPowerSeries (Fin S.F.j) Ω)) := by
  simp only [relationCoeffTensor, map_add, tensorProductMap_tmul, map_sub, coeff_boundedTaylorEmbedding, coeff_rescaledBoundedTaylorEmbedding, map_one, mul_one, map_neg, neg_mul]
  ring

end

end FrameTaylorData

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.EndpointPairs.EmbeddingPairWindowEstimate

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.EndpointPairs.EmbeddingPairWindowEstimate
open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

variable {p : ℕ} [hp : Fact p.Prime]

theorem apply_add_le_of_mem_tensorSpectrum {N : Type u} [NormedField N] {Kc : Subfield N} {x : N ⊗[Kc] N → ℝ}
    (hx : x ∈ tensorSpectrum Kc N N) (a b : N ⊗[Kc] N) {β : ℝ} (ha : x a ≤ β) (hb : x b ≤ β) : x (a + b) ≤ β :=
  (TowerConnectedness.apply_add_le_max_of_mem_tensorSpectrum hx a b).trans (max_le ha hb)

namespace FrameTaylorData
variable {N : Type u} [NormedField N] [IsUltrametricDist N] {Kc : Subfield N} {E κ : Type u} [NormedField E]
  [IsUltrametricDist E] [Field κ] (S : FrameTaylorData p N Kc E κ)

noncomputable def relationCoeffBound : ℝ := 1 + ∑ r, ∑ l, ‖S.F.a r l‖

theorem norm_dependentCoeffs_le_relationCoeffBound (r : Fin S.F.M1) (l : Fin S.F.m) : ‖S.F.a r l‖ ≤ S.relationCoeffBound := by
  have h1 : ‖S.F.a r l‖ ≤ ∑ l, ‖S.F.a r l‖ :=
    Finset.single_le_sum (f := fun l => ‖S.F.a r l‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ l)
  have h2 : ∑ l, ‖S.F.a r l‖ ≤ ∑ r, ∑ l, ‖S.F.a r l‖ :=
    Finset.single_le_sum (f := fun r => ∑ l, ‖S.F.a r l‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ r)
  unfold relationCoeffBound; linarith

theorem one_le_relationCoeffBound : 1 ≤ S.relationCoeffBound := by
  unfold relationCoeffBound
  have : 0 ≤ ∑ r, ∑ l, ‖S.F.a r l‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  linarith

noncomputable def tensorBound : ℝ := entryNormBound S.F.M * entryNormBound S.F.M⁻¹ * S.relationCoeffBound

theorem one_le_tensorBound : 1 ≤ S.tensorBound :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_entryNormBound _) (one_le_entryNormBound _)) S.one_le_relationCoeffBound

theorem norm_scalePow_ne_zero (J : Fin S.F.j →₀ ℕ) : ‖S.scalePow J‖ ≠ 0 := norm_ne_zero_iff.mpr (S.scalePow_ne_zero J)

theorem apply_ratio_and_relation_tensors_le_tensorBound {x : N ⊗[Kc] N → ℝ} (hx : x ∈ tensorSpectrum Kc N N) (a l : Fin S.F.m) (r : Fin S.F.M1)
    (l' : Fin S.F.m) (J : Fin S.F.j →₀ ℕ) :
    x (S.matrixRatioTensor a l J) ≤ S.tensorBound ∧ x (S.swappedMatrixRatioTensor a l J) ≤ S.tensorBound ∧ x (S.relationCoeffTensor r l' J) ≤ S.tensorBound := by
  have hb1 := one_le_entryNormBound S.F.M
  have hb2 := one_le_entryNormBound S.F.M⁻¹
  have hB2 : entryNormBound S.F.M * entryNormBound S.F.M⁻¹ ≤ S.tensorBound := le_mul_of_one_le_right (by positivity) S.one_le_relationCoeffBound
  have hA : S.relationCoeffBound ≤ S.tensorBound := le_mul_of_one_le_left (by linarith [S.one_le_relationCoeffBound])
    (one_le_mul_of_one_le_of_one_le hb1 hb2)
  have h0 : 0 ≤ S.tensorBound := by linarith [S.one_le_tensorBound]
  refine ⟨?_, ?_, ?_⟩
  · unfold matrixRatioTensor
    refine sum_le_of_mem_tensorSpectrum Kc hx _ _ h0 fun c _ => sum_le_of_mem_tensorSpectrum Kc hx _ _ h0 fun q _ => ?_
    rw [TowerConnectedness.apply_tmul_of_mem_tensorSpectrum hx, S.hj, S.hj, norm_mul, norm_mul, norm_inv]
    have e : ‖coeff q.1 (S.taylor (S.F.M a c))‖ * ‖S.scalePow q.2‖ * (‖coeff q.2 (S.taylor (S.F.M⁻¹ c l))‖ * ‖S.scalePow q.2‖⁻¹)
        = ‖coeff q.1 (S.taylor (S.F.M a c))‖ * ‖coeff q.2 (S.taylor (S.F.M⁻¹ c l))‖ := by
      field_simp [S.norm_scalePow_ne_zero q.2]
    rw [e]
    exact (mul_le_mul ((S.htay _ _).trans (norm_apply_le_entryNormBound _ a c)) ((S.htay _ _).trans (norm_apply_le_entryNormBound _ c l))
      (norm_nonneg _) (by linarith)).trans hB2
  · unfold swappedMatrixRatioTensor
    refine sum_le_of_mem_tensorSpectrum Kc hx _ _ h0 fun c _ => sum_le_of_mem_tensorSpectrum Kc hx _ _ h0 fun q _ => ?_
    rw [TowerConnectedness.apply_tmul_of_mem_tensorSpectrum hx, S.hj, S.hj, norm_mul, norm_mul, norm_inv]
    have e : ‖coeff q.2 (S.taylor (S.F.M⁻¹ c l))‖ * ‖S.scalePow q.1‖ * (‖coeff q.1 (S.taylor (S.F.M a c))‖ * ‖S.scalePow q.1‖⁻¹)
        = ‖coeff q.1 (S.taylor (S.F.M a c))‖ * ‖coeff q.2 (S.taylor (S.F.M⁻¹ c l))‖ := by
      field_simp [S.norm_scalePow_ne_zero q.1]
    rw [e]
    exact (mul_le_mul ((S.htay _ _).trans (norm_apply_le_entryNormBound _ a c)) ((S.htay _ _).trans (norm_apply_le_entryNormBound _ c l))
      (norm_nonneg _) (by linarith)).trans hB2
  · unfold relationCoeffTensor
    refine apply_add_le_of_mem_tensorSpectrum hx _ _ ?_ ?_
    · rw [TowerConnectedness.apply_tmul_of_mem_tensorSpectrum hx, S.hj, norm_one, mul_one]
      exact ((S.htay _ _).trans (S.norm_dependentCoeffs_le_relationCoeffBound r l')).trans hA
    · rw [TowerConnectedness.apply_tmul_of_mem_tensorSpectrum hx, norm_neg, S.hj, S.hj, norm_mul, norm_inv]
      have e : ‖S.scalePow J‖ * (‖coeff J (S.taylor (S.F.a r l'))‖ * ‖S.scalePow J‖⁻¹) = ‖coeff J (S.taylor (S.F.a r l'))‖ := by
        field_simp [S.norm_scalePow_ne_zero J]
      rw [e]
      exact ((S.htay _ _).trans (S.norm_dependentCoeffs_le_relationCoeffBound r l')).trans hA

theorem apply_matrixRatioTensor_le_tensorBound {x : N ⊗[Kc] N → ℝ} (hx : x ∈ tensorSpectrum Kc N N) (a l : Fin S.F.m) (J : Fin S.F.j →₀ ℕ) :
    x (S.matrixRatioTensor a l J) ≤ S.tensorBound ∧ x (S.swappedMatrixRatioTensor a l J) ≤ S.tensorBound := by
  by_cases hM : Nonempty (Fin S.F.M1)
  · obtain ⟨r⟩ := hM
    exact ⟨(S.apply_ratio_and_relation_tensors_le_tensorBound hx a l r l J).1, (S.apply_ratio_and_relation_tensors_le_tensorBound hx a l r l J).2.1⟩
  · have hb1 := one_le_entryNormBound S.F.M
    have hb2 := one_le_entryNormBound S.F.M⁻¹
    have hB2 : entryNormBound S.F.M * entryNormBound S.F.M⁻¹ ≤ S.tensorBound := le_mul_of_one_le_right (by positivity) S.one_le_relationCoeffBound
    have h0 : 0 ≤ S.tensorBound := by linarith [S.one_le_tensorBound]
    refine ⟨?_, ?_⟩
    · unfold matrixRatioTensor
      refine sum_le_of_mem_tensorSpectrum Kc hx _ _ h0 fun c _ => sum_le_of_mem_tensorSpectrum Kc hx _ _ h0 fun q _ => ?_
      rw [TowerConnectedness.apply_tmul_of_mem_tensorSpectrum hx, S.hj, S.hj, norm_mul, norm_mul, norm_inv]
      have e : ‖coeff q.1 (S.taylor (S.F.M a c))‖ * ‖S.scalePow q.2‖ * (‖coeff q.2 (S.taylor (S.F.M⁻¹ c l))‖ * ‖S.scalePow q.2‖⁻¹)
          = ‖coeff q.1 (S.taylor (S.F.M a c))‖ * ‖coeff q.2 (S.taylor (S.F.M⁻¹ c l))‖ := by
        field_simp [S.norm_scalePow_ne_zero q.2]
      rw [e]
      exact (mul_le_mul ((S.htay _ _).trans (norm_apply_le_entryNormBound _ a c)) ((S.htay _ _).trans (norm_apply_le_entryNormBound _ c l))
        (norm_nonneg _) (by linarith)).trans hB2
    · unfold swappedMatrixRatioTensor
      refine sum_le_of_mem_tensorSpectrum Kc hx _ _ h0 fun c _ => sum_le_of_mem_tensorSpectrum Kc hx _ _ h0 fun q _ => ?_
      rw [TowerConnectedness.apply_tmul_of_mem_tensorSpectrum hx, S.hj, S.hj, norm_mul, norm_mul, norm_inv]
      have e : ‖coeff q.2 (S.taylor (S.F.M⁻¹ c l))‖ * ‖S.scalePow q.1‖ * (‖coeff q.1 (S.taylor (S.F.M a c))‖ * ‖S.scalePow q.1‖⁻¹)
          = ‖coeff q.1 (S.taylor (S.F.M a c))‖ * ‖coeff q.2 (S.taylor (S.F.M⁻¹ c l))‖ := by
        field_simp [S.norm_scalePow_ne_zero q.1]
      rw [e]
      exact (mul_le_mul ((S.htay _ _).trans (norm_apply_le_entryNormBound _ a c)) ((S.htay _ _).trans (norm_apply_le_entryNormBound _ c l))
        (norm_nonneg _) (by linarith)).trans hB2

theorem apply_relationCoeffTensor_le_tensorBound {x : N ⊗[Kc] N → ℝ} (hx : x ∈ tensorSpectrum Kc N N) (r : Fin S.F.M1) (l : Fin S.F.m)
    (J : Fin S.F.j →₀ ℕ) : x (S.relationCoeffTensor r l J) ≤ S.tensorBound :=
  (S.apply_ratio_and_relation_tensors_le_tensorBound hx l l r l J).2.2

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem norm_coeff_boundedTaylorEmbedding (ι : N →+* Ω) (h : ∀ x, ‖ι x‖ = ‖x‖) (y : E) (I : Fin S.F.j →₀ ℕ) :
    ‖coeff I (S.boundedTaylorEmbedding ι h y : MvPowerSeries (Fin S.F.j) Ω)‖ = ‖coeff I (S.taylor y)‖ := by
  rw [coeff_boundedTaylorEmbedding, h, S.hj]

theorem norm_coeff_rescaledBoundedTaylorEmbedding (ι₁ ι₂ : N →+* Ω) (h₁ : ∀ x, ‖ι₁ x‖ = ‖x‖) (h₂ : ∀ x, ‖ι₂ x‖ = ‖x‖) (y : E)
    (I : Fin S.F.j →₀ ℕ) : ‖coeff I (S.rescaledBoundedTaylorEmbedding ι₁ ι₂ h₁ h₂ y : MvPowerSeries (Fin S.F.j) Ω)‖ = ‖coeff I (S.taylor y)‖ := by
  rw [coeff_rescaledBoundedTaylorEmbedding, norm_mul, h₁, h₂, S.hj, S.hj, norm_mul, norm_inv]
  field_simp [S.norm_scalePow_ne_zero I]

theorem coeff_zero_rescaledBoundedTaylorEmbedding (ι₁ ι₂ : N →+* Ω) (h₁ : ∀ x, ‖ι₁ x‖ = ‖x‖) (h₂ : ∀ x, ‖ι₂ x‖ = ‖x‖) (y : E) :
    coeff 0 (S.rescaledBoundedTaylorEmbedding ι₁ ι₂ h₁ h₂ y : MvPowerSeries (Fin S.F.j) Ω) = ι₂ (S.jE y) := by
  rw [coeff_rescaledBoundedTaylorEmbedding, S.scalePow_zero, inv_one, mul_one, map_one, map_one, one_mul, coeff_zero_eq_constantCoeff_apply,
    S.htay0]

theorem coeff_zero_boundedTaylorEmbedding (ι : N →+* Ω) (h : ∀ x, ‖ι x‖ = ‖x‖) (y : E) :
    coeff 0 (S.boundedTaylorEmbedding ι h y : MvPowerSeries (Fin S.F.j) Ω) = ι (S.jE y) := by
  rw [coeff_boundedTaylorEmbedding, coeff_zero_eq_constantCoeff_apply, S.htay0]

variable {H : Type u} [NormedField H] (ψ : (boundedSubring : Subring (MvPowerSeries (Fin S.F.j) Ω)) →+* H) (r : ℝ)
  (hψ : ∀ f : (boundedSubring : Subring (MvPowerSeries (Fin S.F.j) Ω)),
    ‖ψ f‖ = ⨆ I : Fin S.F.j →₀ ℕ, ‖coeff I (f : MvPowerSeries (Fin S.F.j) Ω)‖ * r ^ I.degree)

include hψ in
theorem norm_comp_apply_eq_of_norm_coeff_eq_taylor (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (Φ : E →+* (boundedSubring : Subring (MvPowerSeries (Fin S.F.j) Ω)))
    (h0 : ∀ y, ‖coeff 0 (Φ y : MvPowerSeries (Fin S.F.j) Ω)‖ = ‖y‖)
    (hc : ∀ y I, ‖coeff I (Φ y : MvPowerSeries (Fin S.F.j) Ω)‖ = ‖coeff I (S.taylor y)‖) (y : E) :
    ‖(ψ.comp Φ) y‖ = ‖y‖ := by
  rw [RingHom.comp_apply, hψ]
  exact iSup_weighted_coeff_norm_eq_of_le_constantCoeff _ _ (h0 y) (fun I => (hc y I).le.trans (S.htay y I)) hr0 hr1

include hψ in
theorem norm_sub_boundedConst_coeff_zero_le (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (Φ : E →+* (boundedSubring : Subring (MvPowerSeries (Fin S.F.j) Ω)))
    (hc : ∀ y I, ‖coeff I (Φ y : MvPowerSeries (Fin S.F.j) Ω)‖ = ‖coeff I (S.taylor y)‖) (y : E) :
    ‖ψ (Φ y) - ψ (boundedConst (coeff 0 (Φ y : MvPowerSeries (Fin S.F.j) Ω)))‖ ≤ r * ‖y‖ := by
  rw [← map_sub]
  refine norm_le_of_coeff_mul_pow_degree_le ψ r hψ _ _ fun I => ?_
  classical
  have e : coeff I (((Φ y - boundedConst (coeff 0 (Φ y : MvPowerSeries (Fin S.F.j) Ω)) :
      (boundedSubring : Subring (MvPowerSeries (Fin S.F.j) Ω)))) : MvPowerSeries (Fin S.F.j) Ω) =
      if I = 0 then 0 else coeff I (Φ y : MvPowerSeries (Fin S.F.j) Ω) := by
    rw [AddSubgroupClass.coe_sub, map_sub, coe_boundedConst, coeff_C]
    split_ifs with hI
    · subst hI; exact sub_self _
    · exact sub_zero _
  rw [e]
  split_ifs with hI
  · simp only [norm_zero, zero_mul]; exact mul_nonneg hr0 (norm_nonneg _)
  · have hd : 1 ≤ I.degree := by
      rcases Nat.eq_zero_or_pos I.degree with h | h
      · exact absurd ((Finsupp.degree_eq_zero_iff I).mp h) hI
      · exact h
    have hp1 : r ^ I.degree ≤ r := by
      calc r ^ I.degree ≤ r ^ 1 := pow_le_pow_of_le_one hr0 hr1 hd
        _ = r := pow_one r
    rw [hc, mul_comm]
    exact mul_le_mul hp1 (S.htay y I) (norm_nonneg _) hr0

end

end FrameTaylorData

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.EndpointPairs.EmbeddingPairWindowEstimate

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.EndpointPairs.EmbeddingPairWindowEstimate
open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

variable {p : ℕ} [hp : Fact p.Prime]

theorem map_comp_mul_inv_map_apply {E Ω H : Type u} [NormedField E] [NormedField Ω] [IsUltrametricDist Ω] [NormedField H] {n m : ℕ}
    (ψ : (boundedSubring : Subring (MvPowerSeries (Fin n) Ω)) →+* H)
    (M : Matrix (Fin m) (Fin m) E) (hM : IsUnit M.det)
    (Φa Φb : E →+* (boundedSubring : Subring (MvPowerSeries (Fin n) Ω))) (a l : Fin m) :
    (M.map (ψ.comp Φa) * (M.map (ψ.comp Φb))⁻¹) a l = ψ (∑ c, Φa (M a c) * Φb (M⁻¹ c l)) := by
  rw [inv_map_eq_map_inv _ M hM, Matrix.mul_apply]
  simp [map_sum, map_mul]

namespace FrameTaylorData
variable {N : Type u} [NormedField N] [IsUltrametricDist N] {Kc : Subfield N} {E κ : Type u} [NormedField E]
  [IsUltrametricDist E] [Field κ] (S : FrameTaylorData p N Kc E κ)

theorem isUnit_det_matrix : IsUnit S.F.M.det := isUnit_det_of_lowerTriangular S.F.M (fun a => (S.F.diag a).2) S.F.tri

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem boundedTaylorEmbedding_orthoPBasis (ι : N →+* Ω) (h : ∀ x, ‖ι x‖ = ‖x‖) (s : Fin S.F.j) :
    (S.boundedTaylorEmbedding ι h (S.F.u s) : MvPowerSeries (Fin S.F.j) Ω) = C (ι (S.jE (S.F.u s))) + X s := by
  simp [boundedTaylorEmbedding, coe_boundedTaylorMap, S.htayu, map_add, map_C, map_X]

theorem rescaledBoundedTaylorEmbedding_orthoPBasis (ι₁ ι₂ : N →+* Ω) (h₁ : ∀ x, ‖ι₁ x‖ = ‖x‖) (h₂ : ∀ x, ‖ι₂ x‖ = ‖x‖) (s : Fin S.F.j) :
    (S.rescaledBoundedTaylorEmbedding ι₁ ι₂ h₁ h₂ (S.F.u s) : MvPowerSeries (Fin S.F.j) Ω) =
      C (ι₂ (S.jE (S.F.u s))) + C (S.scaleRatio ι₁ ι₂ s) * X s := by
  simp only [rescaledBoundedTaylorEmbedding, RingHom.comp_apply, coe_boundedRescale]
  rw [boundedTaylorEmbedding_orthoPBasis]
  classical
  ext I
  rw [coeff_rescale, map_add, map_add, coeff_C, coeff_X, coeff_C_mul, coeff_X]
  by_cases h0 : I = 0
  · subst h0
    have : (0 : Fin S.F.j →₀ ℕ) ≠ Finsupp.single s 1 := fun h => by
      have := congrArg (fun f => f s) h; simp at this
    simp [this]
  · by_cases h1 : I = Finsupp.single s 1
    · subst h1
      simp [h0, Finsupp.prod_single_index]
    · simp [h0, h1]

theorem coeff_taylor_scale_mul_orthoPBasis (s : Fin S.F.j) (I : Fin S.F.j →₀ ℕ) :
    coeff I (S.taylor (S.lam s * S.F.u s)) =
      (if I = 0 then S.lam s * S.F.u s else 0) + S.lam s * (if I = Finsupp.single s 1 then 1 else 0) := by
  classical
  rw [map_mul, S.hlamC, S.htayu, mul_add, ← map_mul, map_add, coeff_C, coeff_C_mul, coeff_X]

theorem boundedTaylorEmbedding_scale_mul_eq_rescaled_of_mem (ι₁ ι₂ : N →+* Ω) (h₁ : ∀ x, ‖ι₁ x‖ = ‖x‖) (h₂ : ∀ x, ‖ι₂ x‖ = ‖x‖) (h : ∀ y ∈ Kc, ι₁ y = ι₂ y)
    (s : Fin S.F.j) (hK : S.jE (S.lam s * S.F.u s) ∈ Kc) :
    S.boundedTaylorEmbedding ι₁ h₁ (S.lam s * S.F.u s) = S.rescaledBoundedTaylorEmbedding ι₁ ι₂ h₁ h₂ (S.lam s * S.F.u s) := by
  apply Subtype.ext
  ext I
  rw [coeff_boundedTaylorEmbedding, coeff_rescaledBoundedTaylorEmbedding, coeff_taylor_scale_mul_orthoPBasis]
  by_cases h0 : I = 0
  · subst h0
    have : (0 : Fin S.F.j →₀ ℕ) ≠ Finsupp.single s 1 := fun h => by
      have := congrArg (fun f => f s) h; simp at this
    simp only [if_true, if_neg this, mul_zero, add_zero, S.scalePow_zero, inv_one, mul_one, map_one, one_mul]
    exact h _ hK
  · by_cases h1 : I = Finsupp.single s 1
    · subst h1
      have e : S.scalePow (Finsupp.single s 1) = S.lam s := by simp [scalePow, Finsupp.prod_single_index]
      simp only [if_neg h0, if_true, zero_add, mul_one, e, mul_inv_cancel₀ (S.hlam s), map_one]
    · simp [h0, h1]

end

end FrameTaylorData

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.EndpointPairs.EmbeddingPairWindowEstimate

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.EndpointPairs.EmbeddingPairWindowEstimate
open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_sub_le_max {H : Type u} [NormedField H] [IsUltrametricDist H] (a b : H) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max a (-b)

namespace FrameTaylorData
variable {N : Type u} [NormedField N] [IsUltrametricDist N] {Kc : Subfield N} {E κ : Type u} [NormedField E]
  [IsUltrametricDist E] [Field κ] [CharP E p] (S : FrameTaylorData p N Kc E κ)

theorem exists_isometric_pair_areLinkedOnGround (hOm : ExistsGaussNormFieldBoundedSeries.{u} p) {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω] [CharP Ω p]
    (ι₁ ι₂ : N →+* Ω) (h₁ : ∀ x, ‖ι₁ x‖ = ‖x‖) (h₂ : ∀ x, ‖ι₂ x‖ = ‖x‖) (h : ∀ y ∈ Kc, ι₁ y = ι₂ y)
    (μ : ℝ) (hμ : 0 < μ) :
    ∃ (H : Type u) (_ : NormedField H) (_ : IsUltrametricDist H) (T₁ T₂ : E →+* H),
      (∀ y, ‖T₁ y‖ = ‖y‖ ∧ ‖T₂ y‖ = ‖y‖) ∧
      IsAlmostOrthonormalPBasis p (Sum.elim (fun s => T₁ (S.F.u s)) (Fin.elim0 : Fin 0 → H)) (Real.exp (S.F.j * p * μ)) ∧
      IsAlmostOrthonormalPBasis p (Sum.elim (fun s => T₂ (S.F.u s)) (Fin.elim0 : Fin 0 → H)) (Real.exp (S.F.j * p * μ)) ∧
      (∀ i, T₁ (S.F.a (S.F.tIdx i) ⟨0, S.F.m_pos⟩) = T₂ (S.F.a (S.F.tIdx i) ⟨0, S.F.m_pos⟩)) ∧
      S.F.AreLinkedOnGround T₁ T₂ ∧
      (∀ a l (β : ℝ), (∀ I : Fin S.F.j →₀ ℕ, ‖tensorProductMap Kc ι₁ ι₂ h (S.matrixRatioTensor a l I)‖ * Real.exp (-μ) ^ I.degree ≤ β) →
        ‖(S.F.M.map T₁ * (S.F.M.map T₂)⁻¹) a l‖ ≤ β) ∧
      (∀ a l (β : ℝ), (∀ I : Fin S.F.j →₀ ℕ, ‖tensorProductMap Kc ι₁ ι₂ h (S.swappedMatrixRatioTensor a l I)‖ * Real.exp (-μ) ^ I.degree ≤ β) →
        ‖(S.F.M.map T₂ * (S.F.M.map T₁)⁻¹) a l‖ ≤ β) ∧
      (∀ r l (β : ℝ), (∀ I : Fin S.F.j →₀ ℕ, ‖tensorProductMap Kc ι₁ ι₂ h (S.relationCoeffTensor r l I)‖ * Real.exp (-μ) ^ I.degree ≤ β) →
        ‖T₁ (S.F.a r l) - T₂ (S.F.a r l)‖ ≤ β) ∧
      (∀ a l (I : Fin S.F.j →₀ ℕ), ‖tensorProductMap Kc ι₁ ι₂ h (S.matrixRatioTensor a l I)‖ * Real.exp (-μ) ^ I.degree ≤
        ‖(S.F.M.map T₁ * (S.F.M.map T₂)⁻¹) a l‖) ∧
      (∀ a l (I : Fin S.F.j →₀ ℕ), ‖tensorProductMap Kc ι₁ ι₂ h (S.swappedMatrixRatioTensor a l I)‖ * Real.exp (-μ) ^ I.degree ≤
        ‖(S.F.M.map T₂ * (S.F.M.map T₁)⁻¹) a l‖) ∧
      (∀ r l, T₁ (S.F.a r l) = T₂ (S.F.a r l) → ∀ I, tensorProductMap Kc ι₁ ι₂ h (S.relationCoeffTensor r l I) = 0) := by
  set r := Real.exp (-μ) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨H, iH, iU, ψ, hψ, hpb⟩ := hOm Ω S.F.j r boundedSubring hr0 hr1.le (fun f => Iff.rfl)
  set Φ₁ := S.boundedTaylorEmbedding ι₁ h₁ with hΦ₁
  set Φ₂ := S.rescaledBoundedTaylorEmbedding ι₁ ι₂ h₁ h₂ with hΦ₂
  have hCH : CharP H p := charP_of_injective_ringHom (ψ.comp Φ₁).injective p
  have iso₁ : ∀ y, ‖(ψ.comp Φ₁) y‖ = ‖y‖ := S.norm_comp_apply_eq_of_norm_coeff_eq_taylor ψ r hψ hr0.le hr1.le Φ₁
    (fun y => by rw [hΦ₁, coeff_zero_boundedTaylorEmbedding, h₁, S.hj]) (fun y I => S.norm_coeff_boundedTaylorEmbedding ι₁ h₁ y I)
  have iso₂ : ∀ y, ‖(ψ.comp Φ₂) y‖ = ‖y‖ := S.norm_comp_apply_eq_of_norm_coeff_eq_taylor ψ r hψ hr0.le hr1.le Φ₂
    (fun y => by rw [hΦ₂, coeff_zero_rescaledBoundedTaylorEmbedding, h₂, S.hj]) (fun y I => S.norm_coeff_rescaledBoundedTaylorEmbedding ι₁ ι₂ h₁ h₂ y I)
  have hfac : r⁻¹ ^ (S.F.j * p) = Real.exp (S.F.j * p * μ) := by
    rw [hr, Real.exp_neg, inv_inv, ← Real.exp_nat_mul]
    push_cast; ring_nf
  have hfe : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => S.F.u (Equiv.sumEmpty (Fin S.F.j) (Fin 0) s)) := isOrthonormalPBasis_comp_equiv _ _ S.F.opb
  have hse : ∀ (T : E →+* H), Sum.elim (fun s => T (S.F.u s)) (Fin.elim0 : Fin 0 → H) =
      fun s => T (S.F.u (Equiv.sumEmpty (Fin S.F.j) (Fin 0) s)) := by
    intro T; funext s
    cases s with
    | inl s => rfl
    | inr i => exact i.elim0
  have apb₁ : IsAlmostOrthonormalPBasis p (fun s => (ψ.comp Φ₁) (S.F.u s)) (Real.exp (S.F.j * p * μ)) := by
    have := hpb (fun s => ι₁ (S.jE (S.F.u s))) (fun s => Φ₁ (S.F.u s))
      (fun s => by rw [h₁, S.hj]; exact norm_le_one_of_isOrthonormalPBasis S.F.opb s) (fun s => S.boundedTaylorEmbedding_orthoPBasis ι₁ h₁ s)
    rw [hfac] at this
    exact this
  have apb₂ : IsAlmostOrthonormalPBasis p (fun s => (ψ.comp Φ₂) (S.F.u s)) (Real.exp (S.F.j * p * μ)) := by
    set w := S.scaleRatio ι₁ ι₂ with hw
    have hw1 : ∀ s, ‖w s‖ = 1 := S.norm_scaleRatio ι₁ ι₂ h₁ h₂
    have hw0 : ∀ s, w s ≠ 0 := fun s h0 => by have := hw1 s; rw [h0, norm_zero] at this; exact zero_ne_one this
    choose v hv using fun s => IsAlgClosed.exists_pow_nat_eq (w s) hp.out.pos
    have hv1 : ∀ s, ‖v s‖ = 1 := fun s => by
      have : ‖v s‖ ^ p = 1 := by rw [← norm_pow, hv, hw1]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).mp this
    set a : Fin S.F.j → Ω := fun s => ι₂ (S.jE (S.F.u s)) / w s with ha
    have hXb : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (X s : MvPowerSeries (Fin S.F.j) Ω) := fun s => ⟨1, fun I => by
      classical
      rw [coeff_X]; split_ifs <;> simp⟩
    set z : Fin S.F.j → (boundedSubring : Subring (MvPowerSeries (Fin S.F.j) Ω)) :=
      fun s => boundedConst (a s) + ⟨X s, hXb s⟩ with hz
    have hzc : ∀ s, (z s : MvPowerSeries (Fin S.F.j) Ω) = C (a s) + X s := fun s => rfl
    have h1 := hpb a z (fun s => by
      rw [ha, norm_div, h₂, S.hj, hw1, div_one]; exact norm_le_one_of_isOrthonormalPBasis S.F.opb s) hzc
    rw [hfac] at h1
    have h2 := isAlmostOrthonormalPBasis_pow_mul_of_norm_eq_one (fun s => ψ (z s)) (fun s => ψ (boundedConst (v s)))
      (fun s => by rw [norm_map_boundedConst ψ r hψ hr0.le hr1.le, hv1]) _ h1
    convert h2 using 2 with s
    rw [RingHom.comp_apply, ← map_pow, ← map_mul]
    congr 1
    apply Subtype.ext
    rw [hΦ₂, rescaledBoundedTaylorEmbedding_orthoPBasis]
    show C (ι₂ (S.jE (S.F.u s))) + C (w s) * X s = (C (v s)) ^ p * (C (a s) + X s)
    rw [← map_pow, hv, mul_add, ← map_mul, ha, mul_div_cancel₀ _ (hw0 s)]
  have tr : ∀ (T : E →+* H), (∀ y, ‖T y‖ = ‖y‖) → IsAlmostOrthonormalPBasis p (fun s => T (S.F.u s)) (Real.exp (S.F.j * p * μ)) →
      IsAlmostOrthonormalPBasis p (Sum.elim (fun s => T (S.F.u s)) (Fin.elim0 : Fin 0 → H)) (Real.exp (S.F.j * p * μ)) := by
    intro T hT hA
    rw [hse T]
    exact isAlmostOrthonormalPBasis_map_of_isOrthonormalPBasis S.F.u _ T (fun y => (hT y).le) S.F.opb hfe _ hA
  have hteq : ∀ i, (ψ.comp Φ₁) (S.F.a (S.F.tIdx i) ⟨0, S.F.m_pos⟩) = (ψ.comp Φ₂) (S.F.a (S.F.tIdx i) ⟨0, S.F.m_pos⟩) := by
    intro i
    obtain ⟨s, hs, hK⟩ := S.ht i
    rw [hs, RingHom.comp_apply, RingHom.comp_apply, hΦ₁, hΦ₂, S.boundedTaylorEmbedding_scale_mul_eq_rescaled_of_mem ι₁ ι₂ h₁ h₂ h s hK]
  have hlink : S.F.AreLinkedOnGround (ψ.comp Φ₁) (ψ.comp Φ₂) := by
    refine ⟨fun i => ?_, max r S.ρ', max_lt hr1 S.hρ', fun c => ?_⟩
    · obtain ⟨i', hi'⟩ := S.F.s0_t i
      rw [hi']; exact hteq i'
    · set y := S.F.al c
      have hy : ‖y‖ ≤ 1 := S.F.al_le c
      have n1 := S.norm_sub_boundedConst_coeff_zero_le ψ r hψ hr0.le hr1.le Φ₁ (fun y I => S.norm_coeff_boundedTaylorEmbedding ι₁ h₁ y I) y
      have n2 := S.norm_sub_boundedConst_coeff_zero_le ψ r hψ hr0.le hr1.le Φ₂ (fun y I => S.norm_coeff_rescaledBoundedTaylorEmbedding ι₁ ι₂ h₁ h₂ y I) y
      rw [hΦ₁, coeff_zero_boundedTaylorEmbedding] at n1
      rw [hΦ₂, coeff_zero_rescaledBoundedTaylorEmbedding] at n2
      have n3 : ‖ψ (boundedConst (ι₁ (S.jE y))) - ψ (boundedConst (ι₂ (S.jE y)))‖ ≤ S.ρ' := by
        rw [← map_sub, ← map_sub, norm_map_boundedConst ψ r hψ hr0.le hr1.le]
        have e : ι₁ (S.jE y) - ι₂ (S.jE y) = ι₁ (S.jE y - S.alp c) - ι₂ (S.jE y - S.alp c) := by
          rw [map_sub, map_sub, h _ (S.halpK c)]; ring
        rw [e]
        refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
        · rw [h₁]; exact S.halp c
        · rw [h₂]; exact S.halp c
      have hry : r * ‖y‖ ≤ max r S.ρ' :=
        (mul_le_of_le_one_right hr0.le hy).trans (le_max_left _ _)
      have e : (ψ.comp Φ₁) y - (ψ.comp Φ₂) y =
          (ψ (Φ₁ y) - ψ (boundedConst (ι₁ (S.jE y)))) + ((ψ (boundedConst (ι₁ (S.jE y))) - ψ (boundedConst (ι₂ (S.jE y)))) -
            (ψ (Φ₂ y) - ψ (boundedConst (ι₂ (S.jE y))))) := by
        simp only [RingHom.comp_apply]; ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (n1.trans hry) ?_)
      refine (norm_sub_le_max _ _).trans (max_le (n3.trans (le_max_right _ _)) (n2.trans hry))
  have cN : ∀ a l I, coeff I ((∑ c, Φ₁ (S.F.M a c) * Φ₂ (S.F.M⁻¹ c l) :
      (boundedSubring : Subring (MvPowerSeries (Fin S.F.j) Ω))) : MvPowerSeries (Fin S.F.j) Ω) =
      tensorProductMap Kc ι₁ ι₂ h (S.matrixRatioTensor a l I) := by
    intro a l I
    rw [S.tensorProductMap_matrixRatioTensor ι₁ ι₂ h₁ h₂ h]
    push_cast; rfl
  have cN' : ∀ a l I, coeff I ((∑ c, Φ₂ (S.F.M a c) * Φ₁ (S.F.M⁻¹ c l) :
      (boundedSubring : Subring (MvPowerSeries (Fin S.F.j) Ω))) : MvPowerSeries (Fin S.F.j) Ω) =
      tensorProductMap Kc ι₁ ι₂ h (S.swappedMatrixRatioTensor a l I) := by
    intro a l I
    rw [S.tensorProductMap_swappedMatrixRatioTensor ι₁ ι₂ h₁ h₂ h]
    push_cast; rfl
  have cA : ∀ r l I, coeff I ((Φ₁ (S.F.a r l) - Φ₂ (S.F.a r l) :
      (boundedSubring : Subring (MvPowerSeries (Fin S.F.j) Ω))) : MvPowerSeries (Fin S.F.j) Ω) =
      tensorProductMap Kc ι₁ ι₂ h (S.relationCoeffTensor r l I) := by
    intro r l I
    rw [S.tensorProductMap_relationCoeffTensor ι₁ ι₂ h₁ h₂ h]
    rfl
  refine ⟨H, iH, iU, ψ.comp Φ₁, ψ.comp Φ₂, fun y => ⟨iso₁ y, iso₂ y⟩, tr _ iso₁ apb₁, tr _ iso₂ apb₂,
    hteq, hlink, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a l β hβ
    rw [map_comp_mul_inv_map_apply ψ S.F.M S.isUnit_det_matrix]
    exact norm_le_of_coeff_mul_pow_degree_le ψ r hψ _ β fun I => by rw [cN]; exact hβ I
  · intro a l β hβ
    rw [map_comp_mul_inv_map_apply ψ S.F.M S.isUnit_det_matrix]
    exact norm_le_of_coeff_mul_pow_degree_le ψ r hψ _ β fun I => by rw [cN']; exact hβ I
  · intro r l β hβ
    rw [RingHom.comp_apply, RingHom.comp_apply, ← map_sub]
    exact norm_le_of_coeff_mul_pow_degree_le ψ _ hψ _ β fun I => by rw [cA]; exact hβ I
  · intro a l I
    rw [map_comp_mul_inv_map_apply ψ S.F.M S.isUnit_det_matrix, ← cN]
    exact norm_coeff_mul_pow_degree_le ψ _ hψ hr0.le hr1.le _ I
  · intro a l I
    rw [map_comp_mul_inv_map_apply ψ S.F.M S.isUnit_det_matrix, ← cN']
    exact norm_coeff_mul_pow_degree_le ψ _ hψ hr0.le hr1.le _ I
  · intro r l hrl I
    have h0 : Φ₁ (S.F.a r l) - Φ₂ (S.F.a r l) = 0 := by
      apply eq_zero_of_map_eq_zero ψ _ hψ hr0 hr1.le
      rw [map_sub, sub_eq_zero]; exact hrl
    rw [← cA, h0]
    rfl

end FrameTaylorData

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.EndpointPairs.EmbeddingPairWindowEstimate

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.EndpointPairs.EmbeddingPairWindowEstimate
open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

variable {p : ℕ} [hp : Fact p.Prime]

namespace FrameTaylorData
variable {N : Type u} [NormedField N] [IsUltrametricDist N] {Kc : Subfield N} {E κ : Type u} [NormedField E]
  [IsUltrametricDist E] [Field κ] [CharP E p] (S : FrameTaylorData p N Kc E κ)

theorem weightedNorm_matrixRatioTensor_le_windowConstant_bound (hOm : ExistsGaussNormFieldBoundedSeries.{u} p) {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω] [CharP Ω p]
    (ι₁ ι₂ : N →+* Ω) (h₁ : ∀ x, ‖ι₁ x‖ = ‖x‖) (h₂ : ∀ x, ‖ι₂ x‖ = ‖x‖) (h : ∀ y ∈ Kc, ι₁ y = ι₂ y)
    (μ : ℝ) (hμ : 0 < μ) (hrz : ∀ r l J, ‖tensorProductMap Kc ι₁ ι₂ h (S.relationCoeffTensor r l J)‖ = 0)
    (hg : ∀ a l (J : Fin S.F.j →₀ ℕ), ‖tensorProductMap Kc ι₁ ι₂ h (S.matrixRatioTensor a l J)‖ * Real.exp (-μ) ^ J.degree ≤ Real.exp S.t₀ ∧
      ‖tensorProductMap Kc ι₁ ι₂ h (S.swappedMatrixRatioTensor a l J)‖ * Real.exp (-μ) ^ J.degree ≤ Real.exp S.t₀) :
    ∀ a l (J : Fin S.F.j →₀ ℕ), ‖tensorProductMap Kc ι₁ ι₂ h (S.matrixRatioTensor a l J)‖ * Real.exp (-μ) ^ J.degree ≤
        Real.exp (S.C₀ * (S.F.j * p * μ)) ∧
      ‖tensorProductMap Kc ι₁ ι₂ h (S.swappedMatrixRatioTensor a l J)‖ * Real.exp (-μ) ^ J.degree ≤ Real.exp (S.C₀ * (S.F.j * p * μ)) := by
  obtain ⟨H, iH, iU, T₁, T₂, hiso, hA1, hA2, _, hlink, hle1, hle2, hleA, hge1, hge2, _⟩ :=
    S.exists_isometric_pair_areLinkedOnGround hOm ι₁ ι₂ h₁ h₂ h μ hμ
  have aeq : ∀ r l, T₁ (S.F.a r l) = T₂ (S.F.a r l) := by
    intro r l
    have := hleA r l 0 fun I => by rw [hrz, zero_mul]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
  have hWin := S.hW H T₁ T₂ Fin.elim0 Fin.elim0 (S.F.j * p * μ) hiso aeq hlink (by positivity) hA1 hA2
    (fun a l => ⟨hle1 a l _ fun I => (hg a l I).1, hle2 a l _ fun I => (hg a l I).2⟩)
  intro a l J
  exact ⟨(hge1 a l J).trans (hWin a l).1, (hge2 a l J).trans (hWin a l).2⟩

theorem tensorProductMap_relationCoeffTensor_eq_zero_of_le (hOm : ExistsGaussNormFieldBoundedSeries.{u} p) (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
    [IsAlgClosed Ω] [CharP Ω p]
    (ι₁ ι₂ : N →+* Ω) (h₁ : ∀ x, ‖ι₁ x‖ = ‖x‖) (h₂ : ∀ x, ‖ι₂ x‖ = ‖x‖) (h : ∀ y ∈ Kc, ι₁ y = ι₂ y)
    (μ : ℝ) (hμ : 0 < μ)
    (hN : ∀ a l (J : Fin S.F.j →₀ ℕ), ‖tensorProductMap Kc ι₁ ι₂ h (S.matrixRatioTensor a l J)‖ * Real.exp (-μ) ^ J.degree ≤ S.R₁)
    (hA : ∀ r l (J : Fin S.F.j →₀ ℕ), ‖tensorProductMap Kc ι₁ ι₂ h (S.relationCoeffTensor r l J)‖ * Real.exp (-μ) ^ J.degree ≤ S.ε₁) :
    ∀ r l J, tensorProductMap Kc ι₁ ι₂ h (S.relationCoeffTensor r l J) = 0 := by
  obtain ⟨H, iH, iU, T₁, T₂, hiso, _, _, ht, hlink, hle1, _, hleA, _, _, hz⟩ := S.exists_isometric_pair_areLinkedOnGround hOm ι₁ ι₂ h₁ h₂ h μ hμ
  obtain ⟨Sx, iS, iSU, iSC, _, f, hf⟩ := hAmb H
  have hdet2 : IsUnit (S.F.M.map T₂).det := isUnit_det_of_lowerTriangular _
    (fun a => by simp only [Matrix.map_apply]; exact (map_ne_zero T₂).mpr (S.F.diag a).2)
    (fun a l hal => by simp only [Matrix.map_apply, S.F.tri a l hal, map_zero])
  have emap : ∀ T : E →+* H, S.F.M.map (f.comp T) = (S.F.M.map T).map f := fun T => by
    ext; rfl
  obtain ⟨r₀, hr₀, hr₀c⟩ := hlink.2
  have hrel := S.hRel Sx (f.comp T₁) (f.comp T₂)
    (fun y => ⟨by rw [RingHom.comp_apply, hf, (hiso y).1], by rw [RingHom.comp_apply, hf, (hiso y).2]⟩)
    (fun i => by rw [RingHom.comp_apply, RingHom.comp_apply, ht i])
    ⟨fun i => by rw [RingHom.comp_apply, RingHom.comp_apply, hlink.1 i],
      r₀, hr₀, fun c => by rw [RingHom.comp_apply, RingHom.comp_apply, ← map_sub, hf]; exact hr₀c c⟩
    (fun a l => by
      rw [emap, emap, inv_map_eq_map_inv f _ hdet2, ← Matrix.map_mul, Matrix.map_apply, hf]
      exact hle1 a l _ (hN a l))
    (fun r l => by
      rw [RingHom.comp_apply, RingHom.comp_apply, ← map_sub, hf]
      exact hleA r l _ (hA r l))
  intro r l J
  exact hz r l (f.injective (hrel r l)) J

noncomputable def scaledWindowConstant : ℝ := S.C₀ * S.F.j * p

def TensorValuesWeightedLE (x : N ⊗[Kc] N → ℝ) (μ β : ℝ) : Prop :=
  ∀ a l (J : Fin S.F.j →₀ ℕ), x (S.matrixRatioTensor a l J) * Real.exp (-μ) ^ J.degree ≤ β ∧
    x (S.swappedMatrixRatioTensor a l J) * Real.exp (-μ) ^ J.degree ≤ β

variable [CharP N p]

theorem matrixRatioTensor_le_one_of_tensorValuesWeightedLE (hOm : ExistsGaussNormFieldBoundedSeries.{u} p) (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) (x : N ⊗[Kc] N → ℝ) (hx : x ∈ tensorSpectrum Kc N N)
    (hrz : ∀ r l J, x (S.relationCoeffTensor r l J) = 0)
    (μ₁ q : ℝ) (hμ₁ : 0 < μ₁) (hμC : S.scaledWindowConstant * μ₁ ≤ S.t₀ / 2) (hq0 : 0 < q) (hq1 : q < 1)
    (hqB : (1 - q) * Real.log S.tensorBound ≤ S.t₀ / 2) (hg : S.TensorValuesWeightedLE x μ₁ (Real.exp S.t₀)) :
    ∀ a l J, x (S.matrixRatioTensor a l J) ≤ 1 ∧ x (S.swappedMatrixRatioTensor a l J) ≤ 1 := by
  obtain ⟨Ω, iΩ, iU, iC, iA, ι₁, ι₂, h₁, h₂, h, hxt⟩ := exists_isometric_embeddings_of_mem_tensorSpectrum Kc hAmb x hx
  have : CharP Ω p := charP_of_injective_ringHom ι₁.injective p
  have st : ∀ μ, 0 < μ → S.TensorValuesWeightedLE x μ (Real.exp S.t₀) → S.TensorValuesWeightedLE x μ (Real.exp (S.scaledWindowConstant * μ)) := by
    intro μ hμ hgx
    have e : S.scaledWindowConstant * μ = S.C₀ * (S.F.j * p * μ) := by unfold scaledWindowConstant; ring
    rw [e]
    unfold TensorValuesWeightedLE at hgx ⊢
    simp only [hxt] at hgx ⊢
    exact S.weightedNorm_matrixRatioTensor_le_windowConstant_bound hOm ι₁ ι₂ h₁ h₂ h μ hμ (fun r l J => by rw [← hxt]; exact hrz r l J) hgx
  have hBx := fun a l J => S.apply_matrixRatioTensor_le_tensorBound hx a l J
  have hCc : 0 ≤ S.scaledWindowConstant := by unfold scaledWindowConstant; have := S.hC₀; positivity
  have it : ∀ k : ℕ, S.TensorValuesWeightedLE x (q ^ k * μ₁) (Real.exp (S.scaledWindowConstant * (q ^ k * μ₁))) := by
    intro k
    induction k with
    | zero => simpa using st μ₁ hμ₁ hg
    | succ k ih =>
      apply st _ (by positivity)
      have hk : q * q ^ k ≤ 1 := by
        rw [← pow_succ']; exact pow_le_one₀ hq0.le hq1.le
      have bound : q * (S.scaledWindowConstant * (q ^ k * μ₁)) + (1 - q) * Real.log S.tensorBound ≤ S.t₀ := by
        have : q * (S.scaledWindowConstant * (q ^ k * μ₁)) ≤ S.scaledWindowConstant * μ₁ := by
          have e : q * (S.scaledWindowConstant * (q ^ k * μ₁)) = S.scaledWindowConstant * μ₁ * (q * q ^ k) := by ring
          rw [e]; exact mul_le_of_le_one_right (by positivity) hk
        linarith
      have e : q ^ (k + 1) * μ₁ = q * (q ^ k * μ₁) := by ring
      intro a l J
      rw [e]
      exact ⟨(mul_exp_pow_le_interpolate (TowerConnectedness.apply_nonneg_of_mem_tensorSpectrum hx _) (hBx a l J).1 S.one_le_tensorBound hq0.le hq1.le _
          (ih a l J).1).trans (Real.exp_le_exp.mpr bound),
        (mul_exp_pow_le_interpolate (TowerConnectedness.apply_nonneg_of_mem_tensorSpectrum hx _) (hBx a l J).2 S.one_le_tensorBound hq0.le hq1.le _
          (ih a l J).2).trans (Real.exp_le_exp.mpr bound)⟩
  intro a l J
  exact ⟨le_one_of_forall_mul_exp_pow_le_exp hq0.le hq1 _ fun k => (it k a l J).1, le_one_of_forall_mul_exp_pow_le_exp hq0.le hq1 _ fun k => (it k a l J).2⟩

end FrameTaylorData

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.EndpointPairs.EmbeddingPairWindowEstimate

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.EndpointPairs.EmbeddingPairWindowEstimate
open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

variable {p : ℕ} [hp : Fact p.Prime]

namespace FrameTaylorData
variable {N : Type u} [NormedField N] [IsUltrametricDist N] {Kc : Subfield N} {E κ : Type u} [NormedField E]
  [IsUltrametricDist E] [Field κ] [CharP E p] (S : FrameTaylorData p N Kc E κ)

def normalizedTensorSet : Set (N ⊗[Kc] N → ℝ) :=
  {x | (∀ a l J, x (S.matrixRatioTensor a l J) ≤ 1 ∧ x (S.swappedMatrixRatioTensor a l J) ≤ 1) ∧ ∀ r l J, x (S.relationCoeffTensor r l J) = 0}

variable [CharP N p]

theorem isClopen_preimage_normalizedTensorSet (hOm : ExistsGaussNormFieldBoundedSeries.{u} p) (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) :
    IsClopen ((↑) ⁻¹' S.normalizedTensorSet : Set (tensorSpectrum Kc N N)) := by
  set B := S.tensorBound
  set L := Real.log B with hL
  have hB1 := S.one_le_tensorBound
  have hL0 : 0 ≤ L := Real.log_nonneg hB1
  have ht₀ := S.ht₀
  have hε₁ := S.hε₁
  have hR₁ := S.hR₁
  set m₀ := min 1 S.ε₁ with hm₀
  have hm0 : 0 < m₀ := lt_min one_pos hε₁
  have hm1 : m₀ ≤ 1 := min_le_left _ _
  set B' := B / m₀ with hB'
  have hB'1 : 1 ≤ B' := by rw [hB', le_div_iff₀ hm0]; linarith
  set L' := Real.log B' with hL'
  have hL'0 : 0 ≤ L' := Real.log_nonneg hB'1
  have hCc : 0 ≤ S.scaledWindowConstant := by unfold scaledWindowConstant; have := S.hC₀; positivity
  set μ₁ := S.t₀ / (2 * (S.scaledWindowConstant + 1)) with hμ₁d
  have hμ₁ : 0 < μ₁ := by positivity
  have hμC : S.scaledWindowConstant * μ₁ ≤ S.t₀ / 2 := by
    rw [hμ₁d, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set q := 1 - S.t₀ / (2 * (L + S.t₀)) with hqd
  have hfr : S.t₀ / (2 * (L + S.t₀)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by
    have : 0 < S.t₀ / (2 * (L + S.t₀)) := by positivity
    linarith
  have hqB : (1 - q) * L ≤ S.t₀ / 2 := by
    rw [hqd, sub_sub_cancel, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set Nd := ⌈L' / μ₁⌉₊ with hN
  have far : ∀ I : Fin S.F.j →₀ ℕ, Nd < I.degree → B * Real.exp (-μ₁) ^ I.degree ≤ m₀ := by
    intro I hI
    have h1 : Real.exp (-μ₁) ^ I.degree ≤ Real.exp (-μ₁) ^ Nd :=
      pow_le_pow_of_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)) hI.le
    have h2 : Real.exp (-μ₁) ^ Nd ≤ B'⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_log (by linarith : (0:ℝ) < B'), ← Real.exp_neg,
        Real.exp_le_exp, ← hL']
      have : L' / μ₁ ≤ Nd := Nat.le_ceil _
      rw [div_le_iff₀ hμ₁] at this
      nlinarith
    have h3 : B * B'⁻¹ = m₀ := by rw [hB', inv_div, mul_div_cancel₀ _ (by linarith : B ≠ 0)]
    calc B * Real.exp (-μ₁) ^ I.degree ≤ B * B'⁻¹ :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by linarith)
      _ = m₀ := h3
  have Sfin := Finsupp.finite_of_degree_le (σ := Fin S.F.j) Nd
  let V1 : Set (N ⊗[Kc] N → ℝ) := ⋂ a, ⋂ l, ⋂ I ∈ {I : Fin S.F.j →₀ ℕ | I.degree ≤ Nd},
    ({x | x (S.matrixRatioTensor a l I) * Real.exp (-μ₁) ^ I.degree < min (Real.exp S.t₀) S.R₁} ∩
      {x | x (S.swappedMatrixRatioTensor a l I) * Real.exp (-μ₁) ^ I.degree < Real.exp S.t₀})
  let V2 : Set (N ⊗[Kc] N → ℝ) := ⋂ r, ⋂ l, ⋂ I ∈ {I : Fin S.F.j →₀ ℕ | I.degree ≤ Nd},
    {x | x (S.relationCoeffTensor r l I) * Real.exp (-μ₁) ^ I.degree < S.ε₁}
  have hVo : IsOpen (V1 ∩ V2) :=
    (isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun l => Sfin.isOpen_biInter fun I _ =>
      (isOpen_lt ((continuous_apply _).mul continuous_const) continuous_const).inter
        (isOpen_lt ((continuous_apply _).mul continuous_const) continuous_const)).inter
    (isOpen_iInter_of_finite fun r => isOpen_iInter_of_finite fun l => Sfin.isOpen_biInter fun I _ =>
      isOpen_lt ((continuous_apply _).mul continuous_const) continuous_const)
  have hUc : IsClosed S.normalizedTensorSet := by
    have e : S.normalizedTensorSet = (⋂ a, ⋂ l, ⋂ I, ({x : N ⊗[Kc] N → ℝ | x (S.matrixRatioTensor a l I) ≤ 1} ∩
        {x | x (S.swappedMatrixRatioTensor a l I) ≤ 1})) ∩ ⋂ r, ⋂ l, ⋂ I, {x : N ⊗[Kc] N → ℝ | x (S.relationCoeffTensor r l I) = 0} := by
      ext x; simp [normalizedTensorSet]
    rw [e]
    exact (isClosed_iInter fun a => isClosed_iInter fun l => isClosed_iInter fun I =>
      (isClosed_le (continuous_apply _) continuous_const).inter
        (isClosed_le (continuous_apply _) continuous_const)).inter
      (isClosed_iInter fun r => isClosed_iInter fun l => isClosed_iInter fun I =>
        isClosed_eq (continuous_apply _) continuous_const)
  have he1 : (1 : ℝ) < Real.exp S.t₀ := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr ht₀
  have hw1 : ∀ I : Fin S.F.j →₀ ℕ, Real.exp (-μ₁) ^ I.degree ≤ 1 := fun I =>
    pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))
  have hw0 : ∀ I : Fin S.F.j →₀ ℕ, 0 ≤ Real.exp (-μ₁) ^ I.degree := fun I => by positivity
  have heq : ∀ x ∈ tensorSpectrum Kc N N, x ∈ S.normalizedTensorSet ↔ x ∈ V1 ∩ V2 := by
    intro x hx
    constructor
    · intro hU
      refine ⟨?_, ?_⟩
      · simp only [V1, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
        intro a l I _
        exact ⟨lt_of_le_of_lt ((mul_le_of_le_one_right (TowerConnectedness.apply_nonneg_of_mem_tensorSpectrum hx _) (hw1 I)).trans
            (hU.1 a l I).1) (lt_min he1 hR₁),
          lt_of_le_of_lt ((mul_le_of_le_one_right (TowerConnectedness.apply_nonneg_of_mem_tensorSpectrum hx _) (hw1 I)).trans (hU.1 a l I).2) he1⟩
      · simp only [V2, Set.mem_iInter, Set.mem_ofPred_eq]
        intro r l I _
        rw [hU.2 r l I, zero_mul]; exact hε₁
    · rintro ⟨hV1, hV2⟩
      simp only [V1, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq] at hV1
      simp only [V2, Set.mem_iInter, Set.mem_ofPred_eq] at hV2
      obtain ⟨Ω, iΩ, iU, iC, iA, ι₁, ι₂, h₁, h₂, h, hxt⟩ := exists_isometric_embeddings_of_mem_tensorSpectrum Kc hAmb x hx
      have : CharP Ω p := charP_of_injective_ringHom ι₁.injective p
      have tailB : ∀ (y : ℝ) (I : Fin S.F.j →₀ ℕ), 0 ≤ y → y ≤ B → Nd < I.degree →
          y * Real.exp (-μ₁) ^ I.degree ≤ m₀ := fun y I hy0 hyB hI =>
        (mul_le_mul_of_nonneg_right hyB (hw0 I)).trans (far I hI)
      have hrz0 := S.tensorProductMap_relationCoeffTensor_eq_zero_of_le hOm hAmb ι₁ ι₂ h₁ h₂ h μ₁ hμ₁
        (fun a l J => by
          rw [← hxt]
          by_cases hJ : J.degree ≤ Nd
          · exact ((hV1 a l J hJ).1.le).trans (min_le_right _ _)
          · exact (tailB _ J (TowerConnectedness.apply_nonneg_of_mem_tensorSpectrum hx _) (S.apply_matrixRatioTensor_le_tensorBound hx a l J).1 (not_le.mp hJ)).trans
              (hm1.trans hR₁.le))
        (fun r l J => by
          rw [← hxt]
          by_cases hJ : J.degree ≤ Nd
          · exact (hV2 r l J hJ).le
          · exact (tailB _ J (TowerConnectedness.apply_nonneg_of_mem_tensorSpectrum hx _) (S.apply_relationCoeffTensor_le_tensorBound hx r l J) (not_le.mp hJ)).trans
              (min_le_right _ _))
      have hrz : ∀ r l J, x (S.relationCoeffTensor r l J) = 0 := fun r l J => by rw [hxt, hrz0, norm_zero]
      refine ⟨S.matrixRatioTensor_le_one_of_tensorValuesWeightedLE hOm hAmb x hx hrz μ₁ q hμ₁ hμC hq0 hq1 hqB ?_, hrz⟩
      intro a l I
      by_cases hI : I.degree ≤ Nd
      · exact ⟨((hV1 a l I hI).1.le).trans (min_le_left _ _), (hV1 a l I hI).2.le⟩
      · have hBx := S.apply_matrixRatioTensor_le_tensorBound hx a l I
        exact ⟨(tailB _ I (TowerConnectedness.apply_nonneg_of_mem_tensorSpectrum hx _) hBx.1 (not_le.mp hI)).trans (hm1.trans he1.le),
          (tailB _ I (TowerConnectedness.apply_nonneg_of_mem_tensorSpectrum hx _) hBx.2 (not_le.mp hI)).trans (hm1.trans he1.le)⟩
  have hpre : ((↑) ⁻¹' S.normalizedTensorSet : Set (tensorSpectrum Kc N N)) = (↑) ⁻¹' (V1 ∩ V2) := by
    ext ⟨x, hx⟩
    exact heq x hx
  exact ⟨hUc.preimage continuous_subtype_val, hpre ▸ hVo.preimage continuous_subtype_val⟩

end FrameTaylorData

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.EndpointPairs.EmbeddingPairWindowEstimate

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.EndpointPairs.EmbeddingPairWindowEstimate
open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

variable {p : ℕ} [hp : Fact p.Prime]

namespace FrameTaylorData
variable {N : Type u} [NormedField N] [IsUltrametricDist N] {Kc : Subfield N} {E κ : Type u} [NormedField E]
  [IsUltrametricDist E] [Field κ] (S : FrameTaylorData p N Kc E κ)

theorem rescaledBoundedTaylorEmbedding_id : S.rescaledBoundedTaylorEmbedding (RingHom.id N) (RingHom.id N) (fun _ => rfl) (fun _ => rfl) =
    S.boundedTaylorEmbedding (RingHom.id N) (fun _ => rfl) := by
  apply RingHom.ext
  intro y
  apply Subtype.ext
  simp only [rescaledBoundedTaylorEmbedding, RingHom.comp_apply, coe_boundedRescale]
  have hw : S.scaleRatio (RingHom.id N) (RingHom.id N) = 1 := by
    funext s
    simp [scaleRatio, div_self ((map_ne_zero S.jE).mpr (S.hlam s))]
  rw [hw, rescale_one]
  rfl

theorem sum_boundedTaylorEmbedding_matrix_mul_inv (a l : Fin S.F.m) :
    (∑ c, (S.boundedTaylorEmbedding (RingHom.id N) (fun _ => rfl) (S.F.M a c) : MvPowerSeries (Fin S.F.j) N) *
      (S.boundedTaylorEmbedding (RingHom.id N) (fun _ => rfl) (S.F.M⁻¹ c l) : MvPowerSeries (Fin S.F.j) N)) =
      (S.boundedTaylorEmbedding (RingHom.id N) (fun _ => rfl) ((1 : Matrix (Fin S.F.m) (Fin S.F.m) E) a l) :
        MvPowerSeries (Fin S.F.j) N) := by
  rw [← Matrix.mul_nonsing_inv S.F.M S.isUnit_det_matrix, Matrix.mul_apply, map_sum]
  push_cast
  simp only [map_mul]
  push_cast
  rfl

theorem norm_one_apply_le_one (a l : Fin S.F.m) : ‖(1 : Matrix (Fin S.F.m) (Fin S.F.m) E) a l‖ ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem diagonal_mem_normalizedTensorSet : (fun t => ‖tensorProductMap Kc (RingHom.id N) (RingHom.id N) (fun _ _ => rfl) t‖) ∈ S.normalizedTensorSet := by
  refine ⟨fun a l J => ⟨?_, ?_⟩, fun r l J => ?_⟩
  · show ‖tensorProductMap Kc (RingHom.id N) (RingHom.id N) (fun _ _ => rfl) (S.matrixRatioTensor a l J)‖ ≤ 1
    rw [S.tensorProductMap_matrixRatioTensor _ _ (fun _ => rfl) (fun _ => rfl), rescaledBoundedTaylorEmbedding_id, sum_boundedTaylorEmbedding_matrix_mul_inv, norm_coeff_boundedTaylorEmbedding]
    exact (S.htay _ _).trans (S.norm_one_apply_le_one a l)
  · show ‖tensorProductMap Kc (RingHom.id N) (RingHom.id N) (fun _ _ => rfl) (S.swappedMatrixRatioTensor a l J)‖ ≤ 1
    rw [S.tensorProductMap_swappedMatrixRatioTensor _ _ (fun _ => rfl) (fun _ => rfl), rescaledBoundedTaylorEmbedding_id, sum_boundedTaylorEmbedding_matrix_mul_inv, norm_coeff_boundedTaylorEmbedding]
    exact (S.htay _ _).trans (S.norm_one_apply_le_one a l)
  · show ‖tensorProductMap Kc (RingHom.id N) (RingHom.id N) (fun _ _ => rfl) (S.relationCoeffTensor r l J)‖ = 0
    rw [S.tensorProductMap_relationCoeffTensor _ _ (fun _ => rfl) (fun _ => rfl), rescaledBoundedTaylorEmbedding_id, sub_self, map_zero, norm_zero]

theorem matrixRatioTensor_zero (a l : Fin S.F.m) : S.matrixRatioTensor a l 0 = ∑ c, S.jE (S.F.M a c) ⊗ₜ[Kc] S.jE (S.F.M⁻¹ c l) := by
  simp [matrixRatioTensor, coeff_zero_eq_constantCoeff_apply, S.htay0, S.scalePow_zero]

theorem swappedMatrixRatioTensor_zero (a l : Fin S.F.m) : S.swappedMatrixRatioTensor a l 0 = ∑ c, S.jE (S.F.M⁻¹ c l) ⊗ₜ[Kc] S.jE (S.F.M a c) := by
  simp [swappedMatrixRatioTensor, coeff_zero_eq_constantCoeff_apply, S.htay0, S.scalePow_zero]

theorem relationCoeffTensor_zero (r : Fin S.F.M1) (l : Fin S.F.m) :
    S.relationCoeffTensor r l 0 = S.jE (S.F.a r l) ⊗ₜ[Kc] (1 : N) + (-1 : N) ⊗ₜ[Kc] S.jE (S.F.a r l) := by
  simp [relationCoeffTensor, coeff_zero_eq_constantCoeff_apply, S.htay0, S.scalePow_zero]

theorem norm_matrixRatio_le_one_of_mem_normalizedTensorSet {Ω : Type u} [NormedField Ω] (ι₁ ι₂ : N →+* Ω) (h : ∀ y ∈ Kc, ι₁ y = ι₂ y)
    (hU : (fun t => ‖tensorProductMap Kc ι₁ ι₂ h t‖) ∈ S.normalizedTensorSet) :
    (∀ a l, ‖((S.F.M.map S.jE).map ι₁ * ((S.F.M.map S.jE).map ι₂)⁻¹) a l‖ ≤ 1 ∧
      ‖((S.F.M.map S.jE).map ι₂ * ((S.F.M.map S.jE).map ι₁)⁻¹) a l‖ ≤ 1) ∧
    ∀ r l, ι₁ (S.jE (S.F.a r l)) = ι₂ (S.jE (S.F.a r l)) := by
  have hd : IsUnit (S.F.M.map S.jE).det := isUnit_det_of_lowerTriangular _
    (fun a => by simp only [Matrix.map_apply]; exact (map_ne_zero S.jE).mpr (S.F.diag a).2)
    (fun a l hal => by simp only [Matrix.map_apply, S.F.tri a l hal, map_zero])
  have e1 : (S.F.M.map S.jE)⁻¹ = S.F.M⁻¹.map S.jE := inv_map_eq_map_inv S.jE S.F.M S.isUnit_det_matrix
  refine ⟨fun a l => ⟨?_, ?_⟩, fun r l => ?_⟩
  · have h0 := (hU.1 a l 0).1
    simp only [matrixRatioTensor_zero, map_sum, tensorProductMap_tmul] at h0
    rw [inv_map_eq_map_inv ι₂ _ hd, e1, Matrix.mul_apply]
    simpa using h0
  · have h0 := (hU.1 a l 0).2
    simp only [swappedMatrixRatioTensor_zero, map_sum, tensorProductMap_tmul] at h0
    rw [inv_map_eq_map_inv ι₁ _ hd, e1, Matrix.mul_apply]
    convert h0 using 2
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [mul_comm]
  · have h0 := hU.2 r l 0
    simp only [relationCoeffTensor_zero, map_add, tensorProductMap_tmul, map_one, mul_one, map_neg, neg_one_mul] at h0
    rw [← sub_eq_add_neg] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)

end FrameTaylorData

theorem norm_map_mul_inv_map_diagonalNormalized_le {L Ω : Type u} [Field L] [NormedField Ω] {m : ℕ} (M : Matrix (Fin m) (Fin m) L)
    (hd : ∀ a, M a a ≠ 0) (i₁ i₂ : L →+* Ω) (nM : Fin m → ℝ)
    (h₁ : ∀ a, ‖i₁ (M a a)‖ = nM a) (h₂ : ∀ a, ‖i₂ (M a a)‖ = nM a)
    (hN : ∀ a l, ‖(M.map i₁ * (M.map i₂)⁻¹) a l‖ ≤ 1) (a l : Fin m) :
    ‖((Matrix.of fun a l => (M a a)⁻¹ * M a l).map i₁ * ((Matrix.of fun a l => (M a a)⁻¹ * M a l).map i₂)⁻¹) a l‖
      ≤ (nM a)⁻¹ / (nM l)⁻¹ := by
  have hd₂ : ∀ a, i₂ (M a a) ≠ 0 := fun a => (map_ne_zero i₂).mpr (hd a)
  have em : ∀ i : L →+* Ω, (Matrix.of fun a l => (M a a)⁻¹ * M a l).map i =
      Matrix.diagonal (fun a => (i (M a a))⁻¹) * M.map i := by
    intro i; ext a l
    simp [Matrix.diagonal_mul, map_mul, map_inv₀]
  have hinvD : (Matrix.diagonal (fun a => (i₂ (M a a))⁻¹))⁻¹ = Matrix.diagonal (fun a => i₂ (M a a)) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one using 2
    funext a
    exact mul_inv_cancel₀ (hd₂ a)
  rw [em, em, Matrix.mul_inv_rev, hinvD, ← Matrix.mul_assoc, Matrix.mul_assoc _ (M.map i₁), Matrix.mul_diagonal,
    Matrix.diagonal_mul, norm_mul, norm_mul, norm_inv, h₁, h₂]
  have hn0 : 0 ≤ nM l := by rw [← h₂]; exact norm_nonneg _
  have hna : 0 ≤ (nM a)⁻¹ := by rw [← h₂]; exact inv_nonneg.mpr (norm_nonneg _)
  have hNa := hN a l
  calc (nM a)⁻¹ * ‖(M.map i₁ * (M.map i₂)⁻¹) a l‖ * nM l ≤ (nM a)⁻¹ * 1 * nM l := by
        gcongr
    _ = (nM a)⁻¹ / (nM l)⁻¹ := by rw [div_inv_eq_mul, mul_one]

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.EndpointPairs.EmbeddingPairWindowEstimate

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.FFiniteRings.GroundFieldChange.EndpointPairs.EmbeddingPairWindowEstimate

variable (p : ℕ) [Fact p.Prime]

theorem separablePairAgreementDiagonalNormalized_of_taylorMap (hOm : ExistsGaussNormFieldBoundedSeries.{u} p) (hTay : ExistsTaylorMapOrthonormalPBasis.{u} p) (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) (hWP : MovingWindowOfIsWoundCompleteTargets.{u} p)
    (hCl : Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.ClopenNbhdDiagonalFiniteNontrivialBase.{u} p) : SeparablePairAgreementDiagonalNormalized.{u} p := by
  intro N _ _ _ _ κ _ K' F t lam alp ρ' Eplus _ hIbar hWound hRC hON hlam ht hρ' _ halp hEc htE halpE hnt
  have hCK : CharP K' p := K'.subtype.charP Subtype.val_injective p
  obtain ⟨C₀, t₀, hC₀, ht₀, hW⟩ := (windowEstimateWithoutPerfectAgreement_zero_iff F).mp (hWP K' κ F hIbar hON hWound 0)
  obtain ⟨R₁, ε₁, hR₁, hε₁, hRel⟩ := (embeddingPairsAgreeOnRelationCoeffs_iff F).mp hRC
  obtain ⟨tay, htay0, htayu, htay, _⟩ := hTay K' F.j F.u F.opb
  have hlamC : ∀ s, tay (lam s) = MvPowerSeries.C (lam s) := fun s =>
    map_eq_C_of_forall_exists_pow_pow_eq tay htay0 (lam s) fun k => by
      obtain ⟨w, _, hw⟩ := exists_pow_pow_eq_of_forall_exists_pow_eq F.P F.perf k _ (hlam s).1
      exact ⟨w, hw⟩
  let S : FrameTaylorData p N Eplus K' κ :=
    { F := F, C₀ := C₀, t₀ := t₀, hC₀ := hC₀, ht₀ := ht₀, hW := hW, R₁ := R₁, ε₁ := ε₁, hR₁ := hR₁,
      hε₁ := hε₁, hRel := hRel, jE := K'.subtype, hj := fun _ => rfl, taylor := tay, htay := htay,
      htay0 := htay0, htayu := htayu, lam := lam, hlam := fun s => (hlam s).2.1, hlamC := hlamC,
      ht := fun i => by
        obtain ⟨s, hs⟩ := ht i
        refine ⟨s, by rw [hs, (hlam s).2.2], ?_⟩
        rw [← (hlam s).2.2]; exact htE s,
      alp := alp, halpK := halpE, ρ' := ρ', hρ' := hρ',
      halp := fun c => by rw [norm_sub_rev]; exact halp c }
  have : CompleteSpace Eplus := hEc.completeSpace_coe
  have : CharP Eplus p := Eplus.subtype.charP Subtype.val_injective p
  have : IsUltrametricDist Eplus :=
    ⟨fun x y w => IsUltrametricDist.dist_triangle_max (x : N) (y : N) (w : N)⟩
  let iNA : NormedAlgebra Eplus N :=
    { (inferInstance : Algebra Eplus N) with
      norm_smul_le := fun c x => by rw [Algebra.smul_def, norm_mul]; exact le_rfl }
  have hbig : ∃ c : Eplus, 1 < ‖c‖ := by
    obtain ⟨x, hx, hx0, hx1⟩ := hnt
    rcases lt_or_gt_of_ne hx1 with h | h
    · refine ⟨⟨x⁻¹, Eplus.inv_mem hx⟩, ?_⟩
      show 1 < ‖x⁻¹‖
      rw [norm_inv]
      exact one_lt_inv₀ (norm_pos_iff.mpr hx0) |>.mpr h
    · exact ⟨⟨x, hx⟩, h⟩
  have hclo := S.isClopen_preimage_normalizedTensorSet hOm hAmb
  have e : (fun z : N ⊗[Eplus] N => ‖Algebra.TensorProduct.lmul' (S := N) Eplus z‖) =
      fun z => ‖tensorProductMap Eplus (RingHom.id N) (RingHom.id N) (fun _ _ => rfl) z‖ := by
    funext z
    congr 1
  have hdiag : (fun z : N ⊗[Eplus] N => ‖Algebra.TensorProduct.lmul' (S := N) Eplus z‖) ∈ S.normalizedTensorSet := by
    rw [e]; exact S.diagonal_mem_normalizedTensorSet
  obtain ⟨s, hs, hsU⟩ := hCl Eplus N S.normalizedTensorSet hbig hclo hdiag
  obtain ⟨θ, hθ, hsK1, _⟩ := exists_isSeparable_primitive_element_of_finset Eplus s hs
  refine ⟨θ, hθ, ?_⟩
  intro Ω _ _ ι₁ ι₂ hiso hag
  have hagc : ∀ y ∈ Eplus, ι₁ y = ι₂ y := fun y hy => hag y (le_sup_left (a := Eplus) hy)
  have hU : (fun z => ‖tensorProductMap Eplus ι₁ ι₂ hagc z‖) ∈ S.normalizedTensorSet := by
    apply hsU _ (norm_tensorProductMap_mem_tensorSpectrum Eplus ι₁ ι₂ (fun x => (hiso x).1) (fun x => (hiso x).2) hagc)
    intro a ha
    show ‖tensorProductMap Eplus ι₁ ι₂ hagc (a ⊗ₜ 1 - 1 ⊗ₜ a)‖ = 0
    rw [map_sub, tensorProductMap_tmul, tensorProductMap_tmul, map_one, map_one, mul_one, one_mul, hag a (hsK1 a ha),
      sub_self, norm_zero]
  obtain ⟨hN, hA⟩ := S.norm_matrixRatio_le_one_of_mem_normalizedTensorSet ι₁ ι₂ hagc hU
  have emm : (Matrix.of fun a l => ((F.M a a)⁻¹ * F.M a l : K')).map K'.subtype =
      Matrix.of fun a l => ((F.M.map K'.subtype) a a)⁻¹ * (F.M.map K'.subtype) a l := by
    ext a l; simp
  have hd : ∀ a, (F.M.map K'.subtype) a a ≠ 0 := fun a => by
    simp only [Matrix.map_apply]; exact (map_ne_zero K'.subtype).mpr (F.diag a).2
  refine ⟨⟨fun a => ?_, fun a l => ?_, fun a l => ?_⟩, fun r l => hA r l⟩
  · exact hagc _ (htE a)
  · rw [emm]
    exact norm_map_mul_inv_map_diagonalNormalized_le (F.M.map K'.subtype) hd ι₁ ι₂ (fun a => ‖((F.M a a : K') : N)‖)
      (fun a => (hiso _).1) (fun a => (hiso _).2) (fun a l => (hN a l).1) a l
  · rw [emm]
    exact norm_map_mul_inv_map_diagonalNormalized_le (F.M.map K'.subtype) hd ι₂ ι₁ (fun a => ‖((F.M a a : K') : N)‖)
      (fun a => (hiso _).2) (fun a => (hiso _).1) (fun a l => (hN a l).2) a l

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

variable (p : ℕ) [Fact p.Prime]

theorem separablePairAgreementDiagonalNormalized_of_algClosed (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) (hWP : MovingWindowOfIsWoundCompleteTargets.{u} p) (hCl : Desingularization.LogResolution.FFiniteRings.WeierstrassNoetherNormalization.ClopenNbhdDiagonalFiniteNontrivialBase.{u} p) :
    SeparablePairAgreementDiagonalNormalized.{u} p :=
  separablePairAgreementDiagonalNormalized_of_taylorMap p existsGaussNormFieldBoundedSeries exists_taylorMap_orthonormalPBasis hAmb hWP hCl

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

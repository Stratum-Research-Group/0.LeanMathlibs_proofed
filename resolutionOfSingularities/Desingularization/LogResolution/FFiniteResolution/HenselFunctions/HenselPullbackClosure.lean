import Mathlib
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.SharpPresentation
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.TaylorTwist
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.TaylorUniqueness
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitFunctionClosure
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.DegenerateTaylorDatum
open MvPolynomial Filter Topology

universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.PullbackClosure

open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorHom

variable {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A] {F : Type u} [NormedField F]
  [IsUltrametricDist F]

local instance (priority := 10) instNonarchimedeanRing : NonarchimedeanRing F where
  toIsTopologicalRing := inferInstance
  is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean

theorem norm_eval₂_sub_aeval_lt_one {σ : Type*} (π : A →+* F) (hπ : ∀ a, ‖π a‖ ≤ 1) (v : σ → F) (g : σ → A)
    (hv : ∀ x, ‖v x - π (g x)‖ < 1) (p : MvPolynomial σ A) :
    ‖eval₂ π v p - π (aeval g p)‖ < 1 ∧ ‖eval₂ π v p‖ ≤ 1 := by
  have hv1 : ∀ x, ‖v x‖ ≤ 1 := fun x => by
    have : v x = (v x - π (g x)) + π (g x) := by ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hv x).le (hπ _))
  induction p using MvPolynomial.induction_on with
  | C a => simp [hπ a]
  | add p q hp hq =>
    refine ⟨?_, ?_⟩
    · rw [eval₂_add, map_add, map_add, add_sub_add_comm]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hp.1 hq.1)
    · rw [eval₂_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp.2 hq.2)
  | mul_X p x hp =>
    refine ⟨?_, ?_⟩
    · rw [eval₂_mul, eval₂_X, map_mul, map_mul, aeval_X]
      have e : eval₂ π v p * v x - π (aeval g p) * π (g x) =
          eval₂ π v p * (v x - π (g x)) + (eval₂ π v p - π (aeval g p)) * π (g x) := by ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
      · rw [norm_mul]
        calc ‖eval₂ π v p‖ * ‖v x - π (g x)‖ ≤ 1 * ‖v x - π (g x)‖ :=
              mul_le_mul_of_nonneg_right hp.2 (norm_nonneg _)
          _ < 1 := by rw [one_mul]; exact hv x
      · rw [norm_mul]
        calc ‖eval₂ π v p - π (aeval g p)‖ * ‖π (g x)‖ ≤ ‖eval₂ π v p - π (aeval g p)‖ * 1 :=
              mul_le_mul_of_nonneg_left (hπ _) (norm_nonneg _)
          _ < 1 := by rw [mul_one]; exact hp.1
    · rw [eval₂_mul, eval₂_X, norm_mul]
      calc ‖eval₂ π v p‖ * ‖v x‖ ≤ 1 * 1 := mul_le_mul hp.2 (hv1 x) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1

theorem summable_and_norm_tsum_sub_lt_one [CompleteSpace F] {n : ℕ} (c : (Fin n →₀ ℕ) → F) (hc : ∀ d, ‖c d‖ ≤ 1)
    (σ : Fin n → F) (hσ : ∀ i, ‖σ i‖ < 1) :
    Summable (fun d => c d * monomialValue σ d) ∧ ‖(∑' d, c d * monomialValue σ d) - c 0‖ < 1 := by
  classical
  set s : NNReal := Finset.univ.sup fun b => ‖σ b‖₊ with hs
  have hs1 : s < 1 := by
    rw [hs, Finset.sup_lt_iff (by norm_num)]
    intro b _
    have := hσ b
    rw [← coe_nnnorm] at this
    exact_mod_cast this
  have hr : ∀ b, ‖σ b‖ ≤ (s : ℝ) := fun b => by
    rw [← coe_nnnorm]
    exact_mod_cast Finset.le_sup (f := fun b => ‖σ b‖₊) (Finset.mem_univ b)
  have hr0 : (0 : ℝ) ≤ s := s.2
  have hr1 : (s : ℝ) < 1 := by exact_mod_cast hs1
  have hb : ∀ d, ‖c d * monomialValue σ d‖ ≤ (s : ℝ) ^ (∑ b, d b) := fun d => by
    rw [norm_mul]
    calc ‖c d‖ * ‖monomialValue σ d‖ ≤ 1 * (s : ℝ) ^ (∑ b, d b) :=
          mul_le_mul (hc d) (norm_monomialValue_le σ s hr d) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hS : Summable (fun d => c d * monomialValue σ d) := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    have h1 : Tendsto (fun n : Fin n →₀ ℕ => (s : ℝ) ^ (∑ b, n b)) cofinite (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp (tendsto_sum_degree_cofinite_atTop n)
    exact squeeze_zero_norm hb h1
  refine ⟨hS, ?_⟩
  rw [hS.tsum_eq_add_tsum_ite 0]
  have h0 : c 0 * monomialValue σ 0 = c 0 := by simp [monomialValue_zero]
  rw [h0, add_sub_cancel_left]
  refine lt_of_le_of_lt (norm_tsum_le_of_forall_le _ s hr0 fun d => ?_) hr1
  split_ifs with hd
  · simpa using hr0
  · refine (hb d).trans ?_
    have : 1 ≤ ∑ b, d b := by
      by_contra h
      push Not at h
      apply hd
      ext b
      have := Finset.single_le_sum (f := fun b => d b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    calc (s : ℝ) ^ (∑ b, d b) ≤ (s : ℝ) ^ 1 := pow_le_pow_of_le_one hr0 hr1.le this
      _ = s := pow_one _

theorem norm_sub_lt_one_of_existsUniqueSolution [CompleteSpace F] {I : Ideal A} (hS : ExistsUniqueSolution κ I (F := F))
    (f : (A →+* F) → F) (a : A) (hf : IsPresentedFunctionWithResidue κ I f a) (π : A →+* F) (hπ : IsAdmissible I π) :
    ‖f π - π a‖ < 1 ∧ ‖f π‖ ≤ 1 := by
  obtain ⟨P, z, hz, hfz⟩ := hf
  obtain ⟨y, hy, -⟩ := hS P π hπ
  rw [hfz π hπ y hy]
  have hyarg : ∀ l i, ‖y (P.arg l i)‖ < 1 := fun l i => by
    have : y (P.arg l i) = (y (P.arg l i) - π (P.y₀ (P.arg l i))) + π (P.y₀ (P.arg l i)) := by ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hy.2 _) (hπ.2 _ (P.harg l i)))
  have hv : ∀ x, ‖Sum.elim y (P.seriesValue π y) x - π (Sum.elim P.y₀ (fun l => algebraMap κ A (P.φ l 0)) x)‖ < 1 := by
    rintro (j | l)
    · exact hy.2 j
    · have := (summable_and_norm_tsum_sub_lt_one (fun d => π (algebraMap κ A (P.φ l d))) (fun d => hπ.1 _)
        (fun i => y (P.arg l i)) (hyarg l)).2
      exact this
  obtain ⟨h1, h2⟩ := norm_eval₂_sub_aeval_lt_one π hπ.1 _ _ hv z
  refine ⟨?_, h2⟩
  have e : eval₂ π (Sum.elim y (P.seriesValue π y)) z - π a =
      (eval₂ π (Sum.elim y (P.seriesValue π y)) z - π (aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) z)) +
        π (aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) z - a) := by
    rw [map_sub]; ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 (hπ.2 _ hz))

theorem isAdmissible_pullback_of_existsUniqueSolution [CompleteSpace F] {I : Ideal A} (hS : ExistsUniqueSolution κ I (F := F)) {B : Type u} [CommRing B] (J : Ideal B)
    (T : (A →+* F) → (B →+* F)) (τ : B →+* A ⧸ I)
    (h1 : ∀ b a, Ideal.Quotient.mk I a = τ b → IsPresentedFunctionWithResidue κ I (fun π => T π b) a) (hJ : ∀ b ∈ J, τ b = 0) :
    ∀ π, IsAdmissible I π → IsAdmissible J (T π) :=
  isAdmissible_pullback_of_residue_bound I J T τ (fun f a hf π hπ => norm_sub_lt_one_of_existsUniqueSolution hS f a hf π hπ) h1 hJ

lemma tendsto_sum_add_sum_cofinite_atTop (n e : ℕ) :
    Tendsto (fun D : (Fin n →₀ ℕ) × (Fin e →₀ ℕ) => (∑ b, D.1 b) + ∑ b, D.2 b) cofinite atTop := by
  rw [tendsto_atTop]
  intro N
  rw [Filter.eventually_cofinite]
  refine ((Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun _ : Fin n => N)).prod
    (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun _ : Fin e => N))).subset ?_
  intro D hD
  simp only [Set.mem_ofPred_eq, not_le] at hD
  simp only [Set.mem_prod, Set.mem_Iic]
  refine ⟨fun b => ?_, fun b => ?_⟩
  · have hb : (Finsupp.equivFunOnFinite.symm fun _ : Fin n => N) b = N := by simp
    rw [hb]
    have := Finset.single_le_sum (f := fun b => D.1 b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
    omega
  · have hb : (Finsupp.equivFunOnFinite.symm fun _ : Fin e => N) b = N := by simp
    rw [hb]
    have := Finset.single_le_sum (f := fun b => D.2 b) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
    omega

lemma exists_lt_one_forall_norm_le {n : ℕ} (σ : Fin n → F) (hσ : ∀ i, ‖σ i‖ < 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ i, ‖σ i‖ ≤ r := by
  set s : NNReal := Finset.univ.sup fun b => ‖σ b‖₊ with hs
  have hs1 : s < 1 := by
    rw [hs, Finset.sup_lt_iff (by norm_num)]
    intro b _
    have := hσ b
    rw [← coe_nnnorm] at this
    exact_mod_cast this
  refine ⟨s, s.2, by exact_mod_cast hs1, fun b => ?_⟩
  rw [← coe_nnnorm]
  exact_mod_cast Finset.le_sup (f := fun b => ‖σ b‖₊) (Finset.mem_univ b)

theorem tsum_twist_eq_tsum_taylorMap [CompleteSpace F] {p e : ℕ} [Fact p.Prime] [CharP κ p] (t : TaylorDatum κ p e)
    (π0 χ : κ →+* F) (hπ : ∀ c, ‖π0 c‖ ≤ 1) (σ : Fin e → F) (hσ : ∀ b, ‖σ b‖ < 1)
    (hχ : IsTwist t π0 σ χ) {n : ℕ} (φ : MvPowerSeries (Fin n) κ) (u : Fin n → F) (hu : ∀ i, ‖u i‖ < 1) :
    Summable (fun D : (Fin n →₀ ℕ) × (Fin e →₀ ℕ) => π0 (t.T (φ D.1) D.2) * (monomialValue u D.1 * monomialValue σ D.2)) ∧
    ∑' d, χ (φ d) * monomialValue u d =
      ∑' D : (Fin n →₀ ℕ) × (Fin e →₀ ℕ), π0 (t.T (φ D.1) D.2) * (monomialValue u D.1 * monomialValue σ D.2) := by
  obtain ⟨r, hr0, hr1, hr⟩ := exists_lt_one_forall_norm_le σ hσ
  obtain ⟨r', hr0', hr1', hr'⟩ := exists_lt_one_forall_norm_le u hu
  set R := max r r' with hR
  have hR0 : 0 ≤ R := le_trans hr0 (le_max_left _ _)
  have hR1 : R < 1 := max_lt hr1 hr1'
  have hb : ∀ D : (Fin n →₀ ℕ) × (Fin e →₀ ℕ), ‖π0 (t.T (φ D.1) D.2) * (monomialValue u D.1 * monomialValue σ D.2)‖ ≤
      R ^ ((∑ b, D.1 b) + ∑ b, D.2 b) := fun D => by
    rw [norm_mul, norm_mul, pow_add]
    have h1 := norm_monomialValue_le u R (fun i => (hr' i).trans (le_max_right _ _)) D.1
    have h2 := norm_monomialValue_le σ R (fun i => (hr i).trans (le_max_left _ _)) D.2
    calc ‖π0 (t.T (φ D.1) D.2)‖ * (‖monomialValue u D.1‖ * ‖monomialValue σ D.2‖) ≤ 1 * (R ^ (∑ b, D.1 b) * R ^ (∑ b, D.2 b)) :=
          mul_le_mul (hπ _) (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) (by positivity) zero_le_one
      _ = _ := one_mul _
  have hS : Summable (fun D : (Fin n →₀ ℕ) × (Fin e →₀ ℕ) => π0 (t.T (φ D.1) D.2) * (monomialValue u D.1 * monomialValue σ D.2)) := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    have h1 : Tendsto (fun D : (Fin n →₀ ℕ) × (Fin e →₀ ℕ) => R ^ ((∑ b, D.1 b) + ∑ b, D.2 b)) cofinite (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hR0 hR1).comp (tendsto_sum_add_sum_cofinite_atTop n e)
    exact squeeze_zero_norm hb h1
  refine ⟨hS, ?_⟩
  rw [hS.tsum_prod' fun d => ?_]
  · congr 1; ext d
    rw [apply_eq_tsum_taylorMap_of_isTwist t π0 σ hπ r hr0 hr1 hr χ hχ (φ d), ← tsum_mul_right]
    congr 1; ext K
    dsimp only
    ring
  · have := (summable_taylorTerm t π0 σ hπ r hr0 hr1 hr (φ d)).mul_right (monomialValue u d)
    refine this.congr fun K => ?_
    dsimp only
    simp only [taylorTerm]; ring

lemma norm_le_one_of_isTwist {p e : ℕ} (t : TaylorDatum κ p e) (π0 χ : κ →+* F) (hπ : ∀ c, ‖π0 c‖ ≤ 1) (σ : Fin e → F)
    (hχ : IsTwist t π0 σ χ) (c : κ) : ‖χ c‖ ≤ 1 := by
  obtain ⟨-, θ, hθ, h⟩ := hχ
  have : χ c = (χ c - π0 c) + π0 c := by ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((h c).trans hθ.le) (hπ c))

def IsDegreeLeOneExponent (n : ℕ) (d : Fin n →₀ ℕ) : Prop := d = 0 ∨ ∃ i, d = Finsupp.single i 1

open Classical in
noncomputable def higherOrderPart {n : ℕ} (φ : MvPowerSeries (Fin n) κ) : MvPowerSeries (Fin n) κ :=
  fun d => if IsDegreeLeOneExponent n d then 0 else φ d

open Classical in
theorem tsum_twist_eq_add_higherOrderPart [CompleteSpace F] {p e : ℕ} [Fact p.Prime] [CharP κ p] (t : TaylorDatum κ p e)
    (π0 χ : κ →+* F) (hπ : ∀ c, ‖π0 c‖ ≤ 1) (σ : Fin e → F) (hσ : ∀ b, ‖σ b‖ < 1)
    (hχ : IsTwist t π0 σ χ) {n : ℕ} (φ : MvPowerSeries (Fin n) κ) (u : Fin n → F) (hu : ∀ i, ‖u i‖ < 1) :
    ∑' d, χ (φ d) * monomialValue u d = χ (φ 0) + ∑ i, χ (φ (Finsupp.single i 1)) * u i +
      ∑' D : (Fin n →₀ ℕ) × (Fin e →₀ ℕ), π0 (t.T (higherOrderPart φ D.1) D.2) * (monomialValue u D.1 * monomialValue σ D.2) := by
  rw [← (tsum_twist_eq_tsum_taylorMap t π0 χ hπ σ hσ hχ (higherOrderPart φ) u hu).2]
  have hχb := norm_le_one_of_isTwist t π0 χ hπ σ hχ
  have hA := (summable_and_norm_tsum_sub_lt_one (fun d => χ (higherOrderPart φ d)) (fun d => hχb _) u hu).1
  let S : Finset (Fin n →₀ ℕ) := insert 0 (Finset.univ.image fun i => Finsupp.single i 1)
  have hmem : ∀ d, d ∈ S ↔ IsDegreeLeOneExponent n d := fun d => by
    simp [S, IsDegreeLeOneExponent, eq_comm]
  let b : (Fin n →₀ ℕ) → F := fun d => if IsDegreeLeOneExponent n d then χ (φ d) * monomialValue u d else 0
  have hB : Summable b := summable_of_ne_finset_zero (s := S) fun d hd =>
    if_neg ((hmem d).not.1 hd)
  have hsplit : (fun d => χ (φ d) * monomialValue u d) = fun d => b d + χ (higherOrderPart φ d) * monomialValue u d := by
    funext d
    simp only [b, higherOrderPart]
    split_ifs <;> simp
  have hbsum : ∑' d, b d = χ (φ 0) + ∑ i, χ (φ (Finsupp.single i 1)) * u i := by
    rw [tsum_eq_sum (s := S) fun d hd => if_neg ((hmem d).not.1 hd)]
    have h0 : (0 : Fin n →₀ ℕ) ∉ Finset.univ.image fun i : Fin n => Finsupp.single i 1 := by
      simp [eq_comm, Finsupp.single_eq_zero]
    rw [Finset.sum_insert h0, Finset.sum_image (fun i _ j _ h => by
      simpa using (Finsupp.single_left_injective (one_ne_zero)) h)]
    have hp0 : IsDegreeLeOneExponent n 0 := Or.inl rfl
    have hps : ∀ i : Fin n, IsDegreeLeOneExponent n (Finsupp.single i 1) := fun i => Or.inr ⟨i, rfl⟩
    simp only [hp0, hps, if_true, monomialValue_zero, monomialValue_single, mul_one]
  rw [hsplit, hB.tsum_add hA, hbsum]

noncomputable def finsuppProdFinAddEquiv (n e : ℕ) : (Fin n →₀ ℕ) × (Fin e →₀ ℕ) ≃ (Fin (n + e) →₀ ℕ) where
  toFun D := Finsupp.equivFunOnFinite.symm (Fin.append D.1 D.2)
  invFun D := (Finsupp.equivFunOnFinite.symm fun i => D (Fin.castAdd e i),
    Finsupp.equivFunOnFinite.symm fun i => D (Fin.natAdd n i))
  left_inv D := by
    ext i
    · simp
    · simp
  right_inv D := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp
    · simp

lemma monomialValue_append {n e : ℕ} (u : Fin n → F) (σ : Fin e → F) (D : (Fin n →₀ ℕ) × (Fin e →₀ ℕ)) :
    monomialValue (Fin.append u σ) (finsuppProdFinAddEquiv n e D) = monomialValue u D.1 * monomialValue σ D.2 := by
  simp only [monomialValue, finsuppProdFinAddEquiv, Equiv.coe_fn_mk]
  rw [Fin.prod_univ_add]
  simp

noncomputable def taylorHigherOrderPart {p e : ℕ} (t : TaylorDatum κ p e) {n : ℕ} (φ : MvPowerSeries (Fin n) κ) :
    MvPowerSeries (Fin (n + e)) κ :=
  fun D => t.T (higherOrderPart φ ((finsuppProdFinAddEquiv n e).symm D).1) ((finsuppProdFinAddEquiv n e).symm D).2

theorem tsum_twist_eq_add_taylorHigherOrderPart [CompleteSpace F] {p e : ℕ} [Fact p.Prime] [CharP κ p] (t : TaylorDatum κ p e)
    (π0 χ : κ →+* F) (hπ : ∀ c, ‖π0 c‖ ≤ 1) (σ : Fin e → F) (hσ : ∀ b, ‖σ b‖ < 1)
    (hχ : IsTwist t π0 σ χ) {n : ℕ} (φ : MvPowerSeries (Fin n) κ) (u : Fin n → F) (hu : ∀ i, ‖u i‖ < 1) :
    ∑' d, χ (φ d) * monomialValue u d = χ (φ 0) + ∑ i, χ (φ (Finsupp.single i 1)) * u i +
      ∑' D : Fin (n + e) →₀ ℕ, π0 (taylorHigherOrderPart t φ D) * monomialValue (Fin.append u σ) D := by
  rw [tsum_twist_eq_add_higherOrderPart t π0 χ hπ σ hσ hχ φ u hu, ← (finsuppProdFinAddEquiv n e).tsum_eq]
  congr 1
  refine tsum_congr fun D => ?_
  rw [monomialValue_append]
  simp [taylorHigherOrderPart]

theorem taylorHigherOrderPart_zero {p e : ℕ} (t : TaylorDatum κ p e) {n : ℕ} (φ : MvPowerSeries (Fin n) κ) :
    taylorHigherOrderPart t φ 0 = 0 := by
  have : (finsuppProdFinAddEquiv n e).symm 0 = (0, 0) := by
    apply (finsuppProdFinAddEquiv n e).injective
    ext i; simp [finsuppProdFinAddEquiv]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  simp only [taylorHigherOrderPart, this, higherOrderPart, IsDegreeLeOneExponent, true_or, if_true]
  exact taylorMap_zero t 0

open Classical in
theorem taylorHigherOrderPart_single_castAdd {p e : ℕ} (t : TaylorDatum κ p e) {n : ℕ} (φ : MvPowerSeries (Fin n) κ) (i : Fin n) :
    taylorHigherOrderPart t φ (Finsupp.single (Fin.castAdd e i) 1) = 0 := by
  have : (finsuppProdFinAddEquiv n e).symm (Finsupp.single (Fin.castAdd e i) 1) = (Finsupp.single i 1, 0) := by
    apply (finsuppProdFinAddEquiv n e).injective
    rw [Equiv.apply_symm_apply]
    ext j
    simp only [finsuppProdFinAddEquiv, Equiv.coe_fn_mk]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp [Finsupp.single_apply]
    · have hne : Fin.castAdd e i ≠ Fin.natAdd n k := by
        simp only [ne_eq, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]; omega
      simp [hne]
  show t.T (higherOrderPart φ ((finsuppProdFinAddEquiv n e).symm _).1) ((finsuppProdFinAddEquiv n e).symm _).2 = 0
  rw [this]
  show t.T (if IsDegreeLeOneExponent n (Finsupp.single i 1) then 0 else φ (Finsupp.single i 1)) 0 = 0
  rw [if_pos (show IsDegreeLeOneExponent n (Finsupp.single i 1) from Or.inr ⟨i, rfl⟩)]
  exact taylorMap_zero t 0

theorem pderiv_bind₁ {σ τ R : Type*} [CommRing R] [Fintype σ] [DecidableEq σ] (S : σ → MvPolynomial τ R) (x : τ)
    (p : MvPolynomial σ R) :
    pderiv x (bind₁ S p) = ∑ v, bind₁ S (pderiv v p) * pderiv x (S v) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p w hp =>
    have e1 : ∀ v, bind₁ S (pderiv v (p * X w)) * pderiv x (S v) =
        S w * (bind₁ S (pderiv v p) * pderiv x (S v)) + (if v = w then bind₁ S p * pderiv x (S v) else 0) := by
      intro v
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, bind₁_X_right]
      by_cases h : v = w
      · subst h; rw [pderiv_X_self, map_one, if_pos rfl]; ring
      · have : pderiv v (X w : MvPolynomial σ R) = 0 := by simp [pderiv_X, Pi.single_apply, Ne.symm h]
        rw [this, map_zero, if_neg h]; ring
    rw [Finset.sum_congr rfl fun v _ => e1 v, Finset.sum_add_distrib, ← Finset.mul_sum, ← hp,
      Finset.sum_ite_eq' Finset.univ w, if_pos (Finset.mem_univ w), map_mul, bind₁_X_right, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul]
    ring

section
variable {I : Ideal A} {α β₀ : Type*} [Fintype β₀] {B : Type u} [CommRing B]

theorem mk_aeval_liftCoeffs (τ : B →+* A ⧸ I) (ζ : B → MvPolynomial α A) (y0 : α → A) (W : β₀ → A) (g : β₀ → B)
    (p : MvPolynomial β₀ B)
    (hζ : ∀ d ∈ p.support, Ideal.Quotient.mk I (aeval y0 (ζ (p.coeff d))) = τ (p.coeff d))
    (hW : ∀ v, Ideal.Quotient.mk I (W v) = τ (g v)) :
    Ideal.Quotient.mk I (aeval (Sum.elim y0 W) (ImplicitFunctions.liftCoeffs ζ p)) = τ (aeval g p) := by
  rw [ImplicitFunctions.mk_aeval_eq_eval₂_evalFirstVarsQuotient, ImplicitFunctions.evalFirstVarsQuotient_liftCoeffs _ _ _ _ hζ, eval₂_map]
  have : (fun j => Ideal.Quotient.mk I (W j)) = τ ∘ g := funext hW
  rw [this, aeval_def, eval₂_comp_left]
  rfl

theorem mk_aeval_pderiv_liftCoeffs [DecidableEq β₀] (τ : B →+* A ⧸ I) (ζ : B → MvPolynomial α A) (y0 : α → A) (W : β₀ → A)
    (g : β₀ → B) (p : MvPolynomial β₀ B)
    (hζ : ∀ d ∈ p.support, Ideal.Quotient.mk I (aeval y0 (ζ (p.coeff d))) = τ (p.coeff d))
    (hW : ∀ v, Ideal.Quotient.mk I (W v) = τ (g v)) (w : β₀) :
    Ideal.Quotient.mk I (aeval (Sum.elim y0 W) (pderiv (Sum.inr w) (ImplicitFunctions.liftCoeffs ζ p))) =
      τ (aeval g (pderiv w p)) := by
  rw [ImplicitFunctions.mk_aeval_eq_eval₂_evalFirstVarsQuotient, ← ImplicitFunctions.pderiv_evalFirstVarsQuotient, ImplicitFunctions.evalFirstVarsQuotient_liftCoeffs _ _ _ _ hζ, pderiv_map, eval₂_map]
  have : (fun j => Ideal.Quotient.mk I (W j)) = τ ∘ g := funext hW
  rw [this, aeval_def, eval₂_comp_left]
  rfl
end

lemma det_mapMatrix_eq_det_of_inl_rows_eq_one {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] {R S : Type*}
    [CommRing R] [CommRing S] (f : R →+* S) (M : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R) (N : Matrix ι₂ ι₂ S)
    (h1 : ∀ b c, f (M (Sum.inl b) c) = if Sum.inl b = c then 1 else 0)
    (h2 : ∀ j a, f (M (Sum.inr j) (Sum.inr a)) = N j a) : (f.mapMatrix M).det = N.det := by
  have : f.mapMatrix M = Matrix.fromBlocks 1 0 (Matrix.toBlocks₂₁ (f.mapMatrix M)) N := by
    ext (b | j) (c | a)
    · simp [h1, Matrix.one_apply]
    · simp [h1]
    · simp [Matrix.toBlocks₂₁]
    · simp [h2]
  rw [this, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]

theorem henselPullbackClosed_of_existsUniqueSolution [CompleteSpace F] {p e : ℕ} [Fact p.Prime] [CharP κ p] (t : TaylorDatum κ p e) {I : Ideal A}
    (hS : ExistsUniqueSolution κ I (F := F)) : HenselPullbackClosed κ I t (F := F) := by
  classical
  intro B _ _ J T τ h1 hJ h3 h4
  refine ⟨isAdmissible_pullback_of_existsUniqueSolution hS J T τ h1 hJ, ?_⟩
  intro f b a hf hab
  obtain ⟨P', z', hz', hfz'⟩ := hf
  have hlift : ∀ c : B, ∃ a, Ideal.Quotient.mk I a = τ c := fun c => Ideal.Quotient.mk_surjective _
  choose al hal using hlift
  let fam : B ⊕ Fin e → (A →+* F) → F := Sum.elim (fun c π => T π c)
    (fun b π => T π (algebraMap κ B (t.s b)) - π (algebraMap κ A (t.s b)))
  let res : B ⊕ Fin e → A := Sum.elim al (fun _ => 0)
  let cs : Finset B := (Finset.univ.biUnion fun j => (P'.G j).support.image fun d => (P'.G j).coeff d) ∪
    z'.support.image (fun d => z'.coeff d) ∪
    Finset.univ.biUnion (fun l => insert (algebraMap κ B (P'.φ l 0))
      (Finset.univ.image fun i => algebraMap κ B (P'.φ l (Finsupp.single i 1))))
  let s : Finset (B ⊕ Fin e) := cs.image Sum.inl ∪ Finset.univ.image Sum.inr
  obtain ⟨q, ζ, hζ⟩ := ImplicitFunctions.exists_common_representsAt (κ := κ) (F := F) (I := I) s fam res (by
    rintro (c | b) _
    · exact h1 c _ (hal c)
    · exact h3 b)
  have hcG : ∀ j d, d ∈ (P'.G j).support → Sum.inl ((P'.G j).coeff d) ∈ s := fun j d hd => by
    simp only [s, cs, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
    exact Or.inl ⟨_, Or.inl (Or.inl ⟨j, Finset.mem_univ _, d, hd, rfl⟩), rfl⟩
  have hcz : ∀ d, d ∈ z'.support → Sum.inl (z'.coeff d) ∈ s := fun d hd => by
    simp only [s, cs, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
    exact Or.inl ⟨_, Or.inl (Or.inr ⟨d, hd, rfl⟩), rfl⟩
  have hc0 : ∀ l, Sum.inl (algebraMap κ B (P'.φ l 0)) ∈ s := fun l => by
    simp only [s, cs, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_insert]
    exact Or.inl ⟨_, Or.inr ⟨l, Finset.mem_univ _, Or.inl rfl⟩, rfl⟩
  have hc1 : ∀ l i, Sum.inl (algebraMap κ B (P'.φ l (Finsupp.single i 1))) ∈ s := fun l i => by
    simp only [s, cs, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_insert]
    exact Or.inl ⟨_, Or.inr ⟨l, Finset.mem_univ _, Or.inr ⟨i, Finset.mem_univ _, rfl⟩⟩, rfl⟩
  have hcs : ∀ b : Fin e, (Sum.inr b : B ⊕ Fin e) ∈ s := fun b => by
    simp [s]
  let n' : Fin P'.r → ℕ := fun l => P'.n l + e
  let arg' : ∀ l, Fin (n' l) → Fin q.m ⊕ (Fin e ⊕ Fin P'.m) := fun l =>
    Fin.append (fun i => Sum.inr (Sum.inr (P'.arg l i))) (fun b => Sum.inr (Sum.inl b))
  let φ' : ∀ l, MvPowerSeries (Fin (n' l)) κ := fun l => taylorHigherOrderPart t (P'.φ l)
  let qv : Fin q.m ⊕ Fin q.r → (Fin q.m ⊕ (Fin e ⊕ Fin P'.m)) ⊕ (Fin q.r ⊕ Fin P'.r) := Sum.map Sum.inl Sum.inl
  let ζV : B → MvPolynomial ((Fin q.m ⊕ (Fin e ⊕ Fin P'.m)) ⊕ (Fin q.r ⊕ Fin P'.r)) A :=
    fun c => rename qv (ζ (Sum.inl c))
  let yv : Fin P'.m → (Fin q.m ⊕ (Fin e ⊕ Fin P'.m)) ⊕ (Fin q.r ⊕ Fin P'.r) := fun a => Sum.inl (Sum.inr (Sum.inr a))
  let sub : Fin P'.m ⊕ Fin P'.r → MvPolynomial ((Fin q.m ⊕ (Fin e ⊕ Fin P'.m)) ⊕ (Fin q.r ⊕ Fin P'.r)) A :=
    Sum.elim (fun a => X (yv a)) (fun l => X (Sum.inr (Sum.inr l)) + ζV (algebraMap κ B (P'.φ l 0)) +
      ∑ i, ζV (algebraMap κ B (P'.φ l (Finsupp.single i 1))) * X (yv (P'.arg l i)))
  let S : (Fin q.m ⊕ Fin q.r) ⊕ (Fin P'.m ⊕ Fin P'.r) →
      MvPolynomial ((Fin q.m ⊕ (Fin e ⊕ Fin P'.m)) ⊕ (Fin q.r ⊕ Fin P'.r)) A := Sum.elim (fun x => X (qv x)) sub
  let Lift : MvPolynomial (Fin P'.m ⊕ Fin P'.r) B → MvPolynomial ((Fin q.m ⊕ (Fin e ⊕ Fin P'.m)) ⊕ (Fin q.r ⊕ Fin P'.r)) A :=
    fun p => bind₁ S (ImplicitFunctions.liftCoeffs (fun c => ζ (Sum.inl c)) p)
  let H : Fin e ⊕ Fin P'.m → MvPolynomial ((Fin q.m ⊕ (Fin e ⊕ Fin P'.m)) ⊕ (Fin q.r ⊕ Fin P'.r)) A :=
    Sum.elim (fun b => X (Sum.inl (Sum.inr (Sum.inl b))) - rename qv (ζ (Sum.inr b))) (fun j => Lift (P'.G j))
  let w₀ : Fin e ⊕ Fin P'.m → A := Sum.elim (fun _ => 0) (fun a => al (P'.y₀ a))
  have harg : ∀ l i, Sum.elim q.y₀ w₀ (arg' l i) ∈ I := by
    intro l i
    refine Fin.addCases (fun i => ?_) (fun b => ?_) i
    · simp only [arg', Fin.append_left, Sum.elim_inr, w₀]
      rw [← Ideal.Quotient.eq_zero_iff_mem, hal]
      exact hJ _ (P'.harg l i)
    · simp only [arg', Fin.append_right, Sum.elim_inr, w₀, Sum.elim_inl]
      exact I.zero_mem
  let qres : Fin q.m ⊕ Fin q.r → A := Sum.elim q.y₀ (fun l => algebraMap κ A (q.φ l 0))
  let v0 := Sum.elim (Sum.elim q.y₀ w₀) fun l => algebraMap κ A (ImplicitFunctions.extendSeries q n' φ' l 0)
  let W : Fin P'.m ⊕ Fin P'.r → A := fun v => aeval v0 (sub v)
  let g' : Fin P'.m ⊕ Fin P'.r → B := Sum.elim P'.y₀ (fun l => algebraMap κ B (P'.φ l 0))
  have hv0q : v0 ∘ qv = qres := by
    funext x; rcases x with x | x <;> rfl
  have hζres : ∀ c, Sum.inl c ∈ s → Ideal.Quotient.mk I (aeval qres (ζ (Sum.inl c))) = τ c := fun c hc => by
    rw [← hal c]
    exact Ideal.Quotient.eq.2 (hζ _ hc).1
  have hζV : ∀ c, Sum.inl c ∈ s → Ideal.Quotient.mk I (aeval v0 (ζV c)) = τ c := fun c hc => by
    simp only [ζV]
    rw [aeval_rename, hv0q]
    exact hζres c hc
  have hargJ : ∀ l i, Ideal.Quotient.mk I (al (P'.y₀ (P'.arg l i))) = 0 := fun l i => by
    rw [hal]; exact hJ _ (P'.harg l i)
  have hWres : ∀ v, Ideal.Quotient.mk I (W v) = τ (g' v) := by
    rintro (a | l)
    · simp only [W, sub, Sum.elim_inl, aeval_X, yv, v0, w₀, Sum.elim_inr, g']
      exact hal _
    · have h0 : ImplicitFunctions.extendSeries q n' φ' (Sum.inr l) 0 = 0 := taylorHigherOrderPart_zero t (P'.φ l)
      show Ideal.Quotient.mk I (aeval v0 (X (Sum.inr (Sum.inr l)) + ζV _ + ∑ i, ζV _ * X (yv (P'.arg l i)))) = τ _
      have e0 : v0 (Sum.inr (Sum.inr l)) = 0 := by simp only [v0, Sum.elim_inr, h0, map_zero]
      simp only [map_add, map_sum, map_mul, aeval_X]
      rw [e0, map_zero, zero_add, hζV _ (hc0 l)]
      rw [Finset.sum_eq_zero fun i _ => by
        show Ideal.Quotient.mk I (aeval v0 (ζV _)) * Ideal.Quotient.mk I (al (P'.y₀ (P'.arg l i))) = 0
        rw [hargJ, mul_zero]]
      rw [add_zero]
      rfl
  have hLift : ∀ p, (∀ d ∈ p.support, Sum.inl (p.coeff d) ∈ s) →
      Ideal.Quotient.mk I (aeval v0 (Lift p)) = τ (aeval g' p) := fun p hp => by
    simp only [Lift]
    rw [aeval_bind₁]
    have : (fun x => aeval v0 (S x)) = Sum.elim qres W := by
      funext x; rcases x with x | x
      · simp only [S, Sum.elim_inl, aeval_X]; exact congrFun hv0q x
      · rfl
    rw [this]
    exact mk_aeval_liftCoeffs τ _ qres W g' p (fun d hd => hζres _ (hp d hd)) hWres
  have hH : ∀ j, aeval v0 (H j) ∈ I := by
    rintro (b | j)
    · simp only [H, Sum.elim_inl, map_sub, aeval_X, aeval_rename, hv0q]
      have := (hζ _ (hcs b)).1
      simp only [res, Sum.elim_inr, sub_zero] at this
      have h0 : v0 (Sum.inl (Sum.inr (Sum.inl b))) = 0 := rfl
      rw [h0, zero_sub]
      exact I.neg_mem_iff.2 this
    · simp only [H, Sum.elim_inr]
      rw [← Ideal.Quotient.eq_zero_iff_mem, hLift _ (fun d hd => hcG j d hd)]
      exact hJ _ (P'.hG j)
  have hS' : (fun x => aeval v0 (S x)) = Sum.elim qres W := by
    funext x; rcases x with x | x
    · simp only [S, Sum.elim_inl, aeval_X]; exact congrFun hv0q x
    · rfl
  have hDer : ∀ (p : MvPolynomial (Fin P'.m ⊕ Fin P'.r) B) w, (∀ d ∈ p.support, Sum.inl (p.coeff d) ∈ s) →
      Ideal.Quotient.mk I (aeval v0 (bind₁ S (pderiv (Sum.inr w) (ImplicitFunctions.liftCoeffs (fun c => ζ (Sum.inl c)) p)))) =
        τ (aeval g' (pderiv w p)) := fun p w hp => by
    rw [aeval_bind₁, hS']
    exact mk_aeval_pderiv_liftCoeffs τ _ qres W g' p (fun d hd => hζres _ (hp d hd)) hWres w
  have hqv : ∀ x c, pderiv (Sum.inl (Sum.inr c)) (rename qv (ζ x)) = 0 := fun x c =>
    ImplicitFunctions.pderiv_rename_eq_zero_of_forall_ne qv _ (by rintro (y | y) <;> simp [qv]) _
  have hqv' : ∀ x l, pderiv (Sum.inr (Sum.inr l)) (rename qv (ζ x)) = 0 := fun x l =>
    ImplicitFunctions.pderiv_rename_eq_zero_of_forall_ne qv _ (by rintro (y | y) <;> simp [qv]) _
  have hJac : ∃ u : A, u * (Matrix.of fun (j c : Fin e ⊕ Fin P'.m) =>
      aeval v0 (pderiv (Sum.inl (Sum.inr c)) (H j)) +
        ∑ l : Fin q.r ⊕ Fin P'.r, aeval v0 (pderiv (Sum.inr l) (H j)) *
          ∑ i : Fin (ImplicitFunctions.extendArity q n' l), if ImplicitFunctions.extendArg q n' arg' l i = Sum.inr c then
            algebraMap κ A (ImplicitFunctions.extendSeries q n' φ' l (Finsupp.single i 1)) else 0).det - 1 ∈ I := by
    obtain ⟨u', hu'⟩ := P'.hJ
    refine ⟨al u', ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, RingHom.map_det,
      det_mapMatrix_eq_det_of_inl_rows_eq_one (Ideal.Quotient.mk I) _ (τ.mapMatrix (Matrix.of fun (j a : Fin P'.m) =>
        aeval g' (pderiv (Sum.inl a) (P'.G j)) +
        ∑ l : Fin P'.r, aeval g' (pderiv (Sum.inr l) (P'.G j)) *
          ∑ i : Fin (P'.n l), if P'.arg l i = a then algebraMap κ B (P'.φ l (Finsupp.single i 1)) else 0)) ?r1 ?r2]
    · rw [← RingHom.map_det, hal, ← map_mul, ← map_one τ, ← map_sub]
      exact hJ _ hu'
    · intro b c
      simp only [Matrix.of_apply]
      have hx : pderiv (Sum.inl (Sum.inr c)) (H (Sum.inl b)) = if Sum.inl b = c then 1 else 0 := by
        simp only [H, Sum.elim_inl, map_sub, hqv, sub_zero, pderiv_X, Pi.single_apply, Sum.inl.injEq, Sum.inr.injEq]
      have hl : ∀ l, aeval v0 (pderiv (Sum.inr l) (H (Sum.inl b))) *
          (∑ i : Fin (ImplicitFunctions.extendArity q n' l), if ImplicitFunctions.extendArg q n' arg' l i = Sum.inr c then
            algebraMap κ A (ImplicitFunctions.extendSeries q n' φ' l (Finsupp.single i 1)) else 0) = 0 := by
        rintro (l | l)
        · simp [ImplicitFunctions.extendArg]
        · simp [H, hqv', pderiv_X, Pi.single_apply]
      rw [hx, Finset.sum_eq_zero (fun l _ => hl l), add_zero]
      split_ifs <;> simp
    · intro j a
      simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
      have hl : ∀ l, aeval v0 (pderiv (Sum.inr l) (H (Sum.inr j))) *
          (∑ i : Fin (ImplicitFunctions.extendArity q n' l), if ImplicitFunctions.extendArg q n' arg' l i = Sum.inr (Sum.inr a) then
            algebraMap κ A (ImplicitFunctions.extendSeries q n' φ' l (Finsupp.single i 1)) else 0) = 0 := by
        rintro (l | l)
        · simp [ImplicitFunctions.extendArg]
        · rw [Finset.sum_eq_zero, mul_zero]
          intro i _
          refine Fin.addCases (fun i0 => ?_) (fun b => ?_) i
          · have h0 := taylorHigherOrderPart_single_castAdd t (P'.φ l) i0
            have : ImplicitFunctions.extendSeries q n' φ' (Sum.inr l) (Finsupp.single (Fin.castAdd e i0) 1) = 0 := h0
            rw [this, map_zero, ite_self]
          · have : ImplicitFunctions.extendArg q n' arg' (Sum.inr l) (Fin.natAdd (P'.n l) b) = Sum.inr (Sum.inl b) := by
              simp [ImplicitFunctions.extendArg, arg']
            rw [this, if_neg (by simp)]
      rw [Finset.sum_eq_zero (fun l _ => hl l), add_zero]
      show Ideal.Quotient.mk I (aeval v0 (pderiv (yv a) (Lift (P'.G j)))) = _
      simp only [Lift]
      rw [pderiv_bind₁, map_sum, map_sum, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hq0 : ∀ x, pderiv (yv a) (S (Sum.inl x)) = 0 := fun x => by
        rcases x with x | x <;> simp [S, qv, yv, pderiv_X]
      have hy : ∀ a', pderiv (yv a) (S (Sum.inr (Sum.inl a'))) = if a' = a then 1 else 0 := fun a' => by
        simp [S, sub, yv, pderiv_X, Pi.single_apply, eq_comm]
      have hφ : ∀ l, pderiv (yv a) (S (Sum.inr (Sum.inr l))) =
          ∑ i, ζV (algebraMap κ B (P'.φ l (Finsupp.single i 1))) * (if P'.arg l i = a then 1 else 0) := fun l => by
        simp only [S, sub, Sum.elim_inr, map_add, map_sum, Derivation.leibniz, smul_eq_mul]
        have h1 : pderiv (yv a) (X (Sum.inr (Sum.inr l)) : MvPolynomial ((Fin q.m ⊕ (Fin e ⊕ Fin P'.m)) ⊕ (Fin q.r ⊕ Fin P'.r)) A) = 0 := by
          simp [yv, pderiv_X]
        have h2 : ∀ c, pderiv (yv a) (ζV c) = 0 := fun c => hqv _ _
        simp only [h1, h2, zero_add, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [yv, pderiv_X, Pi.single_apply, eq_comm]
      simp only [hq0, hy, hφ, mul_zero, Finset.sum_const_zero, zero_add, map_mul, map_sum]
      simp only [hDer _ _ (fun d hd => hcG j d hd)]
      simp only [map_zero, Finset.sum_const_zero, zero_add]
      rw [Fintype.sum_sum_type, map_add, map_sum]
      congr 1
      · rw [Finset.sum_eq_single a (fun a' _ h => by rw [hy, if_neg h, map_zero, map_zero, mul_zero]) (by simp)]
        rw [hy, if_pos rfl, map_one, map_one, mul_one]
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [hφ, map_mul, map_sum, map_sum, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, map_mul, hζV _ (hc1 l i)]
        split_ifs <;> simp
  obtain ⟨Q, eQ, gQ, hQ1, hQ2, hQ0, hQv, hQs⟩ := ImplicitFunctions.exists_extendedPresentation (F := F) q n' arg' φ' H w₀ harg
    hH hJac
  have hvQ : (Sum.elim Q.y₀ fun l => algebraMap κ A (Q.φ l 0)) ∘ Sum.map eQ gQ = v0 := by
    funext x
    rcases x with (x | x) | x
    · exact hQ1 x
    · exact hQ2 x
    · exact hQ0 x
  refine ⟨Q, rename (Sum.map eQ gQ) (Lift z'), ?_, ?_⟩
  · rw [aeval_rename, hvQ]
    refine Ideal.Quotient.eq.1 ?_
    rw [hLift z' hcz, hab]
    have := hJ _ hz'
    rw [map_sub, sub_eq_zero] at this
    exact this
  intro π hπ Y hY
  obtain ⟨hq, hHe, hcl⟩ := (hQs π Y).1 hY
  let Yv := Sum.elim (Y ∘ eQ) (ImplicitFunctions.seriesValueOfSystem (ImplicitFunctions.extendArity q n') (ImplicitFunctions.extendArg q n' arg')
    (ImplicitFunctions.extendSeries q n' φ') π (Y ∘ eQ))
  have hc : Sum.elim Y (Q.seriesValue π Y) ∘ Sum.map eQ gQ = Yv := by
    funext x
    rcases x with x | x
    · rfl
    · exact hQv π Y x
  let yq := Y ∘ eQ ∘ Sum.inl
  have hYq : Yv ∘ qv = Sum.elim yq (q.seriesValue π yq) := by
    funext x; rcases x with x | x <;> rfl
  have heval : ∀ c, Sum.inl c ∈ s → eval₂ π Yv (ζV c) = T π c := fun c hc => by
    simp only [ζV]
    rw [eval₂_rename, hYq]
    exact ((hζ _ hc).2 π hπ yq hq).symm
  let σv : Fin e → F := fun b => T π (algebraMap κ B (t.s b)) - π (algebraMap κ A (t.s b))
  have hw : ∀ b, Y (eQ (Sum.inr (Sum.inl b))) = σv b := fun b => by
    have := hHe (Sum.inl b)
    simp only [H, Sum.elim_inl, eval₂_sub, eval₂_X, eval₂_rename] at this
    rw [hYq, ← (hζ _ (hcs b)).2 π hπ yq hq, sub_eq_zero] at this
    exact this
  let y' : Fin P'.m → F := fun a => Y (eQ (Sum.inr (Sum.inr a)))
  have hσ : ∀ b, ‖σv b‖ < 1 := fun b => by
    have := (norm_sub_lt_one_of_existsUniqueSolution hS _ 0 (h3 b) π hπ).1
    simpa using this
  have hu : ∀ l i, ‖y' (P'.arg l i)‖ < 1 := fun l i => by
    have h1' := hcl (Sum.inr (P'.arg l i))
    have h2' : ‖π (al (P'.y₀ (P'.arg l i)))‖ < 1 :=
      hπ.2 _ (Ideal.Quotient.eq_zero_iff_mem.1 (hargJ l i))
    have : y' (P'.arg l i) = (y' (P'.arg l i) - π (al (P'.y₀ (P'.arg l i)))) + π (al (P'.y₀ (P'.arg l i))) := by ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1' h2')
  have hclose : ∀ a, ‖y' a - T π (P'.y₀ a)‖ < 1 := fun a => by
    have h1' := hcl (Sum.inr a)
    have h2' := (norm_sub_lt_one_of_existsUniqueSolution hS _ _ (h1 _ _ (hal (P'.y₀ a))) π hπ).1
    have : y' a - T π (P'.y₀ a) = (y' a - π (al (P'.y₀ a))) + -(T π (P'.y₀ a) - π (al (P'.y₀ a))) := by ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1' ?_)
    rw [norm_neg]; exact h2'
  have hph : ∀ l, eval₂ π Yv (sub (Sum.inr l)) = P'.seriesValue (T π) y' l := fun l => by
    have harg' : (fun i => (Y ∘ eQ) (arg' l i)) = Fin.append (fun i => y' (P'.arg l i)) σv := by
      funext i
      refine Fin.addCases (fun i0 => ?_) (fun b => ?_) i
      · simp [arg', y']
      · simp only [arg', Fin.append_right, Function.comp_apply]
        exact hw b
    have hP : Yv (Sum.inr (Sum.inr l)) = ∑' D, (π.comp (algebraMap κ A)) (taylorHigherOrderPart t (P'.φ l) D) *
        monomialValue (Fin.append (fun i => y' (P'.arg l i)) σv) D := by
      show ∑' D, π (algebraMap κ A (taylorHigherOrderPart t (P'.φ l) D)) * ∏ i, (Y ∘ eQ) (arg' l i) ^ D i = _
      refine tsum_congr fun D => ?_
      simp only [monomialValue, RingHom.comp_apply]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← congrFun harg' i]
    have hpe := tsum_twist_eq_add_taylorHigherOrderPart t (π.comp (algebraMap κ A)) ((T π).comp (algebraMap κ B)) (fun c => hπ.1 _) σv hσ
      (h4 π hπ) (P'.φ l) (fun i => y' (P'.arg l i)) (hu l)
    have hL : P'.seriesValue (T π) y' l = ∑' d, ((T π).comp (algebraMap κ B)) (P'.φ l d) * monomialValue (fun i => y' (P'.arg l i)) d := rfl
    rw [hL, hpe, ← hP]
    simp only [sub, Sum.elim_inr, eval₂_add, eval₂_sum, eval₂_mul, eval₂_X, heval _ (hc0 l), heval _ (hc1 l _),
      RingHom.comp_apply]
    rw [add_comm (Yv _), add_assoc, add_assoc]
    congr 1
    rw [add_comm]
    rfl
  have hSv : (fun v => eval₂ π Yv (S v)) = Sum.elim (Sum.elim yq (q.seriesValue π yq)) (Sum.elim y' (P'.seriesValue (T π) y')) := by
    funext v
    rcases v with x | (a | l)
    · simp only [S, Sum.elim_inl, eval₂_X]; exact congrFun hYq x
    · simp only [S, sub, Sum.elim_inr, Sum.elim_inl, eval₂_X]; rfl
    · exact hph l
  have hLiftEval : ∀ p, (∀ d ∈ p.support, Sum.inl (p.coeff d) ∈ s) →
      eval₂ π Yv (Lift p) = eval₂ (T π) (Sum.elim y' (P'.seriesValue (T π) y')) p := fun p hp => by
    simp only [Lift]
    rw [← coe_eval₂Hom, eval₂Hom_bind₁, coe_eval₂Hom]
    simp only [coe_eval₂Hom]
    rw [hSv]
    exact ImplicitFunctions.eval₂_liftCoeffs π (T π) _ _ _ p fun d hd => ((hζ _ (hp d hd)).2 π hπ yq hq).symm
  have hsol : P'.IsSolutionAt (T π) y' := ⟨fun j => by
    rw [← hLiftEval _ (fun d hd => hcG j d hd)]
    exact hHe (Sum.inr j), hclose⟩
  rw [eval₂_rename, hc, hLiftEval z' hcz]
  exact hfz' (T π) (isAdmissible_pullback_of_existsUniqueSolution hS J T τ h1 hJ π hπ) y' hsol

theorem forallCompleteAlgClosed_henselPullbackClosed {κ : Type u} [Field κ] {p e : ℕ} [Fact p.Prime] [CharP κ p] (t : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorDatum κ p e)
    (hS : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.ForallCompleteAlgClosed κ (fun _ _ _ F _ I => Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.ExistsUniqueSolution κ I (F := F))) :
    Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.ForallCompleteAlgClosed κ (fun _ _ _ F _ I => Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.HenselPullbackClosed κ I t (F := F)) := by
  intro A _ _ F _ _ _ _ I
  exact henselPullbackClosed_of_existsUniqueSolution t (hS A F I)

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.PullbackClosure

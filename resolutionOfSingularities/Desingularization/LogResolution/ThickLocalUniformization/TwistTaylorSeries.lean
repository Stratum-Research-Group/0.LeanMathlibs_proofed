import Desingularization.LogResolution.ThickLocalUniformization.SharpClosureSubfield
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.TaylorTwist
open MvPolynomial Filter Topology

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorHom

variable {Ω : Type u} [NormedField Ω] {κ L : Subfield Ω}

theorem evalSeries_mem_closure (hκ : κ ≤ L) {ν : Type} [Fintype ν] (φ : MvPowerSeries ν κ) (z : ν → Ω)
    (hz : ∀ i, z i ∈ closure (L : Set Ω)) : evalSeries φ z ∈ closure (L : Set Ω) := by
  have ht : ∀ d : ν →₀ ℕ, (φ d : Ω) * ∏ i, z i ^ d i ∈ L.topologicalClosure := fun d =>
    mul_mem (mem_closure_iff_mem_topologicalClosure.1 (subset_closure (hκ (φ d).2))) (prod_mem fun i _ => pow_mem (mem_closure_iff_mem_topologicalClosure.1 (hz i)) _)
  unfold evalSeries
  by_cases hs : Summable fun d : ν →₀ ℕ => (φ d : Ω) * ∏ i, z i ^ d i
  · exact isClosed_closure.mem_of_tendsto hs.hasSum
      (Eventually.of_forall fun s => mem_closure_iff_mem_topologicalClosure.2 (sum_mem fun d _ => ht d))
  · rw [tsum_eq_zero_of_not_summable hs]; exact subset_closure L.zero_mem

theorem evalSeries_mem_sharpClosure (hκ : κ ≤ L) {ν : Type} [Fintype ν] [DecidableEq ν] (φ : MvPowerSeries ν κ) (z : ν → Ω)
    (hz : ∀ i, z i ∈ sharpClosure κ L) (hs : ∀ i, ‖z i‖ < 1) : evalSeries φ z ∈ sharpClosure κ L := by
  have h : IsNondegenerateZero (L := sharpClosureSubfield κ L) (ι := Unit ⊕ ν) (ρ := Unit) (ν := fun _ => ν) (fun _ => Sum.inr) (fun _ => φ)
      (Sum.elim (fun _ => X (.inl (.inl ())) - X (.inr ())) fun i => X (.inl (.inr i)) - C ⟨z i, hz i⟩)
      (Sum.elim (fun _ => evalSeries φ z) z) (closure (L : Set Ω)) := by
    refine ⟨?_, fun _ i => hs i, ?_, fun u hu => ?_⟩
    · rintro (a | i)
      · exact evalSeries_mem_closure hκ φ z fun i => sharpClosure_subset_closure (hz i)
      · exact sharpClosure_subset_closure (hz i)
    · rintro (a | i) <;> simp [evalVars]
    · have h1 : ∀ i, u (.inr i) = 0 := fun i => by simpa [tangentVector] using hu (.inr i)
      funext v
      rcases v with a | i
      · simpa [tangentVector, h1] using hu (.inl ())
      · exact h1 i
  exact mem_sharpClosure_of_coeffs_subset_sharpClosure (fun _ hx => hx) h (.inl ())

variable [IsUltrametricDist Ω] [CompleteSpace Ω] {p e : ℕ} [Fact p.Prime] [CharP κ p]

theorem exists_norm_le_lt_one {ι : Type*} [Fintype ι] (z : ι → Ω) (hz : ∀ i, ‖z i‖ < 1) : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ i, ‖z i‖ ≤ r :=
  ⟨‖z‖, norm_nonneg _, (pi_norm_lt_iff zero_lt_one).2 hz, fun i => norm_le_pi_norm z i⟩

theorem norm_coe_le_one (htr : ∀ c : κ, c ≠ 0 → ‖(c : Ω)‖ = 1) (c : κ) : ‖κ.subtype c‖ ≤ 1 := by
  by_cases h : c = 0
  · simp [h]
  · exact (htr c h).le

theorem apply_eq_evalSeries_taylorMap_of_isTwist (htr : ∀ c : κ, c ≠ 0 → ‖(c : Ω)‖ = 1) (t : TaylorDatum κ p e) (σ : Fin e → Ω) (hσ : ∀ b, ‖σ b‖ < 1)
    (χ : κ →+* Ω) (hχ : IsTwist t κ.subtype σ χ) (c : κ) : χ c = evalSeries (t.T c) σ := by
  obtain ⟨r, hr0, hr1, hr⟩ := exists_norm_le_lt_one σ hσ
  have hπ := norm_coe_le_one htr
  obtain ⟨χ0, -, hu⟩ := twistExistsUnique t Ω κ.subtype σ hπ hσ
  have hc : IsTwist t κ.subtype σ (taylorHom t κ.subtype σ hπ r hr0 hr1 hr) :=
    ⟨fun b => taylorHom_pBasis t _ σ hπ r hr0 hr1 hr b, r, hr1, norm_taylorHom_sub_le t _ σ hπ r hr0 hr1 hr⟩
  rw [hu χ hχ, ← hu _ hc, taylorHom_apply]
  rfl

theorem apply_mem_sharpClosure_of_isTwist (hκ : κ ≤ L) (htr : ∀ c : κ, c ≠ 0 → ‖(c : Ω)‖ = 1) (t : TaylorDatum κ p e) (σ : Fin e → Ω)
    (hσ : ∀ b, σ b ∈ sharpClosure κ L ∧ ‖σ b‖ < 1) (χ : κ →+* Ω) (hχ : IsTwist t κ.subtype σ χ) (c : κ) :
    χ c ∈ sharpClosure κ L := by
  rw [apply_eq_evalSeries_taylorMap_of_isTwist htr t σ (fun b => (hσ b).2) χ hχ]
  exact evalSeries_mem_sharpClosure hκ _ σ (fun b => (hσ b).1) fun b => (hσ b).2

theorem tendsto_monomialValue_cofinite_zero {n : ℕ} (z : Fin n → Ω) (hz : ∀ i, ‖z i‖ < 1) : Tendsto (monomialValue z) cofinite (𝓝 0) := by
  obtain ⟨r, hr0, hr1, hr⟩ := exists_norm_le_lt_one z hz
  exact squeeze_zero_norm (norm_monomialValue_le z r hr) ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp (tendsto_sum_degree_cofinite_atTop n))

theorem tendsto_natCast_mul_monomialValue_sub_single {n : ℕ} (z : Fin n → Ω) (hz : ∀ i, ‖z i‖ < 1) (i : Fin n) :
    Tendsto (fun d : Fin n →₀ ℕ => (d i : Ω) * monomialValue z (d - Finsupp.single i 1)) cofinite (𝓝 0) := by
  obtain ⟨r, hr0, hr1, hr⟩ := exists_norm_le_lt_one z hz
  have h1 : Tendsto (fun d : Fin n →₀ ℕ => ∑ b, (d - Finsupp.single i 1 : Fin n →₀ ℕ) b) cofinite atTop := by
    refine tendsto_atTop_mono (fun d => ?_) ((tendsto_sub_atTop_nat 1).comp (tendsto_sum_degree_cofinite_atTop n))
    have : ∑ b, d b ≤ ∑ b, ((d - Finsupp.single i 1 : Fin n →₀ ℕ) b + (Finsupp.single i 1 : Fin n →₀ ℕ) b) :=
      Finset.sum_le_sum fun b _ => by rw [Finsupp.tsub_apply]; exact le_tsub_add
    rw [Finset.sum_add_distrib] at this
    have h2 : ∑ b, (Finsupp.single i 1 : Fin n →₀ ℕ) b = 1 := by simp [Finsupp.single_apply]
    simp only [Function.comp]
    omega
  refine squeeze_zero_norm (fun d => ?_) ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp h1)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one Ω _)).trans (norm_monomialValue_le z r hr _)

noncomputable def taylorSeries (t : TaylorDatum κ p e) {n : ℕ} (φ : MvPowerSeries (Fin n) κ) : MvPowerSeries (Fin n ⊕ Fin e) κ :=
  fun D => t.T (φ (Finsupp.sumFinsuppEquivProdFinsupp D).1) (Finsupp.sumFinsuppEquivProdFinsupp D).2

theorem tsum_taylorMap_mul_eq_tsum_twist_mul (htr : ∀ c : κ, c ≠ 0 → ‖(c : Ω)‖ = 1) (t : TaylorDatum κ p e) (σ : Fin e → Ω) (hσ : ∀ b, ‖σ b‖ < 1)
    (χ : κ →+* Ω) (hχ : IsTwist t κ.subtype σ χ) {n : ℕ} (φ : MvPowerSeries (Fin n) κ) (w : (Fin n →₀ ℕ) → Ω)
    (hw : Tendsto w cofinite (𝓝 0)) (F : ((Fin n ⊕ Fin e) →₀ ℕ) → Ω)
    (hF : ∀ d K, F (Finsupp.sumFinsuppEquivProdFinsupp.symm (d, K)) = (t.T (φ d) K : Ω) * (w d * monomialValue σ K)) :
    ∑' D, F D = ∑' d, χ (φ d) * w d := by
  rw [← Finsupp.sumFinsuppEquivProdFinsupp.symm.tsum_eq]
  have hs : Summable fun x : (Fin n →₀ ℕ) × (Fin e →₀ ℕ) => F (Finsupp.sumFinsuppEquivProdFinsupp.symm x) := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    have h1 := tendsto_mul_cofinite_nhds_zero hw (tendsto_monomialValue_cofinite_zero σ hσ)
    refine squeeze_zero_norm (fun x => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 h1)
    rw [show x = (x.1, x.2) from rfl, hF, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_coe_le_one htr _)
  rw [hs.tsum_prod]
  refine tsum_congr fun d => ?_
  rw [apply_eq_evalSeries_taylorMap_of_isTwist htr t σ hσ χ hχ, evalSeries, ← tsum_mul_right]
  refine tsum_congr fun K => ?_
  rw [hF, monomialValue]; ring

theorem map_tsum_of_norm_map_eq (g : Ω ≃+* Ω) (hg : ∀ z, ‖g z‖ = ‖z‖) {D : Type*} (f : D → Ω) : g (∑' d, f d) = ∑' d, g (f d) := by
  have c1 : Continuous g := (AddMonoidHomClass.isometry_of_norm g hg).continuous
  have c2 : Continuous g.symm :=
    (AddMonoidHomClass.isometry_of_norm g.symm fun z => by rw [← hg, RingEquiv.apply_symm_apply]).continuous
  exact Function.LeftInverse.map_tsum f c1 c2 g.symm_apply_apply

theorem evalSeries_taylorSeries_eq_map_evalSeries (htr : ∀ c : κ, c ≠ 0 → ‖(c : Ω)‖ = 1) (t : TaylorDatum κ p e) (σ : Fin e → Ω) (hσ : ∀ b, ‖σ b‖ < 1)
    (g : Ω ≃+* Ω) (hg : ∀ z, ‖g z‖ = ‖z‖) (hχ : IsTwist t κ.subtype σ (g.toRingHom.comp κ.subtype)) {n : ℕ}
    (φ : MvPowerSeries (Fin n) κ) (z : Fin n → Ω) (hz : ∀ i, ‖z i‖ < 1) :
    evalSeries (taylorSeries t φ) (Sum.elim (fun i => g (z i)) σ) = g (evalSeries φ z) ∧
      ∀ i, evalPartialDeriv (taylorSeries t φ) (Sum.elim (fun i => g (z i)) σ) (.inl i) = g (evalPartialDeriv φ z i) := by
  have hz' : ∀ i, ‖g (z i)‖ < 1 := fun i => by rw [hg]; exact hz i
  refine ⟨?_, fun i => ?_⟩
  · rw [evalSeries, tsum_taylorMap_mul_eq_tsum_twist_mul htr t σ hσ _ hχ φ _ (tendsto_monomialValue_cofinite_zero _ hz'), evalSeries, map_tsum_of_norm_map_eq g hg]
    · exact tsum_congr fun d => by simp [monomialValue]
    · intro d K
      simp [taylorSeries, monomialValue, Fintype.prod_sum_type]
  · rw [evalPartialDeriv, tsum_taylorMap_mul_eq_tsum_twist_mul htr t σ hσ _ hχ φ _ (tendsto_natCast_mul_monomialValue_sub_single _ hz' i), evalPartialDeriv, map_tsum_of_norm_map_eq g hg]
    · exact tsum_congr fun d => by simp [monomialValue, mul_assoc]
    · intro d K
      simp [taylorSeries, monomialValue, Fintype.prod_sum_type, Finsupp.single_apply, mul_assoc]

theorem image_sharpClosure_subset_of_isTwist (htr : ∀ c : κ, c ≠ 0 → ‖(c : Ω)‖ = 1) (t : TaylorDatum κ p e) (σ : Fin e → Ω)
    (hσ : ∀ b, σ b ∈ sharpClosure κ L ∧ ‖σ b‖ < 1) (g : Ω ≃+* Ω) (hg : ∀ z, ‖g z‖ = ‖z‖)
    (hχ : IsTwist t κ.subtype σ (g.toRingHom.comp κ.subtype)) (hL : ∀ x ∈ L, g x ∈ sharpClosure κ L) :
    g '' sharpClosure κ L ⊆ sharpClosure κ L := by
  rintro _ ⟨_, ⟨S, y, j, hS, rfl⟩, rfl⟩
  have hG := (isSimpleZero_iff_isNondegenerateZero S y).1 hS
  let gL : L →+* sharpClosureSubfield κ L := (g.toRingHom.comp L.subtype).codRestrict _ fun x => hL x x.2
  let arg' : ∀ l : Fin S.r, Fin (S.n l) ⊕ Fin e → Fin S.m ⊕ Fin e := fun l => Sum.map (S.arg l) id
  let y' : Fin S.m ⊕ Fin e → Ω := Sum.elim (fun a => g (y a)) σ
  let r : Fin S.m ⊕ Fin S.r → (Fin S.m ⊕ Fin e) ⊕ Fin S.r := Sum.map .inl id
  have ha : ∀ l, (fun i => y' (arg' l i)) = Sum.elim (fun i => g (y (S.arg l i))) σ := fun l => by
    funext i; rcases i with i | b <;> rfl
  have tv := fun l => evalSeries_taylorSeries_eq_map_evalSeries htr t σ (fun b => (hσ b).2) g hg hχ (S.φ l) (fun i => y (S.arg l i)) (hG.2.1 l)
  have hv : evalVars arg' (fun l => taylorSeries t (S.φ l)) y' ∘ r = g.toRingHom ∘ evalVars S.arg S.φ y := by
    funext v
    rcases v with a | l
    · rfl
    · change evalSeries (taylorSeries t (S.φ l)) (fun i => y' (arg' l i)) = _
      rw [ha, (tv l).1]; rfl
  have dm := fun w P => eval₂_map_and_directionalDeriv_map L.subtype (evalVars S.arg S.φ y) w gL (sharpClosureSubfield κ L).subtype g.toRingHom (fun _ => rfl) P
  have c1 : Continuous g := (AddMonoidHomClass.isometry_of_norm g hg).continuous
  have key : IsNondegenerateZero (L := sharpClosureSubfield κ L) arg' (fun l => taylorSeries t (S.φ l))
      (Sum.elim (fun a => rename r (map gL (S.G a))) fun b => X (.inl (.inr b)) - C ⟨σ b, (hσ b).1⟩) y'
      (closure (L : Set Ω)) := by
    refine ⟨?_, ?_, ?_, fun u hu => ?_⟩
    · rintro (a | b)
      · have h1 : g '' closure (L : Set Ω) ⊆ closure (closure (L : Set Ω)) :=
          (image_closure_subset_closure_image c1).trans (closure_mono (by
            rintro _ ⟨x, hx, rfl⟩; exact sharpClosure_subset_closure (hL x hx)))
        rw [closure_closure] at h1
        exact h1 ⟨_, hG.1 a, rfl⟩
      · exact sharpClosure_subset_closure (hσ b).1
    · rintro l (i | b)
      · change ‖g _‖ < 1
        rw [hg]; exact hG.2.1 l i
      · exact (hσ b).2
    · rintro (a | b)
      · rw [Sum.elim_inl, eval₂_rename, hv, (dm 0 _).1, hG.2.2.1 a, map_zero]
      · simp [evalVars, y']
    · have h1 : ∀ b, u (.inr b) = 0 := fun b => by simpa [tangentVector] using hu (.inr b)
      have ht : tangentVector arg' (fun l => taylorSeries t (S.φ l)) y' u ∘ r =
          g.toRingHom ∘ tangentVector S.arg S.φ y fun a => g.symm (u (.inl a)) := by
        funext v
        rcases v with a | l
        · exact (g.apply_symm_apply _).symm
        · change ∑ i, evalPartialDeriv (taylorSeries t (S.φ l)) (fun i => y' (arg' l i)) i * u (arg' l i) =
            g (∑ i, evalPartialDeriv (S.φ l) (fun i => y (S.arg l i)) i * g.symm (u (.inl (S.arg l i))))
          rw [ha, Fintype.sum_sum_type, map_sum]
          simp [arg', h1, (tv l).2]
      have h2 := hG.2.2.2 (fun a => g.symm (u (.inl a))) fun a => by
        have := hu (.inl a)
        rw [Sum.elim_inl, directionalDeriv_rename, hv, ht, (dm _ _).2] at this
        exact g.injective (this.trans (map_zero g).symm)
      funext v
      rcases v with a | b
      · simpa using congrFun h2 a
      · exact h1 b
  exact mem_sharpClosure_of_coeffs_subset_sharpClosure (fun _ hx => hx) key (.inl j)

theorem sharpClosureProperties (κ : Subfield Ω) [CharP κ p] (t : TaylorDatum κ p e) : SharpClosureProperties κ t := by
  intro L hκ htr
  refine ⟨⟨sharpClosureSubfield κ L, rfl⟩, fun z hz => mem_sharpClosure_of_mem hz, fun g S hg hcl hS hσ hχ => image_sharpClosure_subset_of_isTwist htr t _ hσ g hg hχ ?_⟩
  have : L ≤ (sharpClosureSubfield κ L).comap g.toRingHom := by
    conv_lhs => rw [← hcl]
    rw [Subfield.closure_le]
    rintro x (hx | hx)
    · exact apply_mem_sharpClosure_of_isTwist hκ htr t _ hσ _ hχ ⟨x, hx⟩
    · exact hS x hx
  exact fun x hx => this hx

end Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros

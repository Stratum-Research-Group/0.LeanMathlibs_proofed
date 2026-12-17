import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChainToZeroPotential
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialFractionClosure
import Desingularization.LogResolution.FFiniteResolution.PBasis.SmallValuationOfResidueLift
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisFractionRing
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdicCompletionEval
open scoped NNReal IntermediateField

universe u


namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace TranscendentalAdjoin
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem isMonomialInCompletion_inv (R : Subring Ω) {r : ℕ} (x : Fin r → Ω) {m : Ω} (hm : IsMonomialInCompletion w R x m) :
    IsMonomialInCompletion w R x m⁻¹ := by
  obtain ⟨e, he, he0, hei, a, rfl⟩ := hm
  refine ⟨e⁻¹, hei, inv_ne_zero he0, by simpa using he, -a, ?_⟩
  rw [mul_inv, ← Finset.prod_inv_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.neg_apply, zpow_neg]

theorem isMonomialInCompletion_pow (R : Subring Ω) (hw : ∀ x : R, w (x : Ω) ≤ 1) {r : ℕ} (x : Fin r → Ω) (hx0 : ∀ i, x i ≠ 0)
    {m : Ω} (hm : IsMonomialInCompletion w R x m) (k : ℕ) : IsMonomialInCompletion w R x (m ^ k) := by
  induction k with
  | zero => simpa using isMonomialInCompletion_one w R x
  | succ k ih => rw [pow_succ]; exact isMonomialInCompletion_mul w R hw x hx0 ih hm

theorem isMonomialInCompletion_zpow (R : Subring Ω) (hw : ∀ x : R, w (x : Ω) ≤ 1) {r : ℕ} (x : Fin r → Ω) (hx0 : ∀ i, x i ≠ 0)
    {m : Ω} (hm : IsMonomialInCompletion w R x m) (k : ℤ) : IsMonomialInCompletion w R x (m ^ k) := by
  cases k with
  | ofNat k => simpa using isMonomialInCompletion_pow R hw x hx0 hm k
  | negSucc k => rw [zpow_negSucc]; exact isMonomialInCompletion_inv R x (isMonomialInCompletion_pow R hw x hx0 hm (k + 1))

theorem isMonomialInCompletion_prod (R : Subring Ω) (hw : ∀ x : R, w (x : Ω) ≤ 1) {r : ℕ} (x : Fin r → Ω) (hx0 : ∀ i, x i ≠ 0)
    {ι : Type*} (s : Finset ι) (f : ι → Ω) (hf : ∀ i ∈ s, IsMonomialInCompletion w R x (f i)) :
    IsMonomialInCompletion w R x (∏ i ∈ s, f i) :=
  Finset.prod_induction f (IsMonomialInCompletion w R x) (fun _ _ ha hb => isMonomialInCompletion_mul w R hw x hx0 ha hb) (isMonomialInCompletion_one w R x) hf

end

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem stateLiesIn_monomialFractionClosure {κ₀ : Subfield Ω} {K₀ : Set Ω} {n₀ r₀ d₀ : ℕ} {ψ : Ω}
    (σ : ThickUniformizationState p w κ₀ K₀ n₀ r₀ d₀ ψ) {κ : Subfield Ω} {N : ℕ} {τ : Fin N → Ω} (d : RegularLocalChartData p w κ τ)
    (A₀ : Subring Ω) (hDen : BaseLeMonomialFractionRing p w (A₀ : Set Ω) σ.ch) (hU : σ.U ∈ A₀)
    (hUh : σ.U ∈ adicCompletion w d.R.toSubring) (hM1 : RefinesStateBoundary d σ.toUniformizationState) :
    StateLiesIn (monomialFractionClosure w (A₀ : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) σ.toUniformizationState := by
  have hw := regularLocalChartData_valuation_le_one d
  have hx0 := regularLocalChartData_boundaryCoord_ne_zero d
  have hS : ∀ u : σ.l, u ∈ σ.ch.S → ((u : Ω)) ∈ adicCompletion w d.R.toSubring := by
    intro u hu
    apply hM1.1
    apply mem_adicCompletion_of_mem
    apply Subring.subset_closure
    refine ⟨(u : Ω), ?_, 1, one_mem _, map_one w, (div_one _).symm⟩
    exact Algebra.mem_sup_left (Subalgebra.mem_map.mpr ⟨u, hu, rfl⟩)
  have hmono : ∀ z : σ.l, Desingularization.IsUnitTimesMonomial σ.ch.S σ.ch.x z →
      IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (z : Ω) := by
    intro z hz
    obtain ⟨e, a, rfl⟩ := hz
    have h1 : ((e : σ.ch.S) : σ.l) * (((e⁻¹ : σ.ch.Sˣ) : σ.ch.S) : σ.l) = 1 := by
      rw [← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one]
    have h1' : (((e : σ.ch.S) : σ.l) : Ω) * ((((e⁻¹ : σ.ch.Sˣ) : σ.ch.S) : σ.l) : Ω) = 1 := by
      have := congrArg (fun t : σ.l => (t : Ω)) h1
      simpa using this
    have hprod : IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω))
        (∏ i, (((σ.ch.x i : σ.ch.S) : σ.l) : Ω) ^ a i) :=
      isMonomialInCompletion_prod _ hw _ hx0 _ _ fun i _ => isMonomialInCompletion_zpow _ hw _ hx0 (hM1.2 i) (a i)
    have hu := isMonomialInCompletion_unit_mul w d.R.toSubring hw _ hprod (hS _ (e : σ.ch.S).2) (left_ne_zero_of_mul_eq_one h1')
      (by rw [inv_eq_of_mul_eq_one_right h1']; exact hS _ (((e⁻¹ : σ.ch.Sˣ) : σ.ch.S)).2)
    convert hu using 1
    push_cast
    rfl
  obtain ⟨sF, b, hsF, hb, ⟨bl, hbl, hbm⟩, hBsub⟩ := hDen
  rw [Subring.closure_eq] at hb
  have hbmono : IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) b := hbl ▸ hmono bl hbm
  have hb0 : b ≠ 0 := ne_zero_of_isMonomialInCompletion w d.R.toSubring _ hx0 hbmono
  have hP : ∀ z ∈ Subring.closure ((A₀ : Set Ω) ∪ (fun a => a / b) '' (sF : Set Ω)),
      ∃ G ∈ A₀, ∃ k : ℕ, z * b ^ k = G := by
    intro z hz
    induction hz using Subring.closure_induction with
    | mem z hz =>
      rcases hz with hz | ⟨a, ha, rfl⟩
      · exact ⟨z, hz, 0, by simp⟩
      · refine ⟨a, ?_, 1, by field_simp⟩
        have := hsF a ha
        rwa [Subring.closure_eq] at this
    | zero => exact ⟨0, zero_mem _, 0, by simp⟩
    | one => exact ⟨1, one_mem _, 0, by simp⟩
    | add z z' _ _ h h' =>
      obtain ⟨G, hG, k, hk⟩ := h
      obtain ⟨G', hG', k', hk'⟩ := h'
      refine ⟨G * b ^ k' + G' * b ^ k, A₀.add_mem (A₀.mul_mem hG (A₀.pow_mem hb _))
        (A₀.mul_mem hG' (A₀.pow_mem hb _)), k + k', ?_⟩
      rw [← hk, ← hk', pow_add]; ring
    | neg z _ h =>
      obtain ⟨G, hG, k, hk⟩ := h
      exact ⟨-G, A₀.neg_mem hG, k, by rw [← hk]; ring⟩
    | mul z z' _ _ h h' =>
      obtain ⟨G, hG, k, hk⟩ := h
      obtain ⟨G', hG', k', hk'⟩ := h'
      exact ⟨G * G', A₀.mul_mem hG hG', k + k', by rw [← hk, ← hk', pow_add]; ring⟩
  have hzero : ∀ j : ℕ, (0 : Ω) / (∏ i, ((d.x i : d.R) : Ω)) ^ j ∈ adicCompletion w d.R.toSubring := by
    intro j; rw [zero_div]; exact mem_adicCompletion_of_mem w _ (zero_mem _)
  refine ⟨?_, hUh, fun j => ⟨σ.U, hU, 1, one_mem _, isMonomialInCompletion_one w _ _, by rw [div_one]; exact hUh, ?_⟩⟩
  swap
  · rw [div_one, sub_self]; exact hzero j
  intro f hf
  obtain ⟨s, hs, rfl⟩ := Subalgebra.mem_map.mp hf
  have hfh := hS s hs
  obtain ⟨g, hg, h, hh, hwh, hsgh⟩ := (σ.ch.loc s).mp hs
  have hmemB : ∀ t : σ.l, t ∈ σ.ch.B →
      (t : Ω) ∈ Subring.closure ((A₀ : Set Ω) ∪ (fun a => a / b) '' (sF : Set Ω)) :=
    fun t ht => hBsub (Subalgebra.mem_map.mpr ⟨t, ht, rfl⟩)
  obtain ⟨G, hG, k1, hk1⟩ := hP _ (hmemB g hg)
  obtain ⟨H, hH, k2, hk2⟩ := hP _ (hmemB h hh)
  have hhS : h ∈ σ.ch.S := (σ.ch.loc h).mpr ⟨h, hh, 1, one_mem _, map_one _, (div_one h).symm⟩
  have hhiS : h⁻¹ ∈ σ.ch.S := (σ.ch.loc h⁻¹).mpr ⟨1, one_mem _, h, hh, hwh, (one_div h).symm⟩
  have hh0 : (h : Ω) ≠ 0 := by
    intro h0
    have : Desingularization.restrict w σ.l h = 0 := by
      show w ((h : Ω)) = 0
      rw [h0, map_zero]
    rw [hwh] at this; exact one_ne_zero this
  have hfe : ((s : σ.l) : Ω) = (g : Ω) / (h : Ω) := by rw [hsgh]; push_cast; rfl
  refine ⟨hfh, fun j => ⟨G * b ^ k2, A₀.mul_mem hG (A₀.pow_mem hb _), H * b ^ k1,
    A₀.mul_mem hH (A₀.pow_mem hb _), ?_, ?_, ?_⟩⟩
  · have e : H * b ^ k1 = (h : Ω) * b ^ (k2 + k1) := by rw [← hk2, pow_add]; ring
    rw [e]
    exact isMonomialInCompletion_unit_mul w d.R.toSubring hw _ (isMonomialInCompletion_pow _ hw _ hx0 hbmono _) (hS h hhS) hh0
      (by have := hS _ hhiS; push_cast at this; exact this)
  · have e : G * b ^ k2 / (H * b ^ k1) = ((s : σ.l) : Ω) := by
      rw [hfe, ← hk1, ← hk2]; field_simp
    rw [e]; exact hfh
  · have e : G * b ^ k2 / (H * b ^ k1) = ((s : σ.l) : Ω) := by
      rw [hfe, ← hk1, ← hk2]; field_simp
    have e' : σ.l.val s - G * b ^ k2 / (H * b ^ k1) = 0 := by rw [e]; exact sub_self _
    rw [e']; exact hzero j

end TranscendentalAdjoin

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.TranscendentalAdjoin in
theorem chartedInitialStateInClosure (p : ℕ) [Fact p.Prime] : ChartedInitialStateInClosure.{u} p := by
  intro Ω _ _ _ w _ κ₀ K₀ n r₀ d₀ ψ _ _ σ κ N τ d A₀ hA hDen hU hM1
  exact stateLiesIn_monomialFractionClosure σ d A₀ hDen hU (hA hU) hM1

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

def ExistsPBasisAndDenominatorElement : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)
    (κ : Subfield Ω) (l : IntermediateField κ Ω) (T : Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w l) → Transcendental l T →
    ∀ (Al A₀ : Subalgebra κ (l ⊔ κ⟮T⟯ : IntermediateField κ Ω)) (T' : (l ⊔ κ⟮T⟯ : IntermediateField κ Ω)),
      Al.FG → (∀ g ∈ Al, ((g : Ω)) ∈ l ∧ w g ≤ 1) → (∀ f ∈ l, ∃ a ∈ Al, ∃ b ∈ Al, f = (a : Ω) / b) →
      (l ⊔ κ⟮(T' : Ω)⟯ : IntermediateField κ Ω) = l ⊔ κ⟮T⟯ → (∀ g, g ∈ A₀ ↔ g ∈ Al ⊔ Algebra.adjoin κ {T'}) →
      ∃ (N : ℕ) (τ : Fin N → (l ⊔ κ⟮T⟯ : IntermediateField κ Ω)), (∀ i, τ i ∈ A₀) ∧ ThickLocalUniformization.IsPBasis p τ ∧
        ∃ b₀ ∈ Al, IsPSpanningMultiplier p A₀ τ b₀

def ThickOfThickAdjoinTranscendental : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
  ∀ (κ : Subfield Ω) (l : IntermediateField κ Ω) (T : Ω) (n : ℕ), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w l) →
    Algebra.trdeg κ l = n → Transcendental l T → ThickLocalUniformization.IsThick p (Desingularization.restrict w (l ⊔ κ⟮T⟯)) →
    Desingularization.LogResolution.LocalMonomialization.SameRatRankResTrdeg w l (l ⊔ κ⟮T⟯) → ThickLocalUniformization.IsThick p (Desingularization.restrict w l)

def ExistsInitialChart : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), ThickLocalUniformization.IsCompleteValuation w →
  ∀ (κ : Subfield Ω) (l : IntermediateField κ Ω) (T : Ω) (n : ℕ), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w l) →
    ThickLocalUniformization.IsThick p (Desingularization.restrict w l) → Algebra.trdeg κ l = n → ThickLocalUniformization.LocalUniformizationThickOfFFinite.{u} p n →
    ∀ (Al : Subalgebra κ (l ⊔ κ⟮T⟯ : IntermediateField κ Ω)),
      Al.FG → (∀ g ∈ Al, ((g : Ω)) ∈ l ∧ w g ≤ 1) → (∀ f ∈ l, ∃ a ∈ Al, ∃ b ∈ Al, f = (a : Ω) / b) →
      ∀ b₀ ∈ Al, b₀ ≠ 0 →
      ∃ C : CoordinateChart p w κ l, (∀ g ∈ Al, ((g : Ω)) ∈ C.ambientSubring) ∧
        BaseLeMonomialFractionRing p w ((Al.map (l ⊔ κ⟮T⟯ : IntermediateField κ Ω).val : Subalgebra κ Ω) : Set Ω) C ∧
        IsMonomialInChart p w C (b₀ : Ω)

namespace TranscendentalAdjoin

variable {p}

theorem exists_eq_sum_mul_pow_of_mem_sup_adjoin {Ω : Type u} [Field Ω] {κ : Subfield Ω} {K : IntermediateField κ Ω} (Al : Subalgebra κ K) (T' : K)
    {g : K} (hg : g ∈ Al ⊔ Algebra.adjoin κ {T'}) :
    ∃ (M : ℕ) (c : ℕ → K), (∀ j, c j ∈ Al) ∧ g = ∑ j ∈ Finset.range M, c j * T' ^ j := by
  let S' : Subalgebra κ K := ((Polynomial.aeval T' : Polynomial Al →ₐ[Al] K).range).restrictScalars κ
  have h1 : Al ≤ S' := fun a ha => ⟨Polynomial.C ⟨a, ha⟩, by simp⟩
  have h2 : Algebra.adjoin κ {T'} ≤ S' :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ⟨Polynomial.X, by simp⟩)
  obtain ⟨P, hP⟩ := (sup_le h1 h2) hg
  refine ⟨P.natDegree + 1, fun j => ((P.coeff j : Al) : K), fun j => (P.coeff j).2, ?_⟩
  rw [← hP]
  show Polynomial.aeval T' P = _
  rw [Polynomial.aeval_eq_sum_range]
  simp [Algebra.smul_def]

theorem baseLeMonomialFractionRing_mono {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0} {κ : Subfield Ω}
    {l : IntermediateField κ Ω} {A A' : Set Ω} (hAA : A ⊆ A') {C : CoordinateChart p w κ l} (h : BaseLeMonomialFractionRing p w A C) :
    BaseLeMonomialFractionRing p w A' C := by
  obtain ⟨s, b, hs, hb, hbm, hB⟩ := h
  have hc : Subring.closure A ≤ Subring.closure A' := Subring.closure_mono hAA
  refine ⟨s, b, fun a ha => hc (hs a ha), hc hb, hbm, hB.trans ?_⟩
  exact Subring.closure_mono (Set.union_subset_union_left _ hAA)

end TranscendentalAdjoin

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace TranscendentalAdjoin

section
open Polynomial
variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p]

theorem mem_adjoin_simple_of_mem_sup {κ : Subfield Ω} (l : IntermediateField κ Ω) (T : Ω) {x : Ω}
    (hx : x ∈ (l ⊔ κ⟮T⟯ : IntermediateField κ Ω)) : x ∈ IntermediateField.adjoin l {T} := by
  have h : (l ⊔ κ⟮T⟯ : IntermediateField κ Ω) ≤ (IntermediateField.adjoin l {T}).restrictScalars κ := by
    refine sup_le (fun y hy => ?_) (IntermediateField.adjoin_simple_le_iff.mpr ?_)
    · exact (IntermediateField.adjoin l {T}).algebraMap_mem ⟨y, hy⟩
    · exact IntermediateField.mem_adjoin_simple_self l T
  exact h hx

theorem exists_eq_aeval_div_aeval_of_mem_adjoin {κ : Subfield Ω} (l : IntermediateField κ Ω) (T : Ω) {x : Ω}
    (hx : x ∈ IntermediateField.adjoin l {T}) :
    ∃ r s : Polynomial l, aeval T s ≠ 0 ∧ x = aeval T r / aeval T s := by
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff l x).mp hx
  by_cases hs : aeval T s = 0
  · exact ⟨0, 1, by simp, by rw [hrs, hs]; simp⟩
  · exact ⟨r, s, hs, hrs⟩

theorem isPIndependent_sup_of_transcendental {κ : Subfield Ω} (l : IntermediateField κ Ω) (T : Ω) (hT : Transcendental l T) {m : ℕ}
    (b : Fin m → l) (hb : ThickLocalUniformization.IsPIndependent p b) :
    ThickLocalUniformization.IsPIndependent p (fun j => (⟨(b j : Ω), (le_sup_left : l ≤ l ⊔ κ⟮T⟯) (b j).2⟩ :
      (l ⊔ κ⟮T⟯ : IntermediateField κ Ω))) := by
  have : CharP l p := ((algebraMap l Ω).charP_iff_charP p).mpr inferInstance
  intro a ha
  have haΩ : ∑ j, (b j : Ω) * (a j : Ω) ^ p = 0 := by
    have := congrArg (fun z : (l ⊔ κ⟮T⟯ : IntermediateField κ Ω) => (z : Ω)) ha
    simpa using this
  have hrep : ∀ j, ∃ r s : Polynomial l, aeval T s ≠ 0 ∧ (a j : Ω) = aeval T r / aeval T s :=
    fun j => exists_eq_aeval_div_aeval_of_mem_adjoin l T (mem_adjoin_simple_of_mem_sup l T (a j).2)
  choose r s hs hrs using hrep
  let P : Fin m → Polynomial l := fun j => r j * ∏ k ∈ Finset.univ.erase j, s k
  have hQ : (∏ k, aeval T (s k)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hs k
  have hP : ∀ j, aeval T (P j) = (a j : Ω) * ∏ k, aeval T (s k) := by
    intro j
    simp only [P, map_mul, map_prod]
    rw [hrs j, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    field_simp [hs j]
  let F : Polynomial l := ∑ j, C (b j) * P j ^ p
  have hF : aeval T F = 0 := by
    have : aeval T F = (∑ j, (b j : Ω) * (a j : Ω) ^ p) * (∏ k, aeval T (s k)) ^ p := by
      simp only [F, map_sum, map_mul, map_pow, aeval_C, hP, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (algebraMap l Ω) (b j) = (b j : Ω) from rfl, mul_pow]; ring
    rw [this, haΩ, zero_mul]
  have hF0 : F = 0 := by
    by_contra hne
    exact hT ⟨F, hne, hF⟩
  have hcoef : ∀ k, ∀ j, (P j).coeff k = 0 := by
    intro k
    have hk : F.coeff (k * p) = ∑ j, b j * ((P j).coeff k) ^ p := by
      simp only [F, finsetSum_coeff, coeff_C_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← map_frobenius_expand, coeff_map, coeff_expand_mul (Fact.out : p.Prime).pos]
      rfl
    rw [hF0, coeff_zero] at hk
    exact hb _ hk.symm
  intro i
  have hPi : P i = 0 := Polynomial.ext fun k => by rw [hcoef k i, coeff_zero]
  have := hP i
  rw [hPi, map_zero] at this
  have hai : (a i : Ω) = 0 := by
    rcases mul_eq_zero.mp this.symm with h | h
    · exact h
    · exact absurd h hQ
  exact Subtype.ext hai

end

end TranscendentalAdjoin

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.TranscendentalAdjoin in
theorem thickOfThickAdjoinTranscendental (p : ℕ) [Fact p.Prime] : ThickOfThickAdjoinTranscendental.{u} p := by
  intro Ω _ _ _ w hc κ l T n hκ hl hn hT hth hrs m b hb
  obtain ⟨c, hc0, hcb⟩ := hth m _ (isPIndependent_sup_of_transcendental l T hT b hb)
  refine ⟨c, hc0, fun a i => ?_⟩
  have := hcb (fun j => ⟨(a j : Ω), (le_sup_left : l ≤ l ⊔ κ⟮T⟯) (a j).2⟩) i
  change c * w ((a i : Ω)) ^ p ≤ w (((∑ j, b j * a j ^ p : l)) : Ω)
  change c * w ((a i : Ω)) ^ p ≤ w (((∑ j, _ * _ ^ p : (l ⊔ κ⟮T⟯ : IntermediateField κ Ω))) : Ω) at this
  push_cast at this ⊢
  exact this

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace TranscendentalAdjoin

section
variable {p : ℕ} [Fact p.Prime] {F : Type u} [Field F] [CharP F p]

theorem exists_pow_mul_eq_sum_prod_pow_mul_pow (A : Subring F) (E : Set F) {N : ℕ} (τ : Fin N → F) (β : Finset F) (hβ : ∀ z ∈ β, z ∈ A)
    (hgen : ∀ a ∈ A, ∃ c : F → F, (∀ z, c z ∈ A) ∧ a = ∑ z ∈ β, c z ^ p * z)
    (hspan : ∀ f ∈ A, ∃ e : (Fin N → Fin p) → F, (∀ I, e I ∈ E) ∧ f = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * e I ^ p)
    (hfrac : ∀ f ∈ E, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ f = a / b) :
    ∃ b₀ ∈ A, b₀ ≠ 0 ∧ ∀ a ∈ A, ∃ c : (Fin N → Fin p) → F, (∀ I, c I ∈ A) ∧
      b₀ ^ p * a = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * c I ^ p := by
  classical
  have hz : ∀ z ∈ β, ∃ d ∈ A, d ≠ 0 ∧ ∃ g : (Fin N → Fin p) → F, (∀ I, g I ∈ A) ∧
      d ^ p * z = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * g I ^ p := by
    intro z hzβ
    obtain ⟨e, heE, hze⟩ := hspan z (hβ z hzβ)
    have hfr : ∀ I, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ e I = a / b := fun I => hfrac _ (heE I)
    choose n hn dd hdd hdd0 hne using hfr
    refine ⟨∏ I, dd I, A.prod_mem fun I _ => hdd I, Finset.prod_ne_zero_iff.mpr fun I _ => hdd0 I,
      fun I => n I * ∏ J ∈ Finset.univ.erase I, dd J, fun I => A.mul_mem (hn I) (A.prod_mem fun J _ => hdd J), ?_⟩
    rw [hze, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hne I, ← Finset.mul_prod_erase _ _ (Finset.mem_univ I)]
    have h0 := pow_ne_zero p (hdd0 I)
    rw [div_pow]
    field_simp
    ring
  choose! d hd hd0 g hg hdg using hz
  refine ⟨∏ z ∈ β, d z, A.prod_mem fun z hzβ => hd z hzβ, Finset.prod_ne_zero_iff.mpr fun z hzβ => hd0 z hzβ, ?_⟩
  intro a ha
  obtain ⟨c, hc, rfl⟩ := hgen a ha
  refine ⟨fun I => ∑ z ∈ β, c z * (∏ z' ∈ β.erase z, d z') * g z I, fun I => A.sum_mem fun z hzβ =>
    A.mul_mem (A.mul_mem (hc z) (A.prod_mem fun z' hz' => hd z' (Finset.mem_of_mem_erase hz'))) (hg z hzβ I), ?_⟩
  have hfrob : ∀ I, (∑ z ∈ β, c z * (∏ z' ∈ β.erase z, d z') * g z I) ^ p =
      ∑ z ∈ β, (c z * (∏ z' ∈ β.erase z, d z') * g z I) ^ p := fun I => by
    exact sum_pow_char _ _ _
  simp_rw [hfrob, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hzβ => ?_
  have e1 : (∏ z ∈ β, d z) ^ p * (c z ^ p * z) = (c z * ∏ z' ∈ β.erase z, d z') ^ p * (d z ^ p * z) := by
    rw [← Finset.mul_prod_erase _ _ hzβ]; ring
  rw [e1, hdg z hzβ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  ring

end

end TranscendentalAdjoin

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

def ExistsPBasisExtendingByParameter : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)
    (κ : Subfield Ω) (l : IntermediateField κ Ω) (T : Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w l) → Transcendental l T →
    ∀ (Al : Subalgebra κ (l ⊔ κ⟮T⟯ : IntermediateField κ Ω)) (T' : (l ⊔ κ⟮T⟯ : IntermediateField κ Ω)),
      Al.FG → (∀ g ∈ Al, ((g : Ω)) ∈ l ∧ w g ≤ 1) → (∀ f ∈ l, ∃ a ∈ Al, ∃ b ∈ Al, f = (a : Ω) / b) →
      (l ⊔ κ⟮(T' : Ω)⟯ : IntermediateField κ Ω) = l ⊔ κ⟮T⟯ →
      ∃ (e : ℕ) (t : Fin e → (l ⊔ κ⟮T⟯ : IntermediateField κ Ω)), (∀ i, t i ∈ Al) ∧
        (∀ f : (l ⊔ κ⟮T⟯ : IntermediateField κ Ω), (f : Ω) ∈ l → ∃ a : (Fin e → Fin p) → (l ⊔ κ⟮T⟯ : IntermediateField κ Ω),
          (∀ I, (a I : Ω) ∈ l) ∧ f = ∑ I, (∏ i, t i ^ (I i : ℕ)) * a I ^ p) ∧
        ThickLocalUniformization.IsPBasis p (Fin.cons T' t : Fin (e + 1) → (l ⊔ κ⟮T⟯ : IntermediateField κ Ω))

namespace TranscendentalAdjoin

variable {p}

theorem charP_of_injective {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (hf : Function.Injective f) [CharP S p] :
    CharP R p :=
  ⟨fun x => by rw [← (map_eq_zero_iff f hf), map_natCast, CharP.cast_eq_zero_iff S p]⟩

theorem exists_finset_eq_sum_pow_mul_of_frobenius_finite (A : Type u) [CommRing A] [CharP A p] (hk : (frobenius A p).Finite) :
    ∃ β : Finset A, ∀ c : A, ∃ f : A → A, c = ∑ z ∈ β, f z ^ p * z := by
  have hk' : ((algebraMap (frobenius A p).range A).comp (frobenius A p).rangeRestrict).Finite := by
    convert hk using 1
    ext x; rfl
  have h1 := RingHom.Finite.of_comp_finite hk'
  rw [RingHom.finite_algebraMap] at h1
  obtain ⟨β, hβ⟩ := h1.fg_top
  refine ⟨β, fun c => ?_⟩
  have hc : c ∈ Submodule.span (frobenius A p).range (β : Set A) := hβ ▸ Submodule.mem_top
  obtain ⟨g, -, hg⟩ := Submodule.mem_span_finset.mp hc
  have hgp : ∀ z, ∃ y : A, y ^ p = ((g z : (frobenius A p).range) : A) := fun z => by
    obtain ⟨y, hy⟩ := (g z).2
    exact ⟨y, by rw [← hy, frobenius_def]⟩
  choose f hf using hgp
  refine ⟨f, ?_⟩
  rw [← hg]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hf z]; rfl

end TranscendentalAdjoin

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace TranscendentalAdjoin

section
variable {p : ℕ} [hp : Fact p.Prime] {K : Type u} [CommRing K] [CharP K p]

theorem exists_pow_mul_sum_pow_eq_sum_cons (S : Subring K) {e : ℕ} (t : Fin e → K) (T' b₀ : K) (hT' : T' ∈ S) (M : ℕ) (c : ℕ → K)
    (hb : ∀ j, ∃ d : (Fin e → Fin p) → K, (∀ I, d I ∈ S) ∧ b₀ ^ p * c j = ∑ I, (∏ i, t i ^ (I i : ℕ)) * d I ^ p) :
    ∃ C : (Fin (e + 1) → Fin p) → K, (∀ J, C J ∈ S) ∧
      b₀ ^ p * ∑ j ∈ Finset.range M, c j * T' ^ j =
        ∑ J, (∏ i, (Fin.cons T' t : Fin (e + 1) → K) i ^ (J i : ℕ)) * C J ^ p := by
  classical
  choose d hdS hd using hb
  let rj : ℕ → Fin p := fun j => ⟨j % p, Nat.mod_lt j hp.out.pos⟩
  let C : (Fin (e + 1) → Fin p) → K := fun J =>
    ∑ j ∈ Finset.range M, if J 0 = rj j then d j (Fin.tail J) * T' ^ (j / p) else 0
  refine ⟨C, fun J => S.sum_mem fun j _ => ?_, ?_⟩
  · split_ifs
    · exact S.mul_mem (hdS j _) (S.pow_mem hT' _)
    · exact S.zero_mem
  have hpow : ∀ J, C J ^ p = ∑ j ∈ Finset.range M,
      if J 0 = rj j then d j (Fin.tail J) ^ p * T' ^ (p * (j / p)) else 0 := by
    intro J
    simp only [C]
    rw [sum_pow_char]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [mul_pow, pow_mul']
    · exact zero_pow hp.out.ne_zero
  simp_rw [hpow, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← (Fin.consEquiv (fun _ : Fin (e + 1) => Fin p)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rw [← mul_assoc, hd j, Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.tail_cons, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (rj j), if_pos (Finset.mem_univ _), Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have hj : T' ^ j = T' ^ (j % p) * T' ^ (p * (j / p)) := by rw [← pow_add, Nat.mod_add_div]
  rw [hj, show ((rj j : Fin p) : ℕ) = j % p from rfl]
  ring

end

end TranscendentalAdjoin

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.TranscendentalAdjoin

theorem existsPBasisAndDenominatorElement_of_extendingByParameter {p : ℕ} [Fact p.Prime] (hK : ExistsPBasisExtendingByParameter.{u} p) : ExistsPBasisAndDenominatorElement.{u} p := by
  classical
  intro Ω _ _ w κ l T hκ hl hT Al A₀ T' hAlfg hAll hAlfr hsup hA₀eq
  obtain ⟨e, t, htAl, htspan, htB⟩ := hK Ω w κ l T hκ hl hT Al T' hAlfg hAll hAlfr hsup
  have : CharP κ p := charP_of_injective (algebraMap κ Ω) (algebraMap κ Ω).injective
  have : CharP (l ⊔ κ⟮T⟯ : IntermediateField κ Ω) p :=
    charP_of_injective (algebraMap (l ⊔ κ⟮T⟯ : IntermediateField κ Ω) Ω) (algebraMap (l ⊔ κ⟮T⟯ : IntermediateField κ Ω) Ω).injective
  have : CharP Al p := charP_of_injective (algebraMap Al (l ⊔ κ⟮T⟯ : IntermediateField κ Ω)) Subtype.val_injective
  have : Algebra.FiniteType κ Al := (Subalgebra.fg_iff_finiteType Al).mp hAlfg
  have hfr : (frobenius Al p).Finite := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.FrobeniusFiniteEssFiniteType.frobenius_finite_of_essFiniteType (p := p) κ Al hκ
  obtain ⟨β, hβ⟩ := exists_finset_eq_sum_pow_mul_of_frobenius_finite Al hfr
  have hAlA₀ : ∀ g ∈ Al, g ∈ A₀ := fun g hg => (hA₀eq g).mpr ((le_sup_left : Al ≤ Al ⊔ _) hg)
  have hT'A₀ : T' ∈ A₀ :=
    (hA₀eq T').mpr ((le_sup_right : Algebra.adjoin κ {T'} ≤ _) (Algebra.subset_adjoin rfl))
  obtain ⟨b₀, hb₀A, hb₀0, hb₀⟩ := exists_pow_mul_eq_sum_prod_pow_mul_pow (p := p) Al.toSubring
    {x : (l ⊔ κ⟮T⟯ : IntermediateField κ Ω) | (x : Ω) ∈ l} t
    (β.image (fun z : Al => (z : (l ⊔ κ⟮T⟯ : IntermediateField κ Ω))))
    (by
      intro z hz
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hz
      exact y.2)
    (by
      intro a ha
      obtain ⟨f, hf⟩ := hβ ⟨a, ha⟩
      refine ⟨fun x => if h : x ∈ Al then ((f ⟨x, h⟩ : Al) : (l ⊔ κ⟮T⟯ : IntermediateField κ Ω)) else 0,
        fun x => ?_, ?_⟩
      · by_cases h : x ∈ Al
        · simp only [dif_pos h]; exact (f ⟨x, h⟩).2
        · simp only [dif_neg h]; exact Al.zero_mem
      · rw [Finset.sum_image (fun x _ y _ h => Subtype.val_injective h)]
        have h2 : a = ((∑ z ∈ β, f z ^ p * z : Al) : (l ⊔ κ⟮T⟯ : IntermediateField κ Ω)) :=
          congrArg Subtype.val hf
        rw [h2]
        push_cast
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [dif_pos z.2])
    (fun f hf => htspan f (hAll f hf).1)
    (by
      intro f hf
      obtain ⟨a, ha, b, hb, hab⟩ := hAlfr (f : Ω) hf
      by_cases hb0 : b = 0
      · refine ⟨0, Al.zero_mem, 1, Al.one_mem, one_ne_zero, ?_⟩
        apply Subtype.ext
        rw [hab, hb0]
        simp
      · refine ⟨a, ha, b, hb, hb0, Subtype.ext ?_⟩
        rw [hab]
        push_cast
        rfl)
  refine ⟨e + 1, Fin.cons T' t, ?_, htB, b₀, hb₀A, hAlA₀ b₀ hb₀A, hb₀0, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hT'A₀
    · simpa using hAlA₀ _ (htAl i)
  · intro a ha
    obtain ⟨M, c, hc, rfl⟩ := exists_eq_sum_mul_pow_of_mem_sup_adjoin Al T' ((hA₀eq a).mp ha)
    obtain ⟨C, hC, hCe⟩ := exists_pow_mul_sum_pow_eq_sum_cons (p := p) A₀.toSubring t T' b₀ hT'A₀ M c (fun j => by
      obtain ⟨d, hd, hde⟩ := hb₀ (c j) (hc j)
      exact ⟨d, fun I => hAlA₀ _ (hd I), hde⟩)
    exact ⟨C, hC, hCe⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

def PIndependentConsTranscendental : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (κ : Subfield Ω) (l : IntermediateField κ Ω) (T : Ω), Transcendental l T →
    ∀ (T' : (l ⊔ κ⟮T⟯ : IntermediateField κ Ω)), (l ⊔ κ⟮(T' : Ω)⟯ : IntermediateField κ Ω) = l ⊔ κ⟮T⟯ →
    ∀ (e : ℕ) (t : Fin e → (l ⊔ κ⟮T⟯ : IntermediateField κ Ω)), (∀ i, (t i : Ω) ∈ l) →
      (∀ a : (Fin e → Fin p) → (l ⊔ κ⟮T⟯ : IntermediateField κ Ω), (∀ I, (a I : Ω) ∈ l) →
        ∑ I, (∏ i, t i ^ (I i : ℕ)) * a I ^ p = 0 → ∀ I, a I = 0) →
      PBasisAndFrobeniusFiniteness.IsPIndependent p (Fin.cons T' t : Fin (e + 1) → (l ⊔ κ⟮T⟯ : IntermediateField κ Ω))

namespace TranscendentalAdjoin
variable {p}

open Polynomial in
theorem aeval_mem_sup_adjoin {Ω : Type u} [Field Ω] {κ : Subfield Ω} (l : IntermediateField κ Ω) (T : Ω)
    (T' : (l ⊔ κ⟮T⟯ : IntermediateField κ Ω)) (P : Polynomial l) :
    aeval (T' : Ω) P ∈ (l ⊔ κ⟮T⟯ : IntermediateField κ Ω) := by
  rw [aeval_eq_sum_range]
  refine IntermediateField.sum_mem _ fun j _ => ?_
  rw [Algebra.smul_def]
  exact IntermediateField.mul_mem _ ((le_sup_left : l ≤ l ⊔ κ⟮T⟯) (P.coeff j).2) (pow_mem T'.2 j)

end TranscendentalAdjoin

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.TranscendentalAdjoin Polynomial in
theorem existsPBasisExtendingByParameter_of_consTranscendental {p : ℕ} [Fact p.Prime] (hConsTranscendental : PIndependentConsTranscendental.{u} p) : ExistsPBasisExtendingByParameter.{u} p := by
  classical
  intro Ω _ _ w κ l T hκ hl hT Al T' hAlfg hAll hAlfr hsup
  have : CharP l p := charP_of_injective (algebraMap l Ω) (algebraMap l Ω).injective
  have : CharP (l ⊔ κ⟮T⟯ : IntermediateField κ Ω) p :=
    charP_of_injective (algebraMap (l ⊔ κ⟮T⟯ : IntermediateField κ Ω) Ω) (algebraMap (l ⊔ κ⟮T⟯ : IntermediateField κ Ω) Ω).injective
  have : CharP κ p := charP_of_injective (algebraMap κ Ω) (algebraMap κ Ω).injective
  have : Algebra.EssFiniteType κ l := hl.1
  have hfrl : (frobenius l p).Finite := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.FrobeniusFiniteEssFiniteType.frobenius_finite_of_essFiniteType (p := p) κ l hκ
  obtain ⟨⟨e, t0, ht0⟩, -⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.hasUniquePDegreeOfFrobeniusFinite (p := p) l hfrl
  have hsc : ∀ i, ∃ ti ∈ Al, ∃ ui : Ω, ui ∈ l ∧ ui ≠ 0 ∧ (ti : Ω) = (t0 i : Ω) * ui ^ p := by
    intro i
    obtain ⟨a, ha, b, hb, hab⟩ := hAlfr (t0 i : Ω) (t0 i).2
    by_cases hb0 : (b : Ω) = 0
    · refine ⟨0, Al.zero_mem, 1, l.one_mem, one_ne_zero, ?_⟩
      rw [hab, hb0]; simp
    · refine ⟨a * b ^ (p - 1), Al.mul_mem ha (Al.pow_mem hb _), b, (hAll b hb).1, hb0, ?_⟩
      rw [hab]
      push_cast
      have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le).symm
      conv_rhs => rw [hp1]
      field_simp
      ring
  choose t htAl u hul hu0 htu using hsc
  have hprod : ∀ I : Fin e → Fin p, ∏ i, ((t i : Ω)) ^ (I i : ℕ) =
      (∏ i, (t0 i : Ω) ^ (I i : ℕ)) * (∏ i, u i ^ (I i : ℕ)) ^ p := by
    intro I
    simp_rw [htu]
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => by ring
  have hU0 : ∀ I : Fin e → Fin p, (∏ i, u i ^ (I i : ℕ)) ≠ 0 :=
    fun I => Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hu0 i)
  have hUl : ∀ I : Fin e → Fin p, (∏ i, u i ^ (I i : ℕ)) ∈ l :=
    fun I => prod_mem fun i _ => pow_mem (hul i) _
  have hspan : ∀ f : (l ⊔ κ⟮T⟯ : IntermediateField κ Ω), (f : Ω) ∈ l →
      ∃ a : (Fin e → Fin p) → (l ⊔ κ⟮T⟯ : IntermediateField κ Ω),
        (∀ I, (a I : Ω) ∈ l) ∧ f = ∑ I, (∏ i, t i ^ (I i : ℕ)) * a I ^ p := by
    intro f hf
    obtain ⟨c, hc, -⟩ := ht0 ⟨f, hf⟩
    have hmem : ∀ I, (c I : Ω) / ∏ i, u i ^ (I i : ℕ) ∈ l := fun I => div_mem (c I).2 (hUl I)
    refine ⟨fun I => ⟨(c I : Ω) / ∏ i, u i ^ (I i : ℕ), (le_sup_left : l ≤ l ⊔ κ⟮T⟯) (hmem I)⟩,
      fun I => hmem I, Subtype.ext ?_⟩
    have hcΩ := congrArg (fun z : l => (z : Ω)) hc
    simp only [PBasisAndFrobeniusFiniteness.pMonomial] at hcΩ
    push_cast at hcΩ ⊢
    rw [hcΩ]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hprod I, div_pow]
    field_simp [pow_ne_zero p (hU0 I)]
  refine ⟨e, t, htAl, hspan, ?_⟩
  have hind : ∀ a : (Fin e → Fin p) → (l ⊔ κ⟮T⟯ : IntermediateField κ Ω), (∀ I, (a I : Ω) ∈ l) →
      ∑ I, (∏ i, t i ^ (I i : ℕ)) * a I ^ p = 0 → ∀ I, a I = 0 := by
    intro a hal ha0 I
    have hmem : ∀ I, (a I : Ω) * ∏ i, u i ^ (I i : ℕ) ∈ l := fun I => mul_mem (hal I) (hUl I)
    have h1 : (0 : l) = ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t0 I * (⟨(a I : Ω) * ∏ i, u i ^ (I i : ℕ), hmem I⟩ : l) ^ p := by
      apply Subtype.ext
      have := congrArg (fun z : (l ⊔ κ⟮T⟯ : IntermediateField κ Ω) => (z : Ω)) ha0
      simp only [PBasisAndFrobeniusFiniteness.pMonomial]
      push_cast at this ⊢
      rw [← this]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [hprod I]; ring
    have h2 : (0 : l) = ∑ I, PBasisAndFrobeniusFiniteness.pMonomial p t0 I * (fun _ => (0 : l)) I ^ p := by
      simp [zero_pow (Fact.out : p.Prime).ne_zero]
    have := congrFun ((ht0 0).unique h1 h2) I
    have h3 : (a I : Ω) * ∏ i, u i ^ (I i : ℕ) = 0 := congrArg Subtype.val this
    apply Subtype.ext
    rcases mul_eq_zero.mp h3 with h | h
    · exact h
    · exact absurd h (hU0 I)
  have hPIt := hConsTranscendental Ω κ l T hT T' hsup e t (fun i => (hAll _ (htAl i)).1) hind
  refine Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ResiduePIndependence.isPBasis_of_isPIndependent_of_forall_exists_sum _ hPIt fun f => ?_
  have hfK : (f : Ω) ∈ (l ⊔ κ⟮(T' : Ω)⟯ : IntermediateField κ Ω) := by rw [hsup]; exact f.2
  obtain ⟨R, S, hS, hRS⟩ := exists_eq_aeval_div_aeval_of_mem_adjoin l (T' : Ω) (mem_adjoin_simple_of_mem_sup l (T' : Ω) hfK)
  let G : Polynomial l := R * S ^ (p - 1)
  let Ssub : Subring Ω := (l ⊔ κ⟮T⟯ : IntermediateField κ Ω).toSubalgebra.toSubring
  obtain ⟨C, hC, hCe⟩ := exists_pow_mul_sum_pow_eq_sum_cons (p := p) Ssub (fun i => (t i : Ω)) (T' : Ω) 1 T'.2 (G.natDegree + 1)
    (fun j => ((G.coeff j : l) : Ω)) (fun j => by
      obtain ⟨a, -, ha⟩ := hspan ⟨((G.coeff j : l) : Ω), (le_sup_left : l ≤ l ⊔ κ⟮T⟯) (G.coeff j).2⟩ (G.coeff j).2
      refine ⟨fun I => (a I : Ω), fun I => (a I).2, ?_⟩
      have := congrArg (fun z : (l ⊔ κ⟮T⟯ : IntermediateField κ Ω) => (z : Ω)) ha
      push_cast at this ⊢
      rw [one_pow, one_mul]
      exact this)
  have hG : aeval (T' : Ω) G = ∑ j ∈ Finset.range (G.natDegree + 1), ((G.coeff j : l) : Ω) * (T' : Ω) ^ j := by
    rw [aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def]; rfl
  rw [one_pow, one_mul, ← hG] at hCe
  have hSK := aeval_mem_sup_adjoin l T T' S
  refine ⟨fun J => ⟨C J / aeval (T' : Ω) S, IntermediateField.div_mem _ (hC J) hSK⟩, Subtype.ext ?_⟩
  have hcons : ∀ i, (((Fin.cons T' t : Fin (e + 1) → (l ⊔ κ⟮T⟯ : IntermediateField κ Ω)) i : _) : Ω) =
      (Fin.cons (T' : Ω) (fun i => (t i : Ω)) : Fin (e + 1) → Ω) i := fun i => Fin.cases rfl (fun _ => rfl) i
  simp only [PBasisAndFrobeniusFiniteness.pMonomial]
  push_cast
  simp_rw [hcons]
  have hfe : (f : Ω) = aeval (T' : Ω) G / (aeval (T' : Ω) S) ^ p := by
    have hSp : (aeval (T' : Ω) S) ^ p = (aeval (T' : Ω) S) ^ (p - 1) * aeval (T' : Ω) S := by
      rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le]
    rw [hRS]
    simp only [G, map_mul, map_pow]
    rw [hSp]
    field_simp
  rw [hfe, hCe, Finset.sum_div]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [div_pow, mul_div_assoc]

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
namespace TranscendentalAdjoin

section
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

theorem eq_of_lt_of_dvd_mul_add_sub {r r0 k : ℕ} (hr : r < p) (hr0 : r0 < p) (h1 : r ≤ k * p + r0) (h2 : p ∣ k * p + r0 - r) :
    r = r0 := by
  have hN : p ∣ k * p := ⟨k, by ring⟩
  generalize k * p = N at h1 h2 hN
  rcases lt_trichotomy r r0 with h | h | h
  · exfalso
    have e1 : N + r0 - r = N + (r0 - r) := by omega
    rw [e1] at h2
    have h3 : p ∣ r0 - r := (Nat.dvd_add_right hN).mp h2
    have := Nat.le_of_dvd (by omega) h3
    omega
  · exact h
  · exfalso
    obtain ⟨q, hq⟩ := hN
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · subst h0; simp at hq; omega
      · exact h0
    have e1 : N + r0 - r = p * (q - 1) + (p + r0 - r) := by
      have : p * q = p * (q - 1) + p := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
    rw [e1] at h2
    have h3 : p ∣ p + r0 - r := (Nat.dvd_add_right ⟨q - 1, rfl⟩).mp h2
    have := Nat.le_of_dvd (by omega) h3
    omega

theorem coeff_X_pow_mul_C_mul_pow_char {L : Type*} [Field L] [CharP L p] (m : L) (P : Polynomial L) {r r0 : ℕ} (hr : r < p)
    (hr0 : r0 < p) (k : ℕ) :
    (X ^ r * C m * P ^ p).coeff (k * p + r0) = if r = r0 then m * (P.coeff k) ^ p else 0 := by
  rw [mul_comm (X ^ r) (C m), mul_assoc, coeff_C_mul, coeff_X_pow_mul', ← map_frobenius_expand, coeff_map,
    coeff_expand hp.out.pos]
  by_cases h : r = r0
  · subst h
    have h1 : r ≤ k * p + r := by omega
    have h2 : k * p + r - r = k * p := by omega
    rw [if_pos h1, h2, if_pos ⟨k, by ring⟩, Nat.mul_div_cancel _ hp.out.pos, if_pos rfl, frobenius_def]
  · rw [if_neg h]
    split_ifs with h1 h2
    · exact absurd (eq_of_lt_of_dvd_mul_add_sub hr hr0 h1 h2) h
    · simp [frobenius_def, zero_pow hp.out.ne_zero]
    · simp

set_option maxHeartbeats 600000 in
theorem transcendental_of_sup_adjoin_eq {Ω : Type u} [Field Ω] {κ : Subfield Ω} (l : IntermediateField κ Ω) (T : Ω)
    (hT : Transcendental l T) (T' : (l ⊔ κ⟮T⟯ : IntermediateField κ Ω))
    (hsup : (l ⊔ κ⟮(T' : Ω)⟯ : IntermediateField κ Ω) = l ⊔ κ⟮T⟯) : Transcendental l (T' : Ω) := by
  intro halg
  have hi : IsIntegral l (T' : Ω) := halg.isIntegral
  have hTK : T ∈ (l ⊔ κ⟮(T' : Ω)⟯ : IntermediateField κ Ω) := by
    rw [hsup]
    exact (le_sup_right : κ⟮T⟯ ≤ l ⊔ κ⟮T⟯) (IntermediateField.mem_adjoin_simple_self κ T)
  have hTmem : T ∈ IntermediateField.adjoin l {(T' : Ω)} := mem_adjoin_simple_of_mem_sup l (T' : Ω) hTK
  apply hT
  have hAlg := IntermediateField.isAlgebraic_adjoin_simple hi
  have := hAlg.isAlgebraic (⟨T, hTmem⟩ : IntermediateField.adjoin l {(T' : Ω)})
  exact this.algHom (IntermediateField.val _)

end

end TranscendentalAdjoin

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.TranscendentalAdjoin Polynomial in
theorem pIndependentConsTranscendental (p : ℕ) [hp : Fact p.Prime] : PIndependentConsTranscendental.{u} p := by
  classical
  intro Ω _ _ κ l T hT T' hsup e t htl hind a ha
  have : CharP l p := charP_of_injective (algebraMap l Ω) (algebraMap l Ω).injective
  have hT'tr := transcendental_of_sup_adjoin_eq l T hT T' hsup
  have hcons : ∀ i, (((Fin.cons T' t : Fin (e + 1) → (l ⊔ κ⟮T⟯ : IntermediateField κ Ω)) i : _) : Ω) =
      (Fin.cons (T' : Ω) (fun i => (t i : Ω)) : Fin (e + 1) → Ω) i := fun i => Fin.cases rfl (fun _ => rfl) i
  have haΩ : ∑ J, (∏ i, (Fin.cons (T' : Ω) (fun i => (t i : Ω)) : Fin (e + 1) → Ω) i ^ (J i : ℕ)) *
      (a J : Ω) ^ p = 0 := by
    have := congrArg (fun z : (l ⊔ κ⟮T⟯ : IntermediateField κ Ω) => (z : Ω)) ha
    simp only [PBasisAndFrobeniusFiniteness.pMonomial] at this
    push_cast at this
    simp_rw [hcons] at this
    exact this
  have hrep : ∀ J, ∃ R S : Polynomial l, aeval (T' : Ω) S ≠ 0 ∧ (a J : Ω) = aeval (T' : Ω) R / aeval (T' : Ω) S :=
    fun J => exists_eq_aeval_div_aeval_of_mem_adjoin l (T' : Ω) (mem_adjoin_simple_of_mem_sup l (T' : Ω) (by rw [hsup]; exact (a J).2))
  choose R S hS hRS using hrep
  let P : (Fin (e + 1) → Fin p) → Polynomial l := fun J => R J * ∏ J' ∈ Finset.univ.erase J, S J'
  have hQ : (∏ J, aeval (T' : Ω) (S J)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun J _ => hS J
  have hP : ∀ J, aeval (T' : Ω) (P J) = (a J : Ω) * ∏ J', aeval (T' : Ω) (S J') := by
    intro J
    simp only [P, map_mul, map_prod]
    rw [hRS J, ← Finset.mul_prod_erase _ _ (Finset.mem_univ J)]
    field_simp [hS J]
  let tl : Fin e → l := fun i => ⟨(t i : Ω), htl i⟩
  let mI : (Fin e → Fin p) → l := fun I => ∏ i, tl i ^ (I i : ℕ)
  let H : Polynomial l := ∑ J, X ^ (J 0 : ℕ) * C (mI (Fin.tail J)) * P J ^ p
  have hH : aeval (T' : Ω) H = 0 := by
    have : aeval (T' : Ω) H = (∑ J, (∏ i, (Fin.cons (T' : Ω) (fun i => (t i : Ω)) : Fin (e + 1) → Ω) i ^ (J i : ℕ)) *
        (a J : Ω) ^ p) * (∏ J', aeval (T' : Ω) (S J')) ^ p := by
      simp only [H, map_sum, map_mul, map_pow, aeval_X, aeval_C, hP, Finset.sum_mul]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, mI, tl]
      rw [show (algebraMap l Ω) (∏ i, (⟨(t i : Ω), htl i⟩ : l) ^ ((Fin.tail J i : Fin p) : ℕ)) =
        ∏ i, (t i : Ω) ^ ((J i.succ : Fin p) : ℕ) from by simp [Fin.tail]]
      rw [mul_pow]; ring
    rw [this, haΩ, zero_mul]
  have hH0 : H = 0 := by
    by_contra hne
    exact hT'tr ⟨H, hne, hH⟩
  have hcoef : ∀ (r0 : Fin p) (I : Fin e → Fin p) (k : ℕ), (P (Fin.cons r0 I)).coeff k = 0 := by
    intro r0 I0 k
    have hk : H.coeff (k * p + r0) = ∑ I, mI I * ((P (Fin.cons r0 I)).coeff k) ^ p := by
      simp only [H, finsetSum_coeff]
      rw [← (Fin.consEquiv (fun _ : Fin (e + 1) => Fin p)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ => ?_
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.tail_cons]
      simp_rw [coeff_X_pow_mul_C_mul_pow_char _ _ (Fin.isLt _) r0.isLt k, Fin.val_inj]
      rw [Finset.sum_ite_eq' Finset.univ r0, if_pos (Finset.mem_univ _)]
    rw [hH0, coeff_zero] at hk
    have hzero := hind (fun I => ⟨(((P (Fin.cons r0 I)).coeff k : l) : Ω),
      (le_sup_left : l ≤ l ⊔ κ⟮T⟯) ((P (Fin.cons r0 I)).coeff k).2⟩) (fun I => ((P (Fin.cons r0 I)).coeff k).2) (by
        apply Subtype.ext
        have := congrArg (fun z : l => (z : Ω)) hk.symm
        simp only [mI, tl] at this
        push_cast at this ⊢
        exact this) I0
    have := congrArg Subtype.val hzero
    exact Subtype.ext this
  intro J
  have hPJ : P J = 0 := Polynomial.ext fun k => by
    rw [coeff_zero, ← Fin.cons_self_tail J]
    exact hcoef _ _ k
  have := hP J
  rw [hPJ, map_zero] at this
  apply Subtype.ext
  rcases mul_eq_zero.mp this.symm with h | h
  · exact h
  · exact absurd h hQ

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel


namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

theorem existsPBasisAndDenominatorElement (p : ℕ) [Fact p.Prime] : ExistsPBasisAndDenominatorElement.{u} p :=
  existsPBasisAndDenominatorElement_of_extendingByParameter (existsPBasisExtendingByParameter_of_consTranscendental (pIndependentConsTranscendental p))

theorem existsInitialChart (p : ℕ) [Fact p.Prime] : ExistsInitialChart.{u} p := by
  intro Ω _ _ _ w hc κ l T n hκ hl hlth hn hE Al hAlfg hAll hAlfr b₀ hb₀ hb₀0
  have : CharP κ p := ((algebraMap κ Ω).charP_iff_charP p).mpr inferInstance
  have hEl : Desingularization.MonomialChartUniformization κ (Desingularization.restrict w l) := hE κ hκ l (Desingularization.restrict w l) hl hlth hn
  obtain ⟨C, hCden, hCA, hCmono⟩ := existsChartOverAlgebraWithMonomials p Ω w κ l hκ hl hlth hEl
    (Al.map (l ⊔ κ⟮T⟯ : IntermediateField κ Ω).val) {(b₀ : Ω)} (hAlfg.map _)
    (fun a ha => by
      obtain ⟨g, hg, rfl⟩ := Subalgebra.mem_map.mp ha
      exact hAll g hg)
    (fun f hf => by
      obtain ⟨a, ha, b, hb, hab⟩ := hAlfr f hf
      exact ⟨a, Subalgebra.mem_map.mpr ⟨a, ha, rfl⟩, b, Subalgebra.mem_map.mpr ⟨b, hb, rfl⟩, hab⟩)
    (fun g hg => by
      rw [Finset.mem_singleton] at hg
      subst hg
      exact ⟨(hAll b₀ hb₀).1, fun h => hb₀0 (Subtype.ext h)⟩)
  exact ⟨C, fun g hg => hCA _ (Subalgebra.mem_map.mpr ⟨g, hg, rfl⟩), hCden, hCmono _ (Finset.mem_singleton_self _)⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

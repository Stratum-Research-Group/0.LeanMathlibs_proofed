import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussExtensionLocalUniformization
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ToricResolution.LogChartProperties
import Desingularization.LogResolution.ValuationCharts.PositiveLatticeBasis
import Desingularization.LogResolution.ValuationCharts.PositiveBasisChange
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ToricRefinement
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_spanIn_of_mem {R : Subalgebra k K} {S : Set K} {z : K} (hz : z ∈ S) : z ∈ spanIn R S :=
  Submodule.subset_span hz
theorem add_mem_spanIn {R : Subalgebra k K} {S : Set K} {a b : K} (ha : a ∈ spanIn R S) (hb : b ∈ spanIn R S) :
    a + b ∈ spanIn R S := Submodule.add_mem (Submodule.span R S) ha hb
theorem zero_mem_spanIn {R : Subalgebra k K} {S : Set K} : (0 : K) ∈ spanIn R S := Submodule.zero_mem (Submodule.span R S)
theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {c a : K} (hc : c ∈ R) (ha : a ∈ spanIn R S) :
    c * a ∈ spanIn R S := Submodule.smul_mem (Submodule.span R S) (⟨c, hc⟩ : R) ha
theorem neg_mem_spanIn {R : Subalgebra k K} {S : Set K} {a : K} (ha : a ∈ spanIn R S) : -a ∈ spanIn R S :=
  Submodule.neg_mem (Submodule.span R S) ha
theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) : spanIn R S ⊆ R := by
  intro z hz
  change z ∈ Submodule.span R S at hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul a x _ hx => exact R.mul_mem a.2 hx
theorem spanIn_mono {R R' : Subalgebra k K} {S T : Set K} (hR : R ≤ R') (hST : S ⊆ spanIn R' T) :
    spanIn R S ⊆ spanIn R' T := by
  intro z hz
  change z ∈ Submodule.span R S at hz
  induction hz using Submodule.span_induction with
  | mem x hx => exact hST hx
  | zero => exact zero_mem_spanIn
  | add x y _ _ hx hy => exact add_mem_spanIn hx hy
  | smul a x _ hx => exact mul_mem_spanIn (hR a.2) hx

theorem exists_valuation_eq_toFun (η : SeminormPoint k K) (hR : η.R = ⊤) :
    ∃ w : Valuation K ℝ≥0, ∀ f, (w f : ℝ) = η.v f := by
  have hmem : ∀ x, x ∈ η.R := fun x => hR ▸ Algebra.mem_top
  refine ⟨{ toFun := fun f => (η.v f).toNNReal
            map_zero' := ?_, map_one' := ?_, map_mul' := ?_, map_add_le_max' := ?_ },
    fun f => Real.coe_toNNReal _ (η.nonneg f)⟩
  · show (η.v 0).toNNReal = 0
    rw [(η.supp 0 (hmem 0)).2 (fun h => h.2.1 rfl)]; simp
  · show (η.v 1).toNNReal = 1
    rw [η.one]; simp
  · intro x y
    show (η.v (x * y)).toNNReal = (η.v x).toNNReal * (η.v y).toNNReal
    rw [η.mul x (hmem x) y (hmem y), Real.toNNReal_mul (η.nonneg x)]
  · intro x y
    show (η.v (x + y)).toNNReal ≤ max (η.v x).toNNReal (η.v y).toNNReal
    exact (Real.toNNReal_le_toNNReal (η.add x (hmem x) y (hmem y))).trans
      (Monotone.map_max (fun _ _ h => Real.toNNReal_le_toNNReal h)).le

noncomputable def laurentMonomial {n : ℕ} (u : Fin n → K) (a : Fin n → ℤ) : K := ∏ i, u i ^ a i

theorem laurentMonomial_add {n : ℕ} {u : Fin n → K} (hu : ∀ i, u i ≠ 0) (a b : Fin n → ℤ) : laurentMonomial u (a + b) = laurentMonomial u a * laurentMonomial u b := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add₀ (hu _), Finset.prod_mul_distrib]
theorem laurentMonomial_zero {n : ℕ} (u : Fin n → K) : laurentMonomial u 0 = 1 := by simp [laurentMonomial]
theorem laurentMonomial_ne_zero {n : ℕ} {u : Fin n → K} (hu : ∀ i, u i ≠ 0) (a : Fin n → ℤ) : laurentMonomial u a ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hu i)
theorem laurentMonomial_mem {n : ℕ} {u : Fin n → K} {R : Subalgebra k K} (hu : ∀ i, u i ∈ R) {a : Fin n → ℤ} (ha : ∀ i, 0 ≤ a i) :
    laurentMonomial u a ∈ R := by
  refine R.prod_mem fun i _ => ?_
  rw [← Int.toNat_of_nonneg (ha i), zpow_natCast]; exact R.pow_mem (hu i) _
theorem laurentMonomial_single {n : ℕ} (u : Fin n → K) (i : Fin n) : laurentMonomial u (Pi.single i 1) = u i := by
  unfold laurentMonomial
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
  simp
theorem valuation_laurentMonomial (w : Valuation K ℝ≥0) {n : ℕ} (u : Fin n → K) (a : Fin n → ℤ) : w (laurentMonomial u a) = ∏ i, w (u i) ^ a i := by
  simp [laurentMonomial, map_prod, map_zpow₀]
theorem prod_eq_laurentMonomial_one {n : ℕ} (u : Fin n → K) : ∏ i, u i = laurentMonomial u (fun _ => 1) := by simp [laurentMonomial]

theorem laurentMonomial_mem_spanIn {n : ℕ} {u : Fin n → K} {R : Subalgebra k K} (hu0 : ∀ i, u i ≠ 0) (hu : ∀ i, u i ∈ R)
    {a : Fin n → ℤ} (ha : ∀ i, 0 ≤ a i) {j : Fin n} (hj : 0 < a j) : laurentMonomial u a ∈ spanIn R (Set.range u) := by
  have h : laurentMonomial u a = laurentMonomial u (a - Pi.single j 1) * u j := by
    rw [← laurentMonomial_single u j, ← laurentMonomial_add hu0, sub_add_cancel]
  rw [h]
  refine mul_mem_spanIn (laurentMonomial_mem hu fun i => ?_) (mem_spanIn_of_mem ⟨j, rfl⟩)
  by_cases hi : i = j
  · subst hi; simp; omega
  · simp [Pi.single_apply, hi]; exact ha i
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_nonUnitsIn_iff {η : SeminormPoint k K} {R : Subalgebra k K} (hc : η.HasCenterOn R) {f : K} :
    f ∈ nonUnitsIn R ↔ f ∈ R ∧ η.v f < 1 := by
  constructor
  · rintro ⟨hf, hu⟩; exact ⟨hf, (hc.2 f hf).2.2 hu⟩
  · rintro ⟨hf, h⟩; exact ⟨hf, (hc.2 f hf).2.1 h⟩
theorem isUnitIn_iff_toFun_eq_one {η : SeminormPoint k K} {R : Subalgebra k K} (hc : η.HasCenterOn R) {f : K} (hf : f ∈ R) :
    IsUnitIn R f ↔ η.v f = 1 := by
  have h1 := (hc.2 f hf).1
  have h2 := (hc.2 f hf).2
  constructor
  · intro hu; by_contra hne; exact (h2.1 (lt_of_le_of_ne h1 hne)) hu
  · intro he; by_contra hu; have := h2.2 hu; linarith

theorem toFun_add_lt_one {η : SeminormPoint k K} (w : Valuation K ℝ≥0) (hw : ∀ f, (w f : ℝ) = η.v f) {a b : K}
    (ha : η.v a < 1) (hb : η.v b < 1) : η.v (a + b) < 1 := by
  rw [← hw] at ha hb ⊢
  exact lt_of_le_of_lt (by exact_mod_cast w.map_add a b) (max_lt ha hb)
theorem toFun_sub_lt_one {η : SeminormPoint k K} (w : Valuation K ℝ≥0) (hw : ∀ f, (w f : ℝ) = η.v f) {a b : K}
    (ha : η.v a < 1) (hb : η.v b < 1) : η.v (a - b) < 1 := by
  rw [← hw] at ha hb ⊢
  exact lt_of_le_of_lt (by exact_mod_cast w.map_sub a b) (max_lt ha hb)

theorem toFun_lt_one_of_mem_spanIn {η : SeminormPoint k K} (w : Valuation K ℝ≥0) (hw : ∀ f, (w f : ℝ) = η.v f) {R : Subalgebra k K}
    (hc : η.HasCenterOn R) {S : Set K} (hS : ∀ z ∈ S, z ∈ R ∧ η.v z < 1) {f : K} (hf : f ∈ spanIn R S) : η.v f < 1 := by
  change f ∈ Submodule.span R S at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact (hS x hx).2
  | zero => rw [← hw, map_zero]; norm_num
  | add x y _ _ hx hy => exact toFun_add_lt_one w hw hx hy
  | smul a x _ hx =>
    change η.v ((a : K) * x) < 1
    rw [← hw] at hx ⊢
    rw [map_mul]; push_cast
    have ha : (w a : ℝ) ≤ 1 := by rw [hw]; exact (hc.2 a a.2).1
    exact mul_lt_one_of_nonneg_of_lt_one_right ha (NNReal.coe_nonneg _) hx

variable {η : SeminormPoint k K} (w : Valuation K ℝ≥0) (hw : ∀ f, (w f : ℝ) = η.v f) (C : LogRegularLocalRing η) {R' : Subalgebra k K}
  {n : ℕ} (x' : Fin n → K)

include hw in
theorem nonUnitsIn_eq_spanIn_logCoord_freeCoord (hcen : η.HasCenterOn R') (hCR : C.R ≤ R') (hx'R : ∀ j, x' j ∈ R') (hx'1 : ∀ j, η.v (x' j) < 1)
    (hxsp : ∀ i, C.x i ∈ spanIn R' (Set.range x'))
    (hres : ∀ f ∈ R', ∃ c0 ∈ C.R, f - c0 ∈ spanIn R' (Set.range x' ∪ Set.range C.y)) :
    nonUnitsIn R' = spanIn R' (Set.range x' ∪ Set.range C.y) := by
  have hyR : ∀ j, C.y j ∈ C.R ∧ η.v (C.y j) < 1 := fun j => by
    have : C.y j ∈ nonUnitsIn C.R := by rw [C.maxl]; exact mem_spanIn_of_mem (Or.inr ⟨j, rfl⟩)
    exact (mem_nonUnitsIn_iff C.cen).1 this
  have hgen : ∀ z ∈ Set.range x' ∪ Set.range C.y, z ∈ R' ∧ η.v z < 1 := by
    rintro z (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨hx'R j, hx'1 j⟩
    · exact ⟨hCR (hyR j).1, (hyR j).2⟩
  have hsub : nonUnitsIn C.R ⊆ spanIn R' (Set.range x' ∪ Set.range C.y) := by
    rw [C.maxl]
    refine spanIn_mono hCR ?_
    rintro z (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact spanIn_mono le_rfl (fun z hz => mem_spanIn_of_mem (Or.inl hz)) (hxsp i)
    · exact mem_spanIn_of_mem (Or.inr ⟨j, rfl⟩)
  ext f; constructor
  · intro hf
    obtain ⟨hfR, hf1⟩ := (mem_nonUnitsIn_iff hcen).1 hf
    obtain ⟨c0, hc0, hd⟩ := hres f hfR
    have hd1 := toFun_lt_one_of_mem_spanIn w hw hcen hgen hd
    have hc01 : η.v c0 < 1 := by
      have e : c0 = f - (f - c0) := by ring
      rw [e]; exact toFun_sub_lt_one w hw hf1 hd1
    have := hsub ((mem_nonUnitsIn_iff C.cen).2 ⟨hc0, hc01⟩)
    have e : f = (f - c0) + c0 := by ring
    rw [e]; exact add_mem_spanIn hd this
  · intro hf
    exact (mem_nonUnitsIn_iff hcen).2 ⟨spanIn_subset (fun z hz => (hgen z hz).1) hf, toFun_lt_one_of_mem_spanIn w hw hcen hgen hf⟩

include hw in
theorem isResiduePBasisLift_residueBasis (hcen : η.HasCenterOn R') (hCR : C.R ≤ R') (hx'R : ∀ j, x' j ∈ R') (hx'1 : ∀ j, η.v (x' j) < 1)
    (hres : ∀ f ∈ R', ∃ c0 ∈ C.R, f - c0 ∈ spanIn R' (Set.range x' ∪ Set.range C.y)) :
    IsResiduePBasisLift R' C.W := by
  obtain ⟨hW, hex, huniq⟩ := C.res
  have hyR : ∀ j, C.y j ∈ C.R ∧ η.v (C.y j) < 1 := fun j => by
    have : C.y j ∈ nonUnitsIn C.R := by rw [C.maxl]; exact mem_spanIn_of_mem (Or.inr ⟨j, rfl⟩)
    exact (mem_nonUnitsIn_iff C.cen).1 this
  have hgen : ∀ z ∈ Set.range x' ∪ Set.range C.y, z ∈ R' ∧ η.v z < 1 := by
    rintro z (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨hx'R j, hx'1 j⟩
    · exact ⟨hCR (hyR j).1, (hyR j).2⟩
  have hlt : ∀ {f}, f ∈ spanIn R' (Set.range x' ∪ Set.range C.y) → η.v f < 1 :=
    fun hf => toFun_lt_one_of_mem_spanIn w hw hcen hgen hf
  have hp : ringExpChar K ≠ 0 := by have := C.dim.1; omega
  refine ⟨fun i => hCR (hW i), fun f hf => ?_, fun c hc hs β => ?_⟩
  · obtain ⟨c0, hc0, hd⟩ := hres f hf
    obtain ⟨c, hcR, hcs⟩ := hex c0 hc0
    refine ⟨c, fun β => hCR (hcR β), (mem_nonUnitsIn_iff hcen).2 ⟨?_, ?_⟩⟩
    · exact R'.sub_mem hf (R'.sum_mem fun β _ => R'.mul_mem (R'.prod_mem fun i _ => R'.pow_mem (hCR (hW i)) _)
        (R'.pow_mem (hCR (hcR β)) _))
    · have e : f - ∑ β, (∏ i, C.W i ^ (β i : ℕ)) * c β ^ ringExpChar K =
          (f - c0) + (c0 - ∑ β, (∏ i, C.W i ^ (β i : ℕ)) * c β ^ ringExpChar K) := by ring
      rw [e]; exact toFun_add_lt_one w hw (hlt hd) ((mem_nonUnitsIn_iff C.cen).1 hcs).2
  · choose e he hde using fun β => hres (c β) (hc β)
    have hsum : (∑ β, (∏ i, C.W i ^ (β i : ℕ)) * e β ^ ringExpChar K) ∈ nonUnitsIn C.R := by
      refine (mem_nonUnitsIn_iff C.cen).2 ⟨C.R.sum_mem fun β _ => C.R.mul_mem (C.R.prod_mem fun i _ => C.R.pow_mem (hW i) _)
        (C.R.pow_mem (he β) _), ?_⟩
      have hs1 := ((mem_nonUnitsIn_iff hcen).1 hs).2
      have e2 : (∑ β, (∏ i, C.W i ^ (β i : ℕ)) * e β ^ ringExpChar K) =
          (∑ β, (∏ i, C.W i ^ (β i : ℕ)) * c β ^ ringExpChar K) -
            ∑ β, (∏ i, C.W i ^ (β i : ℕ)) * (c β - e β) ^ ringExpChar K := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun β _ => ?_
        rw [sub_pow_expChar]; ring
      rw [e2]
      refine toFun_sub_lt_one w hw hs1 ?_
      rw [← hw]
      have : w (∑ β, (∏ i, C.W i ^ (β i : ℕ)) * (c β - e β) ^ ringExpChar K) < 1 := by
        apply Valuation.map_sum_lt w one_ne_zero
        intro β _
        rw [map_mul, map_pow]
        have hW1 : w (∏ i, C.W i ^ (β i : ℕ)) ≤ 1 := by
          have := (C.cen.2 (∏ i, C.W i ^ (β i : ℕ)) (C.R.prod_mem fun i _ => C.R.pow_mem (hW i) _)).1
          rw [← hw] at this; exact_mod_cast this
        have hd1 : w (c β - e β) < 1 := by
          have := hlt (hde β); rw [← hw] at this; exact_mod_cast this
        calc _ ≤ 1 * w (c β - e β) ^ ringExpChar K := by gcongr
          _ < 1 := by rw [one_mul]; exact pow_lt_one₀ (by positivity) hd1 hp
      exact_mod_cast this
    have heβ := huniq e he hsum β
    refine (mem_nonUnitsIn_iff hcen).2 ⟨hc β, ?_⟩
    have e3 : c β = e β + (c β - e β) := by ring
    rw [e3]; exact toFun_add_lt_one w hw ((mem_nonUnitsIn_iff C.cen).1 heβ).2 (hlt (hde β))

noncomputable def refinedChart (R' : Subalgebra k K) (x' : Fin C.r → K) (hpt : IsPoint R') (hcen : η.HasCenterOn R')
    (hx0 : ∀ j, x' j ≠ 0) (hm : nonUnitsIn R' = spanIn R' (Set.range x' ∪ Set.range C.y)) (hres : IsResiduePBasisLift R' C.W) :
    LogRegularLocalRing η :=
  { r := C.r, c := C.c, d := C.d, R := R', x := x', y := C.y, W := C.W, pt := hpt, cen := hcen, x_ne := hx0,
    maxl := hm, res := hres, dim := C.dim }
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}
theorem hasCoeffsIn_mul {σ : Type} (R : Subalgebra k K) {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact R.sum_mem (fun p _ => R.mul_mem (hF _) (hG _))

theorem hasCoeffsIn_of_mul_eq_one {σ : Type} (R : Subalgebra k K) {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hu : (constantCoeff F)⁻¹ ∈ R) (hFG : F * G = 1) : HasCoeffsIn (R : Set K) G := by
  classical
  have hF0 : constantCoeff F ≠ 0 := by
    intro h0; have := congrArg constantCoeff hFG; simp [h0] at this
  have key : ∀ n : ℕ, ∀ d : σ →₀ ℕ, d.degree = n → coeff d G ∈ R := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro d hd
    have hcd := congrArg (coeff d) hFG
    rw [coeff_mul, coeff_one] at hcd
    rw [← Finset.add_sum_erase _ _ (by simp : ((0 : σ →₀ ℕ), d) ∈ Finset.HasAntidiagonal.antidiagonal d)] at hcd
    simp only [coeff_zero_eq_constantCoeff_apply] at hcd
    have hrest : (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal d).erase ((0 : σ →₀ ℕ), d), coeff p.1 F * coeff p.2 G) ∈ R := by
      refine R.sum_mem (fun p hp => R.mul_mem (hF _) ?_)
      rw [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hp
      obtain ⟨hp2, hp1⟩ := hp
      have h1 : p.1 ≠ 0 := by
        intro h; apply hp2; ext1
        · exact h
        · simp [← hp1, h]
      refine ih p.2.degree ?_ p.2 rfl
      rw [← hd, ← hp1, map_add]
      have : p.1.degree ≠ 0 := fun h => h1 ((Finsupp.degree_eq_zero_iff _).1 h)
      omega
    have : coeff d G = (constantCoeff F)⁻¹ * ((if d = 0 then 1 else 0) -
        ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal d).erase ((0 : σ →₀ ℕ), d), coeff p.1 F * coeff p.2 G) := by
      rw [← hcd]; field_simp; ring
    rw [this]
    refine R.mul_mem hu (R.sub_mem ?_ hrest)
    split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  intro d
  exact key _ d rfl

theorem hasCoeffsIn_mono {σ : Type} {R R' : Subalgebra k K} (h : R ≤ R') {F : MvPowerSeries σ K}
    (hF : HasCoeffsIn (R : Set K) F) : HasCoeffsIn (R' : Set K) F := fun d => h (hF d)

theorem isUnitMultiple_one (R : Subalgebra k K) (τ : PowerSeriesHom k K σ) : IsUnitMultiple (R : Set K) τ 1 :=
  ⟨1, fun d => by
    classical
    rw [coeff_one]; split_ifs
    · exact R.one_mem
    · exact R.zero_mem, by simp, by simp⟩

theorem isUnitMultiple_mul (R : Subalgebra k K) (τ : PowerSeriesHom k K σ) {m m' : K} (h : IsUnitMultiple (R : Set K) τ m)
    (h' : IsUnitMultiple (R : Set K) τ m') : IsUnitMultiple (R : Set K) τ (m * m') := by
  obtain ⟨u, hu, hu1, he⟩ := h
  obtain ⟨u', hu', hu1', he'⟩ := h'
  refine ⟨u * u', hasCoeffsIn_mul R hu hu', by rw [map_mul, hu1, hu1', one_mul], ?_⟩
  rw [map_mul, he, he', map_mul]; ring

theorem isUnitMultiple_inv (R : Subalgebra k K) (τ : PowerSeriesHom k K σ) {m : K} (hm : m ≠ 0)
    (h : IsUnitMultiple (R : Set K) τ m) : IsUnitMultiple (R : Set K) τ m⁻¹ := by
  obtain ⟨u, hu, hu1, he⟩ := h
  have hG : u * (τ m⁻¹ * C m) = 1 := by
    calc u * (τ m⁻¹ * C m) = (C m * u) * τ m⁻¹ := by ring
      _ = 1 := by rw [← he, ← map_mul, mul_inv_cancel₀ hm, map_one]
  refine ⟨τ m⁻¹ * C m, hasCoeffsIn_of_mul_eq_one R hu (by rw [hu1, inv_one]; exact R.one_mem) hG, ?_, ?_⟩
  · have := congrArg constantCoeff hG
    rw [map_mul, hu1, one_mul, map_one] at this
    exact this
  · rw [← mul_assoc, mul_comm (C m⁻¹), mul_assoc, ← map_mul, inv_mul_cancel₀ hm, map_one, mul_one]

theorem isUnitMultiple_pow (R : Subalgebra k K) (τ : PowerSeriesHom k K σ) {m : K} (h : IsUnitMultiple (R : Set K) τ m) (n : ℕ) :
    IsUnitMultiple (R : Set K) τ (m ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isUnitMultiple_one R τ
  | succ n ih => rw [pow_succ]; exact isUnitMultiple_mul R τ ih h

theorem isUnitMultiple_zpow (R : Subalgebra k K) (τ : PowerSeriesHom k K σ) {m : K} (hm : m ≠ 0) (h : IsUnitMultiple (R : Set K) τ m)
    (n : ℤ) : IsUnitMultiple (R : Set K) τ (m ^ n) := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact isUnitMultiple_pow R τ h n
  | negSucc n => rw [zpow_negSucc]; exact isUnitMultiple_inv R τ (pow_ne_zero _ hm) (isUnitMultiple_pow R τ h _)

theorem isUnitMultiple_prod (R : Subalgebra k K) (τ : PowerSeriesHom k K σ) {ι : Type*} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, IsUnitMultiple (R : Set K) τ (f i)) : IsUnitMultiple (R : Set K) τ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isUnitMultiple_one R τ
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact isUnitMultiple_mul R τ (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem isUnitMultiple_mono {R R' : Subalgebra k K} (hR : R ≤ R') {τ : PowerSeriesHom k K σ} {m : K}
    (h : IsUnitMultiple (R : Set K) τ m) : IsUnitMultiple (R' : Set K) τ m := by
  obtain ⟨u, hu, hu1, he⟩ := h
  exact ⟨u, hasCoeffsIn_mono hR hu, hu1, he⟩

theorem hasCoeffsIn_inv_of_isConstantCoeffSection (R : Subalgebra k K) (τ : PowerSeriesHom k K σ) (hM : IsConstantCoeffSection τ) {h : K} (h0 : h ≠ 0)
    (hi : h⁻¹ ∈ R) (hc : HasCoeffsIn (R : Set K) (τ h)) : HasCoeffsIn (R : Set K) (τ h⁻¹) := by
  refine hasCoeffsIn_of_mul_eq_one R hc (by rw [hM h]; exact hi) ?_
  rw [← map_mul, mul_inv_cancel₀ h0, map_one]

def coeffsInSubalgebra (B : Subalgebra k K) (τ : PowerSeriesHom k K σ) (hk : ∀ c : k, HasCoeffsIn (B : Set K) (τ (algebraMap k K c))) : Subalgebra k K where
  carrier := {f | HasCoeffsIn (B : Set K) (τ f)}
  mul_mem' {a b} ha hb := by
    change HasCoeffsIn (B : Set K) (τ (a * b)); rw [map_mul]; exact hasCoeffsIn_mul B ha hb
  add_mem' {a b} ha hb := by
    change HasCoeffsIn (B : Set K) (τ (a + b)); rw [map_add]; intro d; rw [map_add]; exact B.add_mem (ha d) (hb d)
  algebraMap_mem' c := hk c

theorem preserves_and_isUnitMultiple_of_monomial_localization (τ : PowerSeriesHom k K σ) (hM : IsConstantCoeffSection τ) (R R' : Subalgebra k K) {ι : Type*} [Fintype ι] {r' : ℕ} (x : ι → K)
    (hx0 : ∀ i, x i ≠ 0) (hK : Preserves τ (R : Set K)) (hS : ∀ i, IsUnitMultiple (R : Set K) τ (x i))
    (x' : Fin r' → K) (a : Fin r' → ι → ℤ) (hx' : ∀ i, x' i = ∏ j, x j ^ a i j)
    (hle : R ⊔ Algebra.adjoin k (Set.range x') ≤ R')
    (hloc : ∀ f ∈ R', ∃ g ∈ R ⊔ Algebra.adjoin k (Set.range x'), ∃ h ∈ R ⊔ Algebra.adjoin k (Set.range x'),
      h ≠ 0 ∧ h⁻¹ ∈ R' ∧ f = g / h) :
    Preserves τ (R' : Set K) ∧ ∀ i, IsUnitMultiple (R' : Set K) τ (x' i) := by
  have hSx : ∀ i, IsUnitMultiple (R : Set K) τ (x' i) := fun i => by
    rw [hx' i]; exact isUnitMultiple_prod R τ _ _ fun j _ => isUnitMultiple_zpow R τ (hx0 j) (hS j) _
  set B := R ⊔ Algebra.adjoin k (Set.range x') with hBdef
  have hB : B ≤ coeffsInSubalgebra B τ (fun c => hasCoeffsIn_mono le_sup_left (hK _ (R.algebraMap_mem c))) := by
    refine sup_le (fun f hf => hasCoeffsIn_mono le_sup_left (hK f hf)) (Algebra.adjoin_le ?_)
    rintro _ ⟨i, rfl⟩
    obtain ⟨u, hu, -, he⟩ := hSx i
    change HasCoeffsIn (B : Set K) (τ (x' i))
    intro d; rw [he, coeff_C_mul]
    exact B.mul_mem (le_sup_right (a := R) (Algebra.subset_adjoin ⟨i, rfl⟩)) (le_sup_left (b := Algebra.adjoin k (Set.range x')) (hu d))
  refine ⟨fun f hf => ?_, fun i => isUnitMultiple_mono (le_sup_left.trans hle) (hSx i)⟩
  obtain ⟨g, hg, h, hh, h0, hi, rfl⟩ := hloc f hf
  rw [div_eq_mul_inv, map_mul]
  exact hasCoeffsIn_mul R' (hasCoeffsIn_mono hle (hB hg)) (hasCoeffsIn_inv_of_isConstantCoeffSection R' τ hM h0 hi (hasCoeffsIn_mono hle (hB hh)))

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_mono {R R' : Subalgebra k K} (h : R ≤ R') {f : K} (hf : IsUnitIn R f) : IsUnitIn R' f :=
  ⟨h hf.1, hf.2.1, h hf.2.2⟩
theorem isUnitIn_mul {R : Subalgebra k K} {f g : K} (hf : IsUnitIn R f) (hg : IsUnitIn R g) : IsUnitIn R (f * g) :=
  ⟨R.mul_mem hf.1 hg.1, mul_ne_zero hf.2.1 hg.2.1, by rw [mul_inv]; exact R.mul_mem hf.2.2 hg.2.2⟩

def congrModSpan (C0 R' : Subalgebra k K) (T : Set K) (hle : C0 ≤ R') : Subalgebra k K where
  carrier := {f | f ∈ R' ∧ ∃ c0 ∈ C0, f - c0 ∈ spanIn R' T}
  mul_mem' {a b} ha hb := by
    obtain ⟨haR, c, hc, hac⟩ := ha
    obtain ⟨hbR, d, hd, hbd⟩ := hb
    refine ⟨R'.mul_mem haR hbR, c * d, C0.mul_mem hc hd, ?_⟩
    have e : a * b - c * d = a * (b - d) + d * (a - c) := by ring
    rw [e]; exact add_mem_spanIn (mul_mem_spanIn haR hbd) (mul_mem_spanIn (hle hd) hac)
  add_mem' {a b} ha hb := by
    obtain ⟨haR, c, hc, hac⟩ := ha
    obtain ⟨hbR, d, hd, hbd⟩ := hb
    refine ⟨R'.add_mem haR hbR, c + d, C0.add_mem hc hd, ?_⟩
    have e : a + b - (c + d) = (a - c) + (b - d) := by ring
    rw [e]; exact add_mem_spanIn hac hbd
  algebraMap_mem' c := ⟨R'.algebraMap_mem c, algebraMap k K c, C0.algebraMap_mem c, by rw [sub_self]; exact zero_mem_spanIn⟩

def saturationByPowers (C0 : Subalgebra k K) (P : K) (hP : P ∈ C0) : Subalgebra k K where
  carrier := {g | ∃ N : ℕ, g * P ^ N ∈ C0}
  mul_mem' {a b} ha hb := by
    obtain ⟨N, hN⟩ := ha
    obtain ⟨M, hM⟩ := hb
    exact ⟨N + M, by rw [pow_add]; convert C0.mul_mem hN hM using 1; ring⟩
  add_mem' {a b} ha hb := by
    obtain ⟨N, hN⟩ := ha
    obtain ⟨M, hM⟩ := hb
    refine ⟨N + M, ?_⟩
    have e : (a + b) * P ^ (N + M) = (a * P ^ N) * P ^ M + (b * P ^ M) * P ^ N := by ring
    rw [e]; exact C0.add_mem (C0.mul_mem hN (C0.pow_mem hP _)) (C0.mul_mem hM (C0.pow_mem hP _))
  algebraMap_mem' c := ⟨0, by rw [pow_zero, mul_one]; exact C0.algebraMap_mem c⟩

noncomputable def integerSubalgebra (w : Valuation K ℝ≥0) (hk : ∀ c : k, w (algebraMap k K c) ≤ 1) : Subalgebra k K :=
  { w.integer with algebraMap_mem' := hk }

theorem prod_toFun_zpow_eq_valuation_laurentMonomial {η : SeminormPoint k K} (w : Valuation K ℝ≥0) (hw : ∀ f, (w f : ℝ) = η.v f) {n : ℕ} (u : Fin n → K)
    (a : Fin n → ℤ) : ∏ i, η.v (u i) ^ a i = (w (laurentMonomial u a) : ℝ) := by
  rw [valuation_laurentMonomial]; push_cast; simp only [hw]

theorem forall_sub_mem_spanIn_of_localizationAt {η : SeminormPoint k K} (w : Valuation K ℝ≥0) (hw : ∀ f, (w f : ℝ) = η.v f) (C : LogRegularLocalRing η)
    {R' A' : Subalgebra k K} {p : Ideal A'} (hR' : R' = localizationAt A' p) (hcen : η.HasCenterOn R') (hCR : C.R ≤ R')
    {T : Set K} (hT : ∀ z ∈ T, z ∈ R' ∧ η.v z < 1) (hA : ∀ f ∈ A', ∃ c0 ∈ C.R, f - c0 ∈ spanIn R' T) :
    ∀ f ∈ R', ∃ c0 ∈ C.R, f - c0 ∈ spanIn R' T := by
  have hAR : ∀ f ∈ A', f ∈ R' := fun f hf => by rw [hR']; exact Algebra.subset_adjoin (Or.inl hf)
  have key : localizationAt A' p ≤ congrModSpan C.R R' T hCR := by
    refine Algebra.adjoin_le ?_
    rintro f (hf | ⟨b, hb, rfl⟩)
    · exact ⟨hAR f hf, hA f hf⟩
    · have hbR : (b : K) ∈ R' := hAR b b.2
      have hinv : (b : K)⁻¹ ∈ R' := by rw [hR']; exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
      have hb0 : (b : K) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact p.zero_mem)
      have hb1 : η.v b = 1 := (isUnitIn_iff_toFun_eq_one hcen hbR).1 ⟨hbR, hb0, hinv⟩
      obtain ⟨c0, hc0, hd⟩ := hA b b.2
      have hd1 := toFun_lt_one_of_mem_spanIn w hw hcen hT hd
      have hc01 : η.v c0 = 1 := by
        rcases lt_or_eq_of_le (C.cen.2 c0 hc0).1 with h | h
        · have e : (b : K) = (b - c0) + c0 := by ring
          have := toFun_add_lt_one w hw hd1 h
          rw [← e, hb1] at this; exact absurd this (lt_irrefl 1)
        · exact h
      have hcU := (isUnitIn_iff_toFun_eq_one C.cen hc0).2 hc01
      refine ⟨hinv, c0⁻¹, hcU.2.2, ?_⟩
      have e : (b : K)⁻¹ - c0⁻¹ = ((b : K)⁻¹ * c0⁻¹) * (-((b : K) - c0)) := by
        field_simp [hb0, hcU.2.1]; ring
      rw [e]; exact mul_mem_spanIn (R'.mul_mem hinv (hCR hcU.2.2)) (neg_mem_spanIn hd)
  intro f hf
  rw [hR'] at hf
  exact (key hf).2
end

section
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem toricRefinement : ToricRefinement k := by
  classical
  intro K _ _ η C Ψ hv hC hΨ
  obtain ⟨w, hw⟩ := exists_valuation_eq_toFun η hv
  have hRS := Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.regularChartLogCoord k
  have hGC := Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.logChartOnBasicOpen k
  have hCS := Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution.FoundationalProperties.logChartSaturatedBaseChange k
  have hxN : ∀ i, C.x i ∈ nonUnitsIn C.R := (hRS.mon C).1
  have hxR : ∀ i, C.x i ∈ C.R := fun i => (hxN i).1
  have hx1 : ∀ i, η.v (C.x i) < 1 := fun i => ((mem_nonUnitsIn_iff C.cen).1 (hxN i)).2
  have hx0 := C.x_ne
  have hvm : ∀ {n : ℕ} (u : Fin n → K) (a : Fin n → ℤ), ∏ i, η.v (u i) ^ a i = (w (laurentMonomial u a) : ℝ) :=
    fun u a => prod_toFun_zpow_eq_valuation_laurentMonomial w hw u a
  choose a ha using hΨ
  let S0 : Finset (Fin C.r → ℤ) := (Ψ.attach.image fun ψ => a ψ.1 ψ.2) ∪ Finset.univ.image (fun i => Pi.single i 1)
  let S := S0.filter (fun c => w (laurentMonomial C.x c) < 1)
  have hP : Desingularization.LogResolution.LocalUniformizationCharts.ExistsMonomialBasis K w := Desingularization.LogResolution.LocalUniformizationCharts.existsMonomialBasis_of_existsPositiveLatticeBasis (Desingularization.LogResolution.LocalUniformizationCharts.existsPositiveLatticeBasis_of_perronPositiveBasis Desingularization.LogResolution.LocalUniformizationCharts.perronPositiveBasis)
  obtain ⟨r'', c'', b, hrc, -, hlt, hker, hpos, -, hmon⟩ :=
    hP (Fin C.r) C.x hx0 S (fun c hc => (Finset.mem_filter.1 hc).2)
  have hc0 : c'' = 0 := by
    by_contra hne
    obtain ⟨l⟩ : Nonempty (Fin c'') := ⟨⟨0, Nat.pos_of_ne_zero hne⟩⟩
    apply b.ne_zero (.inr l)
    apply hC.1
    rw [hvm]; exact_mod_cast hker l
  subst hc0
  have hr : r'' = C.r := by simpa using hrc
  subst hr
  set co : (Fin C.r → ℤ) → Fin C.r → ℤ := fun c j => b.repr c (.inl j) with hco
  set x' : Fin C.r → K := fun j => laurentMonomial C.x (b (.inl j)) with hx'def
  have hx'0 : ∀ j, x' j ≠ 0 := fun j => laurentMonomial_ne_zero hx0 _
  have hx'1 : ∀ j, η.v (x' j) < 1 := fun j => by rw [← hw]; exact_mod_cast hlt j
  have rep : ∀ c, laurentMonomial C.x c = laurentMonomial x' (co c) := by
    intro c
    have := hmon c
    simp only [Desingularization.LogResolution.LocalMonomialization.laurentMonomial, Fintype.prod_sum_type, Fin.prod_univ_zero, mul_one] at this
    exact this
  have co_add : ∀ c c', co (c + c') = co c + co c' := fun c c' => by
    ext j; simp [hco, map_add]
  have co_B : ∀ j j', co (b (.inl j)) j' = if j = j' then 1 else 0 := by
    intro j j'; simp [hco, Module.Basis.repr_self, Finsupp.single_apply]
  have hsing : ∀ i j, 0 < co (Pi.single i 1) j := by
    intro i j
    refine hpos _ (Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩), ?_⟩) j
    rw [laurentMonomial_single, ← NNReal.coe_lt_coe, hw]; exact hx1 i
  have co_lin : ∀ c j, co c j = ∑ i, c i * co (Pi.single i 1) j := by
    intro c j
    have hc : c = ∑ i, c i • (Pi.single i 1 : Fin C.r → ℤ) := by
      ext l; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hc]
    simp only [hco, map_sum, map_zsmul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  have co_one : ∀ j, 1 ≤ co (fun _ => 1) j := by
    intro j
    rw [co_lin]
    simp only [one_mul]
    calc (1 : ℤ) ≤ co (Pi.single j 1) j := hsing j j
      _ ≤ ∑ i, co (Pi.single i 1) j :=
        Finset.single_le_sum (f := fun i => co (Pi.single i 1) j) (fun i _ => (hsing i j).le) (Finset.mem_univ j)
  let Q' : AddSubmonoid (Fin C.r → ℤ) :=
    { carrier := {c | ∀ j, 0 ≤ co c j}
      zero_mem' := fun j => by simp [hco]
      add_mem' := fun {c c'} hc hc' j => by rw [co_add]; exact add_nonneg (hc j) (hc' j) }
  have memQ' : ∀ c, c ∈ Q' ↔ ∀ j, 0 ≤ co c j := fun c => Iff.rfl
  have hBQ : ∀ j, b (.inl j) ∈ Q' := fun j j' => by rw [co_B]; split_ifs <;> norm_num
  have hsum : ∀ c, c = ∑ j, co c j • b (.inl j) := by
    intro c
    have := b.sum_repr c
    rw [Fintype.sum_sum_type, Fin.sum_univ_zero, add_zero] at this
    exact this.symm
  have hQ'cl : Q' = AddSubmonoid.closure (Set.range fun j => b (.inl j)) := by
    refine le_antisymm (fun c hc => ?_) ((AddSubmonoid.closure_le).2 (by rintro _ ⟨j, rfl⟩; exact hBQ j))
    rw [hsum c]
    refine AddSubmonoid.sum_mem _ fun j _ => ?_
    rw [← Int.toNat_of_nonneg (hc j), natCast_zsmul]
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self (f := fun j => b (.inl j)) j)) _
  have hFG : Q'.FG := by
    let G := Finset.univ.image fun j => b (.inl j)
    refine (AddSubmonoid.fg_iff Q').2 ⟨(G : Set _), ?_, G.finite_toSet⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact hQ'cl.symm
  have hsat : ∀ c, ∀ n : ℕ, 0 < n → n • c ∈ Q' → c ∈ Q' := by
    intro c n hn hc j
    have := hc j
    simp only [hco] at this
    rw [map_nsmul, Finsupp.smul_apply, nsmul_eq_mul] at this
    exact (mul_nonneg_iff_of_pos_left (by exact_mod_cast hn : (0 : ℤ) < n)).1 this
  have hmemR : ∀ {R : Subalgebra k K}, (∀ j, x' j ∈ R) → ∀ c ∈ Q', laurentMonomial C.x c ∈ R := by
    intro R hR c hc; rw [rep]; exact laurentMonomial_mem hR hc
  obtain ⟨A, hA, hRs⟩ := C.pt
  have hLoc : IsLocalizationOf A C.R := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureCoefficients.isLocalizationOf_of_mem_spec hRs
  obtain ⟨m0, hm0A, u0, hu0A, hu0U, hm0e⟩ := hLoc.2 (∏ i, C.x i) (C.R.prod_mem fun i _ => hxR i)
  let π : IdealSheaf k K := fun R => spanIn R {m0}
  have hrad : radicalIn C.R (π C.R) = radicalIn C.R {∏ i, C.x i} := by
    have hsp : spanIn C.R (π C.R) = spanIn C.R {∏ i, C.x i} := by
      show ((Submodule.span C.R (Submodule.span C.R {m0} : Set K)) : Set K) = _
      rw [Submodule.span_span]
      have hu : IsUnit (⟨u0, hLoc.1 hu0A⟩ : C.R) := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isUnitIn_iff_isUnit _).1 hu0U
      have hm : m0 = (⟨u0, hLoc.1 hu0A⟩ : C.R) • ∏ i, C.x i := by
        show m0 = u0 * ∏ i, C.x i
        rw [hm0e]; field_simp [hu0U.2.1]
      rw [hm, Submodule.span_singleton_smul_eq hu]; rfl
    ext f; simp only [radicalIn, Set.mem_setOf_eq, hsp]
  obtain ⟨L, hLr, -, -, hLQ, hLe, -, -⟩ := hRS.toLog C (π C.R) hrad
  obtain ⟨s, hsA, hsU, a₀, hLC⟩ := hGC K π A C.R hA hRs
    ⟨{m0}, Set.finite_singleton _, Set.singleton_subset_iff.2 hm0A, fun R _ => rfl⟩ L
  revert hLr hLQ hLe hLC
  rcases L with ⟨r0, c0', d0, e, Q, y0, W0, -, -, -, -, -⟩
  intro hLr hLQ hLe hLC
  dsimp only at hLr hLQ hLe hLC
  subst hLr
  have he : ∀ i, (e i : K) = C.x i := fun i => by rw [hLe i]; rfl
  have hmono : ∀ c, LogCharts.laurentMonomial e c = laurentMonomial C.x c := by
    intro c; simp [LogCharts.laurentMonomial, laurentMonomial, he]
  have hQQ' : Q ≤ Q' := by
    intro c hc j
    rw [co_lin]
    exact Finset.sum_nonneg fun i _ => mul_nonneg ((hLQ c).1 hc i) (hsing i j).le
  obtain ⟨-, hLC'⟩ := hCS K π (fun _ => ({LogCharts.laurentMonomial e a₀} : Set K)) (localizationAway A s) C.r c0' d0 e Q Q' y0 W0 a₀ hLC hQQ' hFG hsat
    (fun R _ => rfl)
  set A' := Algebra.adjoin k ((localizationAway A s : Set K) ∪ {f | ∃ c ∈ Q', f = LogCharts.laurentMonomial e c}) with hA'def
  have hAs : localizationAway A s ≤ C.R := Algebra.adjoin_le (by
    rintro f (hf | hf)
    · exact hLoc.1 hf
    · rw [Set.mem_singleton_iff.1 hf]; exact hsU.2.2)
  have hAAs : A ≤ localizationAway A s := fun f hf => Algebra.subset_adjoin (Or.inl hf)
  have hAsA' : localizationAway A s ≤ A' := fun f hf => Algebra.subset_adjoin (Or.inl hf)
  have hx'A' : ∀ j, x' j ∈ A' := fun j => Algebra.subset_adjoin (Or.inr ⟨b (.inl j), hBQ j, by rw [hmono]⟩)
  have hk1 : ∀ c : k, w (algebraMap k K c) ≤ 1 := fun c => by
    have := η.triv c; rw [← hw] at this; exact_mod_cast this
  have hA'1 : A' ≤ integerSubalgebra w hk1 := Algebra.adjoin_le (by
    rintro f (hf | ⟨c, hc, rfl⟩)
    · show w f ≤ 1
      have := (C.cen.2 f (hAs hf)).1; rw [← hw] at this; exact_mod_cast this
    · rw [hmono]
      refine hmemR (R := integerSubalgebra w hk1) (fun j => ?_) c hc
      show w (x' j) ≤ 1
      exact (le_of_lt (by have := hx'1 j; rw [← hw] at this; exact_mod_cast this)))
  obtain ⟨R', hR's, hcen⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties.exists_mem_spec_hasCenter (w := η) (A := A') (by rw [hv]; exact le_top)
    (fun f hf => by have : w f ≤ 1 := hA'1 hf; rw [← hw]; exact_mod_cast this)
  have hpt : IsPoint R' := ⟨A', hLC'.1, hR's⟩
  have hLoc' : IsLocalizationOf A' R' := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureCoefficients.isLocalizationOf_of_mem_spec hR's
  obtain ⟨p, -, hR'eq⟩ := hR's
  have hCR : C.R ≤ R' := by
    intro f hf
    obtain ⟨g, hg, h, hh, hhU, rfl⟩ := hLoc.2 f hf
    have hh1 : η.v h = 1 := (isUnitIn_iff_toFun_eq_one C.cen hhU.1).1 hhU
    have hhR : h ∈ R' := hLoc'.1 (hAsA' (hAAs hh))
    have hU' := (isUnitIn_iff_toFun_eq_one hcen hhR).2 hh1
    rw [div_eq_mul_inv]; exact R'.mul_mem (hLoc'.1 (hAsA' (hAAs hg))) hU'.2.2
  have hx'R : ∀ j, x' j ∈ R' := fun j => hLoc'.1 (hx'A' j)
  have hxsp : ∀ i, C.x i ∈ spanIn R' (Set.range x') := by
    intro i
    rw [← laurentMonomial_single C.x i, rep]
    exact laurentMonomial_mem_spanIn hx'0 hx'R (fun j => (hsing i j).le) (hsing i i)
  have hyR : ∀ j, C.y j ∈ C.R ∧ η.v (C.y j) < 1 := fun j => by
    have : C.y j ∈ nonUnitsIn C.R := by rw [C.maxl]; exact mem_spanIn_of_mem (Or.inr ⟨j, rfl⟩)
    exact (mem_nonUnitsIn_iff C.cen).1 this
  have hT : ∀ z ∈ Set.range x' ∪ Set.range C.y, z ∈ R' ∧ η.v z < 1 := by
    rintro z (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨hx'R j, hx'1 j⟩
    · exact ⟨hCR (hyR j).1, (hyR j).2⟩
  have hA'c : ∀ f ∈ A', ∃ c0 ∈ C.R, f - c0 ∈ spanIn R' (Set.range x' ∪ Set.range C.y) := by
    intro f hf
    have : A' ≤ congrModSpan C.R R' (Set.range x' ∪ Set.range C.y) hCR := Algebra.adjoin_le (by
      rintro g (hg | ⟨c, hc, rfl⟩)
      · exact ⟨hCR (hAs hg), g, hAs hg, by rw [sub_self]; exact zero_mem_spanIn⟩
      · rw [hmono, rep]
        refine ⟨laurentMonomial_mem hx'R hc, ?_⟩
        by_cases hz : ∃ j, 0 < co c j
        · obtain ⟨j, hj⟩ := hz
          refine ⟨0, C.R.zero_mem, ?_⟩
          rw [sub_zero]
          exact spanIn_mono le_rfl (fun z hz => mem_spanIn_of_mem (Or.inl hz)) (laurentMonomial_mem_spanIn hx'0 hx'R hc hj)
        · push_neg at hz
          have h0 : co c = 0 := funext fun j => le_antisymm (hz j) (hc j)
          refine ⟨1, C.R.one_mem, ?_⟩
          rw [h0, laurentMonomial_zero, sub_self]; exact zero_mem_spanIn)
    exact (this hf).2
  have hres := forall_sub_mem_spanIn_of_localizationAt w hw C hR'eq hcen hCR hT hA'c
  let C' : LogRegularLocalRing η := refinedChart C R' x' hpt hcen hx'0 (nonUnitsIn_eq_spanIn_logCoord_freeCoord w hw C x' hcen hCR hx'R hx'1 hxsp hres)
    (isResiduePBasisLift_residueBasis w hw C x' hcen hCR hx'R hx'1 hres)
  have hMon : ∀ f, C.IsMonomial f → C'.IsMonomial f := by
    rintro f ⟨c, hc⟩
    refine ⟨co c, ?_⟩
    show IsUnitIn R' (f / laurentMonomial x' (co c))
    rw [← rep]; exact isUnitIn_mono hCR hc
  have hMonMul : ∀ f g, C'.IsMonomial f → C'.IsMonomial g → C'.IsMonomial (f * g) := by
    rintro f g ⟨c, hc⟩ ⟨c', hc'⟩
    change Fin C.r → ℤ at c c'
    change IsUnitIn R' (f / laurentMonomial x' c) at hc
    change IsUnitIn R' (g / laurentMonomial x' c') at hc'
    refine ⟨c + c', ?_⟩
    show IsUnitIn R' (f * g / laurentMonomial x' (c + c'))
    rw [laurentMonomial_add hx'0, mul_div_mul_comm]
    exact isUnitIn_mul hc hc'
  have hP'0 : ∏ j, x' j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hx'0 j
  have hP0 : ∏ j, C.x j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hx0 j
  have hdiv : ∀ c, (∀ j, 0 < co c j) → laurentMonomial C.x c / ∏ j, x' j ∈ R' := by
    intro c hc
    rw [prod_eq_laurentMonomial_one, rep]
    have e : laurentMonomial x' (co c) = laurentMonomial x' (co c - fun _ => 1) * laurentMonomial x' (fun _ => 1) := by
      rw [← laurentMonomial_add hx'0, sub_add_cancel]
    rw [e, mul_div_assoc, div_self (laurentMonomial_ne_zero hx'0 _), mul_one]
    exact laurentMonomial_mem hx'R fun j => by simp only [Pi.sub_apply]; linarith [hc j]
  have hChart : C'.IsChart := by
    refine ⟨fun c' hc' => ?_, fun f hf => ?_, fun f hf => ?_⟩
    · change Fin C.r → ℤ at c'
      change ∏ i, η.v (x' i) ^ c' i = 1 at hc'
      change c' = 0
      set d := ∑ j, c' j • b (.inl j) with hd
      have hcod : co d = c' := by
        ext j
        simp only [hco, hd, map_sum, map_zsmul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
          Module.Basis.repr_self, smul_eq_mul]
        simp [Finsupp.single_apply]
      have h1 : ∏ i, η.v (C.x i) ^ d i = 1 := by
        rw [hvm, rep, hcod, ← hvm]; exact hc'
      have h2 := hC.1 d h1
      rw [← hcod, h2]; ext j; simp [hco]
    · obtain ⟨n, c, hn, he⟩ := hC.2.1 f hf
      refine ⟨n, co c, hn, ?_⟩
      rw [he]
      show _ = ∏ i, η.v (x' i) ^ co c i
      rw [hvm, hvm, rep]
    · obtain ⟨q, hq, ⟨i, hi⟩, hlt⟩ := hC.2.2 f hf
      exact ⟨q, fun i => hCR (hq i), ⟨i, isUnitIn_mono hCR hi⟩, hlt⟩
  have hSees : ∀ ψ ∈ Ψ, C'.IsAdaptedMonomial ψ := by
    intro ψ hψ
    have hu' : IsUnitIn C.R (ψ / laurentMonomial C.x (a ψ hψ)) := ha ψ hψ
    have hveq : η.v ψ = η.v (laurentMonomial C.x (a ψ hψ)) := by
      have h1 : w (ψ / laurentMonomial C.x (a ψ hψ)) = 1 := by
        have := (isUnitIn_iff_toFun_eq_one C.cen hu'.1).1 hu'; rw [← hw] at this; exact_mod_cast this
      have e : ψ = (ψ / laurentMonomial C.x (a ψ hψ)) * laurentMonomial C.x (a ψ hψ) := by rw [div_mul_cancel₀ _ (laurentMonomial_ne_zero hx0 _)]
      rw [← hw, ← hw]
      conv_lhs => rw [e]
      rw [map_mul, h1, one_mul]
    have hS : η.v (laurentMonomial C.x (a ψ hψ)) < 1 → ∀ j, 0 < co (a ψ hψ) j := fun h =>
      hpos _ (Finset.mem_filter.2 ⟨Finset.mem_union_left _
        (Finset.mem_image.2 ⟨⟨ψ, hψ⟩, Finset.mem_attach _ _, rfl⟩), by rw [← NNReal.coe_lt_coe, hw]; exact h⟩)
    have hsplit : ψ = (ψ / laurentMonomial C.x (a ψ hψ)) * laurentMonomial C.x (a ψ hψ) := by rw [div_mul_cancel₀ _ (laurentMonomial_ne_zero hx0 _)]
    refine ⟨hMon ψ ⟨a ψ hψ, hu'⟩, fun h1 => ?_, fun h1 => ?_⟩
    · show ψ ∈ R'
      rw [hveq] at h1
      rcases lt_or_eq_of_le h1 with h | h
      · rw [hsplit]
        exact R'.mul_mem (hCR hu'.1) (by rw [rep]; exact laurentMonomial_mem hx'R fun j => (hS h j).le)
      · have hc0 : a ψ hψ = 0 := hC.1 _ (by rw [hvm, hw]; exact h)
        have := hu'.1
        rw [hc0, laurentMonomial_zero, div_one] at this
        exact hCR this
    · show ψ / ∏ i, x' i ∈ R'
      rw [hveq] at h1
      have e : ψ / ∏ i, x' i = (ψ / laurentMonomial C.x (a ψ hψ)) * (laurentMonomial C.x (a ψ hψ) / ∏ i, x' i) := by
        field_simp [laurentMonomial_ne_zero hx0 (a ψ hψ), hP'0]
      rw [e]; exact R'.mul_mem (hCR hu'.1) (hdiv _ (hS h1))
  have hSeesT : ∀ f, C.IsAdaptedMonomial f → C'.IsAdaptedMonomial f := by
    rintro f ⟨hm, h1, h2⟩
    refine ⟨hMon f hm, fun h => hCR (h1 h), fun h => ?_⟩
    show f / ∏ i, x' i ∈ R'
    have e : f / ∏ i, x' i = (f / ∏ i, C.x i) * (laurentMonomial C.x (fun _ => 1) / ∏ i, x' i) := by
      rw [← prod_eq_laurentMonomial_one C.x]; field_simp [hP0, hP'0]
    rw [e]; exact R'.mul_mem (hCR (h2 h)) (hdiv _ (fun j => lt_of_lt_of_le one_pos (co_one j)))
  have hA'sup : A' ≤ C.R ⊔ Algebra.adjoin k (Set.range x') := Algebra.adjoin_le (by
    rintro z (hz | ⟨c, hc, rfl⟩)
    · exact le_sup_left (a := C.R) (hAs hz)
    · rw [hmono, rep]
      exact laurentMonomial_mem (fun j => le_sup_right (a := C.R) (Algebra.subset_adjoin (Set.mem_range_self (f := x') j))) hc)
  have hKept : ∀ {σ : Type} (τ : PowerSeriesHom k K σ), IsConstantCoeffSection τ → C.PreservesRingAndMonomials τ → C'.PreservesRingAndMonomials τ := by
    intro σ τ hM hk
    refine preserves_and_isUnitMultiple_of_monomial_localization τ hM C.R R' C.x hx0 hk.1 hk.2 x' (fun j i => b (.inl j) i) (fun j => rfl)
      (sup_le hCR (Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact hx'R j))) ?_
    intro f hf
    obtain ⟨g, hg, h, hh, hhU, rfl⟩ := hLoc'.2 f hf
    exact ⟨g, hA'sup hg, h, hA'sup hh, hhU.2.1, hhU.2.2, rfl⟩
  set P := ∏ i, C.x i with hPdef
  have hPR : P ∈ C.R := C.R.prod_mem fun i _ => hxR i
  have hclr : A' ≤ saturationByPowers C.R P hPR := Algebra.adjoin_le (by
    rintro z (hz | ⟨c, hc, rfl⟩)
    · exact ⟨0, by rw [pow_zero, mul_one]; exact hAs hz⟩
    · refine ⟨∑ i, (c i).natAbs, ?_⟩
      rw [hmono]
      have e : laurentMonomial C.x c * P ^ (∑ i, (c i).natAbs) =
          laurentMonomial C.x (c + fun _ => ((∑ i, (c i).natAbs : ℕ) : ℤ)) := by
        rw [laurentMonomial_add hx0]; congr 1
        simp only [laurentMonomial, hPdef, zpow_natCast, Finset.prod_pow]
      rw [e]; refine laurentMonomial_mem hxR fun i => ?_
      simp only [Pi.add_apply]
      have h1 : ((c i).natAbs : ℤ) ≤ ((∑ i, (c i).natAbs : ℕ) : ℤ) := by
        exact_mod_cast Finset.single_le_sum (f := fun i => (c i).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      have h2 : -((c i).natAbs : ℤ) ≤ c i := by omega
      omega)
  have hDen : ∀ affineChart, C.HasMonomialDenominators affineChart → C'.HasMonomialDenominators affineChart := by
    rintro affineChart ⟨hA0, hden⟩
    refine ⟨hA0.trans hCR, fun f hf => ?_⟩
    obtain ⟨g, hg, h, hh, hhU, rfl⟩ := hLoc'.2 f hf
    obtain ⟨N, hN⟩ := hclr hg
    obtain ⟨M, hM⟩ := hclr hh
    have hhP : h * P ^ (N + M) ∈ C.R := by
      have := C.R.mul_mem hM (C.R.pow_mem hPR N); convert this using 1; ring
    have hgP : g * P ^ (N + M) ∈ C.R := by
      have := C.R.mul_mem hN (C.R.pow_mem hPR M); convert this using 1; ring
    obtain ⟨b1, hb1, hb1m, hb1e⟩ := hden _ hhP
    obtain ⟨b2, hb2, hb2m, hb2e⟩ := hden _ (C.R.mul_mem hgP (hA0 hb1))
    refine ⟨h * P ^ (N + M) * b1 * b2, affineChart.mul_mem hb1e hb2, ?_, ?_⟩
    · have hhm : C'.IsMonomial h := ⟨0, by show IsUnitIn R' (h / laurentMonomial x' 0); rw [laurentMonomial_zero, div_one]; exact hhU⟩
      have hPm : C.IsMonomial (P ^ (N + M)) := ⟨fun _ => ((N + M : ℕ) : ℤ), by
        show IsUnitIn C.R (P ^ (N + M) / laurentMonomial C.x (fun _ => ((N + M : ℕ) : ℤ)))
        have e : laurentMonomial C.x (fun _ => ((N + M : ℕ) : ℤ)) = P ^ (N + M) := by
          simp only [laurentMonomial, hPdef, zpow_natCast, Finset.prod_pow]
        rw [e, div_self (pow_ne_zero _ hP0)]
        exact ⟨C.R.one_mem, one_ne_zero, by rw [inv_one]; exact C.R.one_mem⟩⟩
      exact hMonMul _ _ (hMonMul _ _ (hMonMul _ _ hhm (hMon _ hPm)) (hMon _ hb1m)) (hMon _ hb2m)
    · have e : g / h * (h * P ^ (N + M) * b1 * b2) = g * P ^ (N + M) * b1 * b2 := by
        field_simp [hhU.2.1]
      rw [e]; exact hb2e
  exact ⟨C', hChart, hSees, rfl, hCR, hMon, hSeesT, hDen, hKept⟩
end

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ToricRefinement

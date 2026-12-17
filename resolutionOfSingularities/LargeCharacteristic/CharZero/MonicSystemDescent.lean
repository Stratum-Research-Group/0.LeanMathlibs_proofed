import LargeCharacteristic.Invariant.AnyField
import LargeCharacteristic.CharZero.SaturatedField
import LargeCharacteristic.CharZero.Defs
import LargeCharacteristic.CharZero.MonicSystemScaling

noncomputable section

universe u

open scoped ENNReal
open Filter Topology

namespace LargeCharacteristic.CharZero

section DescentZeroTools

variable {σ : Type*} [Fintype σ]

private theorem descent_isAdicComplete (K : Type*) [Field K] :
    IsAdicComplete (IsLocalRing.maximalIdeal (MvPowerSeries σ K)) (MvPowerSeries σ K) := by
  have hI : ∀ n : ℕ, ((IsLocalRing.maximalIdeal (MvPowerSeries σ K)) ^ n • ⊤ :
      Submodule (MvPowerSeries σ K) (MvPowerSeries σ K)) = seriesMaximalIdeal σ K ^ n := by
    intro n
    rw [smul_eq_mul, Ideal.mul_top, seriesMaximalIdeal_eq]
  refine { haus' := ?_, prec' := ?_ }
  · intro x hx
    ext e
    have := hx (e.degree + 1)
    rw [hI, SModEq.sub_mem, sub_zero] at this
    rw [map_zero]
    exact SeriesDescent.coeff_eq_zero_of_mem_pow this (Nat.lt_succ_self _)
  · intro f hf
    classical
    let L : MvPowerSeries σ K := fun e => MvPowerSeries.coeff e (f (e.degree + 1))
    refine ⟨L, fun n => ?_⟩
    rw [hI, SModEq.sub_mem]
    refine SeriesDescent.mem_pow_of_coeff fun e he => ?_
    have hL : MvPowerSeries.coeff e L = MvPowerSeries.coeff e (f (e.degree + 1)) := rfl
    rw [map_sub, hL, sub_eq_zero]
    rcases le_total n (e.degree + 1) with hn | hn
    · have h1 := hf hn
      rw [hI, SModEq.sub_mem] at h1
      have := SeriesDescent.coeff_eq_zero_of_mem_pow h1 he
      rwa [map_sub, sub_eq_zero] at this
    · have h1 := hf hn
      rw [hI, SModEq.sub_mem] at h1
      have := SeriesDescent.coeff_eq_zero_of_mem_pow h1 (Nat.lt_succ_self _)
      rw [map_sub, sub_eq_zero] at this
      exact this.symm

open Classical in

private def descBox (σ : Type*) [Fintype σ] (M : ℕ) : Finset (σ →₀ ℕ) :=
  (Fintype.piFinset fun _ : σ => Finset.range (M + 1)).map
    ⟨Finsupp.equivFunOnFinite.symm, Finsupp.equivFunOnFinite.symm.injective⟩

private theorem descBox_mem {M : ℕ} {b : σ →₀ ℕ} : b ∈ descBox σ M ↔ ∀ s, b s ≤ M := by
  classical
  simp only [descBox, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_range,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨f, hf, rfl⟩ s
    simpa [Nat.lt_succ_iff] using hf s
  · intro h
    exact ⟨⇑b, fun s => Nat.lt_succ_of_le (h s), by simp⟩

private theorem descBox_of_le {M : ℕ} {b n : σ →₀ ℕ} (hn : n ∈ descBox σ M) (hb : b ≤ n) :
    b ∈ descBox σ M :=
  descBox_mem.2 fun s => (Finsupp.le_def.1 hb s).trans (descBox_mem.1 hn s)

private def descTrunc {R : Type*} [Semiring R] (M : ℕ) (g : MvPowerSeries σ R) :
    Fin (descBox σ M).card → R :=
  fun q => MvPowerSeries.coeff ((descBox σ M).equivFin.symm q : σ →₀ ℕ) g

private def descVec {R : Type*} [Semiring R] (M : ℕ) (a : R) (g : MvPowerSeries σ R) :
    Fin ((descBox σ M).card + 1) → R :=
  Fin.cons a (descTrunc M g)

private theorem descVec_add {R : Type*} [Semiring R] (M : ℕ) (a a' : R)
    (g g' : MvPowerSeries σ R) :
    descVec M (a + a') (g + g') = descVec M a g + descVec M a' g' := by
  ext q
  refine Fin.cases ?_ (fun q => ?_) q <;> simp [descVec, descTrunc]

private theorem descVec_smul {R : Type*} [CommSemiring R] (M : ℕ) (b a : R)
    (g : MvPowerSeries σ R) :
    b • descVec M a g = descVec M (b * a) (MvPowerSeries.C b * g) := by
  ext q
  refine Fin.cases ?_ (fun q => ?_) q <;> simp [descVec, descTrunc]

private theorem descVec_zero {R : Type*} [Semiring R] (M : ℕ) :
    descVec M (0 : R) (0 : MvPowerSeries σ R) = 0 := by
  ext q
  refine Fin.cases ?_ (fun q => ?_) q <;> simp [descVec, descTrunc]

private theorem descVec_map {R S : Type*} [Semiring R] [Semiring S] (i : R →+* S) (M : ℕ)
    (a : R) (g : MvPowerSeries σ R) :
    ⇑i ∘ descVec M a g = descVec M (i a) (MvPowerSeries.map i g) := by
  ext q
  refine Fin.cases ?_ (fun q => ?_) q <;> simp [descVec, descTrunc]

private theorem descVec_eq {R : Type*} [Semiring R] {M : ℕ} {a a' : R}
    {g g' : MvPowerSeries σ R} (h : descVec M a g = descVec M a' g') :
    a = a' ∧ descTrunc M g = descTrunc M g' := by
  refine ⟨by simpa [descVec] using congrFun h 0, funext fun q => ?_⟩
  simpa [descVec] using congrFun h q.succ

private theorem descTrunc_sub {R : Type*} [Ring R] (M : ℕ) (g g' : MvPowerSeries σ R) :
    descTrunc M (g - g') = descTrunc M g - descTrunc M g' := by
  ext q
  simp [descTrunc]

private theorem descTrunc_eq_zero {k : Type*} [Field k] {M : ℕ} {g : MvPowerSeries σ k}
    (h : descTrunc M g = 0) : g ∈ seriesMaximalIdeal σ k ^ M := by
  refine SeriesDescent.mem_pow_of_coeff fun e he => ?_
  have hb : e ∈ descBox σ M :=
    descBox_mem.2 fun s => ((Finsupp.le_degree s e).trans_lt he).le
  have := congrFun h ((descBox σ M).equivFin ⟨e, hb⟩)
  simpa [descTrunc] using this

private theorem descTrunc_mul {R : Type*} [CommSemiring R] (M : ℕ) (h y : MvPowerSeries σ R) :
    descTrunc M (h * y) = ∑ b ∈ descBox σ M,
      MvPowerSeries.coeff b h • descTrunc M (MvPowerSeries.monomial b 1 * y) := by
  classical
  funext q
  set n : σ →₀ ℕ := ((descBox σ M).equivFin.symm q : σ →₀ ℕ) with hn_def
  have hn : n ∈ descBox σ M := ((descBox σ M).equivFin.symm q).2
  simp only [descTrunc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hn_def,
    MvPowerSeries.coeff_monomial_mul, one_mul, mul_ite, mul_zero]
  rw [← Finset.sum_filter, MvPowerSeries.coeff_mul]
  refine Finset.sum_bij' (fun p _ => p.1) (fun b _ => (b, n - b)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hle : p.1 ≤ n := hp ▸ le_self_add
    exact Finset.mem_filter.2 ⟨descBox_of_le hn hle, hle⟩
  · intro b hb
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    exact add_tsub_cancel_of_le (Finset.mem_filter.1 hb).2
  · intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    ext <;> simp [← hp]
  · intro b hb
    rfl
  · intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    simp [← hp]

private theorem descVec_sum {R : Type*} [Semiring R] {α : Type*} (M : ℕ) (s : Finset α)
    (a : α → R) (f : α → MvPowerSeries σ R) :
    ∑ x ∈ s, descVec M (a x) (f x) = descVec M (∑ x ∈ s, a x) (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (descVec_zero M).symm
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Finset.sum_insert hx, ih, descVec_add]

private theorem descVec_zero_mul {R : Type*} [CommSemiring R] (M : ℕ) (h y : MvPowerSeries σ R) :
    descVec M 0 (h * y) = ∑ b ∈ descBox σ M,
      MvPowerSeries.coeff b h • descVec M 0 (MvPowerSeries.monomial b 1 * y) := by
  ext q
  refine Fin.cases ?_ (fun q => ?_) q
  · simp [descVec]
  · simp only [descVec, Fin.cons_succ]
    rw [descTrunc_mul]
    simp only [Finset.sum_apply, Pi.smul_apply, Fin.cons_succ]

private def descLift {R : Type*} [Semiring R] (M : ℕ) (e : Fin ((descBox σ M).card + 1) → R) :
    MvPowerSeries σ R :=
  fun b => if hb : b ∈ descBox σ M then e ((descBox σ M).equivFin ⟨b, hb⟩).succ else 0

private theorem descVec_lift {R : Type*} [Semiring R] (M : ℕ)
    (e : Fin ((descBox σ M).card + 1) → R) : descVec M (e 0) (descLift M e) = e := by
  ext q
  refine Fin.cases ?_ (fun q => ?_) q
  · simp [descVec]
  · simp only [descVec, Fin.cons_succ, descTrunc]
    show descLift M e ((descBox σ M).equivFin.symm q : σ →₀ ℕ) = e q.succ
    rw [descLift, dif_pos ((descBox σ M).equivFin.symm q).2]
    simp

private def descSpan {R : Type*} [Field R] (M : ℕ) (I : Ideal (MvPowerSeries σ R))
    (c : MvPowerSeries σ R) : Submodule R (Fin ((descBox σ M).card + 1) → R) :=
  Submodule.span R {x | ∃ a, ∃ y ∈ I, descVec M a (y + MvPowerSeries.C a * c) = x}

private theorem descSpan_mem {R : Type*} [Field R] {M : ℕ} {I : Ideal (MvPowerSeries σ R)}
    {c : MvPowerSeries σ R} {x : Fin ((descBox σ M).card + 1) → R} (hx : x ∈ descSpan M I c) :
    ∃ a, ∃ y ∈ I, descVec M a (y + MvPowerSeries.C a * c) = x := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, 0, I.zero_mem, by simp [descVec_zero]⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨a, y, hy, rfl⟩ := hx
    obtain ⟨a', y', hy', rfl⟩ := hx'
    refine ⟨a + a', y + y', I.add_mem hy hy', ?_⟩
    rw [← descVec_add, map_add]
    congr 1
    ring
  | smul b x _ hx =>
    obtain ⟨a, y, hy, rfl⟩ := hx
    refine ⟨b * a, MvPowerSeries.C b * y, I.mul_mem_left _ hy, ?_⟩
    rw [descVec_smul, map_mul]
    congr 1
    ring

private theorem descSpan_congr {R : Type*} [Field R] (M : ℕ) (I : Ideal (MvPowerSeries σ R))
    {c c' : MvPowerSeries σ R} (h : c - c' ∈ I) : descSpan M I c = descSpan M I c' := by
  unfold descSpan
  congr 1
  ext x
  constructor
  · rintro ⟨a, y, hy, rfl⟩
    refine ⟨a, y + MvPowerSeries.C a * (c - c'), I.add_mem hy (I.mul_mem_left _ h), ?_⟩
    congr 1
    ring
  · rintro ⟨a, y, hy, rfl⟩
    refine ⟨a, y - MvPowerSeries.C a * (c - c'), I.sub_mem hy (I.mul_mem_left _ h), ?_⟩
    congr 1
    ring

private theorem descSpan_map {R S : Type*} [Field R] [Field S] (i : R →+* S) (M : ℕ)
    (I : Ideal (MvPowerSeries σ R)) (c : MvPowerSeries σ R) :
    Submodule.span S ((fun x => ⇑i ∘ x) '' (descSpan M I c : Set (Fin ((descBox σ M).card + 1) → R))) =
      descSpan M (I.map (MvPowerSeries.map i)) (MvPowerSeries.map i c) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, y, hy, rfl⟩ := descSpan_mem hx
    refine Submodule.subset_span ⟨i a, MvPowerSeries.map i y, Ideal.mem_map_of_mem _ hy, ?_⟩
    show _ = ⇑i ∘ descVec M a (y + MvPowerSeries.C a * c)
    rw [descVec_map, map_add, map_mul, MvPowerSeries.map_C]
  · set S' := Submodule.span S
      ((fun x => ⇑i ∘ x) '' (descSpan M I c : Set (Fin ((descBox σ M).card + 1) → R)))
    have hgen : ∀ x ∈ descSpan M I c, ⇑i ∘ x ∈ S' := fun x hx =>
      Submodule.subset_span ⟨x, hx, rfl⟩
    let J : Ideal (MvPowerSeries σ S) :=
      { carrier := {y | ∀ h, descVec M 0 (h * y) ∈ S'}
        add_mem' := fun {y y'} hy hy' h => by
          have := S'.add_mem (hy h) (hy' h)
          rwa [← descVec_add, add_zero, ← mul_add] at this
        zero_mem' := fun h => by
          rw [mul_zero, descVec_zero]
          exact S'.zero_mem
        smul_mem' := fun b y hy h => by
          rw [smul_eq_mul, ← mul_assoc]
          exact hy (h * b) }
    have hIJ : I.map (MvPowerSeries.map i) ≤ J := by
      rw [Ideal.map_le_iff_le_comap]
      intro g hg h
      show descVec M 0 (h * MvPowerSeries.map i g) ∈ S'
      rw [descVec_zero_mul]
      refine S'.sum_mem fun b _ => S'.smul_mem _ ?_
      have e1 : MvPowerSeries.monomial b (1 : S) * MvPowerSeries.map i g =
          MvPowerSeries.map i (MvPowerSeries.monomial b 1 * g) := by
        rw [map_mul, MvPowerSeries.map_monomial, i.map_one]
      rw [e1, ← map_zero i, ← descVec_map]
      refine hgen _ (Submodule.subset_span ⟨0, _, I.mul_mem_left (MvPowerSeries.monomial b 1) hg, ?_⟩)
      simp
    rw [descSpan, Submodule.span_le]
    rintro _ ⟨a, y, hy, rfl⟩
    have e2 : descVec M a (y + MvPowerSeries.C a * MvPowerSeries.map i c) =
        descVec M 0 (1 * y) + a • (⇑i ∘ descVec M 1 (0 + MvPowerSeries.C 1 * c)) := by
      rw [descVec_map, descVec_smul, ← descVec_add]
      simp
    rw [SetLike.mem_coe, e2]
    exact S'.add_mem (hIJ hy 1) (S'.smul_mem _ (hgen _ (Submodule.subset_span ⟨1, 0, I.zero_mem, rfl⟩)))

private theorem descent_map_mem_pow {K L : Type*} [Field K] [Field L] (i : K →+* L) {r : ℕ}
    {x : MvPowerSeries σ K} (hx : x ∈ seriesMaximalIdeal σ K ^ r) :
    MvPowerSeries.map i x ∈ seriesMaximalIdeal σ L ^ r :=
  SeriesDescent.mem_pow_of_coeff fun e he => by
    rw [MvPowerSeries.coeff_map, SeriesDescent.coeff_eq_zero_of_mem_pow hx he, map_zero]

private theorem descent_extract {K L : Type*} [Field K] [Field L] (j : K →+* L) {M : ℕ}
    {I : Ideal (MvPowerSeries σ L)} {c : MvPowerSeries σ L}
    {e : Fin ((descBox σ M).card + 1) → K} (he : ⇑j ∘ e ∈ descSpan M I c) :
    MvPowerSeries.map j (descLift M e) - MvPowerSeries.C (j (e 0)) * c ∈
      I ⊔ seriesMaximalIdeal σ L ^ M := by
  obtain ⟨a, y, hy, hxe⟩ := descSpan_mem he
  have hxe' : descVec M a (y + MvPowerSeries.C a * c) =
      descVec M (j (e 0)) (MvPowerSeries.map j (descLift M e)) := by
    rw [hxe, ← descVec_map, descVec_lift]
  obtain ⟨ha, ht⟩ := descVec_eq hxe'
  have hz : MvPowerSeries.map j (descLift M e) - (y + MvPowerSeries.C a * c) ∈
      seriesMaximalIdeal σ L ^ M :=
    descTrunc_eq_zero (by rw [descTrunc_sub, ht, sub_self])
  rw [← ha]
  have e1 : MvPowerSeries.map j (descLift M e) - MvPowerSeries.C a * c =
      y + (MvPowerSeries.map j (descLift M e) - (y + MvPowerSeries.C a * c)) := by ring
  rw [e1]
  exact Submodule.add_mem_sup hy hz

private theorem descent_mapComp {K L L' : Type*} [Field K] [Field L] [Field L'] (f : K →+* L)
    (e : L →+* L') (x : MvPowerSeries σ K) :
    MvPowerSeries.map (e.comp f) x = MvPowerSeries.map e (MvPowerSeries.map f x) := by
  ext n
  simp [MvPowerSeries.coeff_map]

private theorem descent_idealMapComp {K L L' : Type*} [Field K] [Field L] [Field L'] (f : K →+* L)
    (e : L →+* L') (I : Ideal (MvPowerSeries σ K)) :
    I.map (MvPowerSeries.map (σ := σ) (e.comp f)) =
      (I.map (MvPowerSeries.map (σ := σ) f)).map (MvPowerSeries.map (σ := σ) e) := by
  rw [Ideal.map_map, MvPowerSeries.map_comp]

private theorem descent_linearPart_mul {K : Type*} [Field K] (h x : MvPowerSeries σ K)
    (hx : MvPowerSeries.constantCoeff x = 0) :
    linearPart (h * x) = MvPowerSeries.constantCoeff h • linearPart x := by
  have hF' : h - MvPowerSeries.C (MvPowerSeries.constantCoeff h) ∈ seriesMaximalIdeal σ K :=
    mem_seriesMaximalIdeal.2 (by rw [map_sub, MvPowerSeries.constantCoeff_C, sub_self])
  have hsq : (h - MvPowerSeries.C (MvPowerSeries.constantCoeff h)) * x ∈
      seriesMaximalIdeal σ K ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul hF' (mem_seriesMaximalIdeal.2 hx)
  have e : h * x = MvPowerSeries.C (MvPowerSeries.constantCoeff h) * x +
      (h - MvPowerSeries.C (MvPowerSeries.constantCoeff h)) * x := by ring
  funext u
  have hz : MvPowerSeries.coeff (Finsupp.single u 1)
      ((h - MvPowerSeries.C (MvPowerSeries.constantCoeff h)) * x) = 0 :=
    SeriesDescent.coeff_eq_zero_of_mem_pow hsq (by simp)
  show MvPowerSeries.coeff (Finsupp.single u 1) (h * x) =
    MvPowerSeries.constantCoeff h * MvPowerSeries.coeff (Finsupp.single u 1) x
  rw [e, map_add, hz, add_zero, MvPowerSeries.coeff_C_mul]

private theorem descent_linearPart_map {K L : Type*} [Field K] [Field L] (j : K →+* L)
    (g : MvPowerSeries σ K) : linearPart (MvPowerSeries.map j g) = ⇑j ∘ linearPart g := by
  funext u
  simp [linearPart, MvPowerSeries.coeff_map]

private theorem descent_linearIndependent_iff_det {K : Type*} [Field K] [DecidableEq σ]
    (y : σ → σ → K) : LinearIndependent K y ↔ (Matrix.of y).det ≠ 0 := by
  have h := Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of y)
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at h
  exact h

private theorem descent_linearIndependent_map {K L : Type*} [Field K] [Field L] (j : K →+* L)
    {u : σ → σ → K} (hu : LinearIndependent K u) : LinearIndependent L fun s => ⇑j ∘ u s := by
  classical
  rw [descent_linearIndependent_iff_det] at hu ⊢
  have : (Matrix.of fun s => ⇑j ∘ u s) = j.mapMatrix (Matrix.of u) := by
    ext s t
    rfl
  rw [this, ← RingHom.map_det]
  exact (map_ne_zero j).2 hu

private theorem descent_choose_basis {K L : Type*} [Field K] [Field L] (j : K →+* L)
    (U : σ → Set (σ → K)) (y : σ → σ → L)
    (hy : ∀ s, y s ∈ Submodule.span L ((fun u => ⇑j ∘ u) '' U s))
    (hli : LinearIndependent L y) :
    ∃ u : σ → σ → K, (∀ s, u s ∈ U s) ∧ LinearIndependent K u := by
  classical
  choose l hl hly using fun s => (Finsupp.mem_span_image_iff_linearCombination L).1 (hy s)
  by_contra hcon
  push Not at hcon
  rw [descent_linearIndependent_iff_det] at hli
  apply hli
  have hy' : y = fun s => ∑ x ∈ (l s).support, l s x • (⇑j ∘ x) := by
    funext s
    rw [← hly s, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hy']
  show Matrix.detRowAlternating (fun s => ∑ x ∈ (l s).support, l s x • (⇑j ∘ x)) = 0
  rw [← AlternatingMap.coe_multilinearMap, MultilinearMap.map_sum_finset]
  refine Finset.sum_eq_zero fun r hr => ?_
  rw [MultilinearMap.map_smul_univ]
  have hrU : ∀ s, r s ∈ U s := fun s =>
    hl s (Fintype.mem_piFinset.1 hr s)
  have hdet : (Matrix.of r).det = 0 := by
    by_contra hne
    exact hcon r hrU ((descent_linearIndependent_iff_det r).2 hne)
  have : (Matrix.detRowAlternating (n := σ) (R := L)).toMultilinearMap (fun s => ⇑j ∘ r s) =
      j (Matrix.of r).det := by
    rw [RingHom.map_det]
    rfl
  rw [this, hdet, map_zero, smul_zero]

end DescentZeroTools

section DescentZeroSepClosed

variable {N : ℕ} {σ ι : Type*} {k : Type u} [Fintype σ] [Field k] [CharZero k]
  (F : MonicSystem (MvPowerSeries σ k) ι)

private theorem descentZero_finite_weight_lt {w : σ → ℝ} {e : ℝ} (he : 0 < e) (hw : ∀ s, e ≤ w s)
    (a : ℝ) : {b : σ →₀ ℕ | exponentWeight w b < a}.Finite := by
  refine (Finsupp.finite_of_degree_lt (σ := σ) ⌈a / e⌉₊).subset ?_
  intro b hb
  change exponentWeight w b < a at hb
  change b.degree < ⌈a / e⌉₊
  have h1 : e * (b.degree : ℝ) ≤ exponentWeight w b := by
    rw [Finsupp.degree_eq_sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hw s) (Nat.cast_nonneg _)
  have h2 : (b.degree : ℝ) < a / e := by
    rw [lt_div_iff₀ he]
    linarith
  exact Nat.cast_lt.1 (h2.trans_le (Nat.le_ceil _))

theorem MonicSystem.descentZero_inv_le_inv_map [IsSepClosed k] [Finite ι] {k' : Type*} [Field k']
    (j : k →+* k') (g : Gauge N) :
    F.inv g ≤ (F.map (MvPowerSeries.map (σ := σ) j)).inv g := by
  classical
  let _ : Algebra k k' := j.toAlgebra
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨c', C', hadm, hψ⟩ : ∃ (c' : ι → MvPowerSeries σ k') (C' : Centre σ k'),
      (F.map (MvPowerSeries.map (σ := σ) j)).Admissible c' C' ∧
        ENNReal.ofReal (g.psi C'.w) < F.inv g := by
    simp only [MonicSystem.inv, iInf_lt_iff] at hlt
    obtain ⟨c', C', h, hlt'⟩ := hlt
    exact ⟨c', C', h, hlt'⟩
  have hcont : Continuous (fun t : ℝ => ENNReal.ofReal (g.psi (fun s => max (C'.w s) t))) :=
    ENNReal.continuous_ofReal.comp
      (g.psi_continuous.comp (continuous_pi fun s => continuous_const.max continuous_id))
  have h0 : ENNReal.ofReal (g.psi (fun s => max (C'.w s) 0)) < F.inv g := by
    have hw0 : (fun s => max (C'.w s) 0) = C'.w := funext fun s => max_eq_left (C'.nonneg s)
    rw [hw0]
    exact hψ
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ENNReal.ofReal (g.psi (fun s => max (C'.w s) t)) < F.inv g :=
    hcont.continuousAt.eventually_lt continuousAt_const h0
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set e : ℝ := min (ε / 2) 1 with he
  have he0 : 0 < e := lt_min (half_pos hε) one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  have hψe : ENNReal.ofReal (g.psi (fun s => max (C'.w s) e)) < F.inv g := by
    apply hball
    rw [Real.dist_eq, sub_zero, abs_of_pos he0]
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  set w'' : σ → ℝ := fun s => max (C'.w s) e with hw''
  obtain ⟨ρ', hρ'0, hiff'⟩ := MonicSystem.jets_exists_point F (k' := k') c' C'.Y C'.isParameters
  have hJ' : JetAdmissible F ρ' C'.w := (hiff' C' rfl).1 hadm
  let E : Set (JetRing σ ι k) := {jetDetEquation} ∪
    {P | ∃ i l b, 1 ≤ l ∧ l ≤ F.deg ∧ exponentWeight w'' b < l ∧ jetEquation F i l b = P}
  have hEfin : E.Finite := by
    refine (Set.finite_singleton _).union ?_
    have hB := descentZero_finite_weight_lt he0 (fun s => le_max_right (C'.w s) e) (F.deg : ℝ)
    refine (((Set.finite_univ (α := ι)).prod ((Set.finite_Icc 1 F.deg).prod hB)).image
      (fun x => jetEquation F x.1 x.2.1 x.2.2)).subset ?_
    rintro P ⟨i, l, b, hl, hlμ, hb, rfl⟩
    refine ⟨(i, l, b), ⟨Set.mem_univ _, ⟨hl, hlμ⟩, ?_⟩, rfl⟩
    show exponentWeight w'' b < F.deg
    exact hb.trans_le (by exact_mod_cast hlμ)
  have hρ'E : ∀ P ∈ E, ρ' P = 0 := by
    rintro P (hP | ⟨i, l, b, hl, hlμ, hb, rfl⟩)
    · rw [Set.mem_singleton_iff.1 hP]
      exact hρ'0
    · refine hJ'.2 i l b hl hlμ (lt_of_le_of_lt ?_ hb)
      exact Finset.sum_le_sum fun s _ =>
        mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)
  let T : Finset (JetVar σ ι) := hEfin.toFinset.biUnion fun P => P.vars
  have hvars : ∀ P ∈ E, (P.vars : Set (JetVar σ ι)) ⊆
      Set.range (Subtype.val : T → JetVar σ ι) := by
    intro P hP v hv
    exact ⟨⟨v, Finset.mem_biUnion.2 ⟨P, hEfin.mem_toFinset.2 hP, hv⟩⟩, rfl⟩
  let S : Set (MvPolynomial T k) := {q | MvPolynomial.rename Subtype.val q ∈ E}
  have hk' : ∃ z : T → k', ∀ q ∈ S, MvPolynomial.eval₂ j z q = 0 := by
    refine ⟨fun t => ρ' (MvPolynomial.X t.1), fun q hq => ?_⟩
    have h := hρ'E _ hq
    rw [MvPolynomial.aeval_unique ρ', MvPolynomial.aeval_rename, MvPolynomial.aeval_def] at h
    exact h
  obtain ⟨z, hz⟩ := exists_common_zero_of_isSepClosed j S hk'
  let ρ₀ : JetRing σ ι k →ₐ[k] k :=
    MvPolynomial.aeval fun v => if h : v ∈ T then z ⟨v, h⟩ else 0
  have hρ₀E : ∀ P ∈ E, ρ₀ P = 0 := by
    intro P hP
    obtain ⟨q, rfl⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range P Subtype.val
      Subtype.val_injective (hvars P hP)
    have hq := hz q hP
    have hcomp : ((fun v => if h : v ∈ T then z ⟨v, h⟩ else 0) ∘ Subtype.val : T → k) = z :=
      funext fun t => by simp only [Function.comp_apply, dif_pos t.2, Subtype.coe_eta]
    rw [MvPolynomial.aeval_rename, hcomp]
    exact hq
  obtain ⟨c, Y, hY, hiff⟩ := MonicSystem.jets_exists_pair F (k' := k) ρ₀ (hρ₀E _ (Or.inl rfl))
  let v : Centre σ k := ⟨Y, w'', hY, fun s => he0.le.trans (le_max_right _ _)⟩
  have hadmv : F.Admissible c v := by
    have h := (hiff v rfl).2 ⟨fun s => ⟨he0.le.trans (le_max_right _ _), max_le (hadm.1 s) he1⟩,
      fun i l b hl hlμ hb => hρ₀E _ (Or.inr ⟨i, l, b, hl, hlμ, hb, rfl⟩)⟩
    rwa [show algebraMap k k = RingHom.id k from rfl, MvPowerSeries.map_id, MonicSystem.map_id] at h
  exact absurd ((F.inv_le g hadmv).trans_lt hψe) (lt_irrefl _)

end DescentZeroSepClosed

section DescentZeroMain

variable {σ : Type*} [Fintype σ] {k : Type u} [Field k] [CharZero k]

private theorem descentZero_level {Ω : Type u} [Field Ω] (j : k →+* Ω)
    (I : Ideal (MvPowerSeries σ Ω)) (c : MvPowerSeries σ Ω)
    (hinv : ∀ (L : Type u) (_ : Field L) (i₁ i₂ : Ω →+* L), i₁.comp j = i₂.comp j →
        I.map (MvPowerSeries.map (σ := σ) i₁) = I.map (MvPowerSeries.map (σ := σ) i₂) ∧
          MvPowerSeries.map i₁ c - MvPowerSeries.map i₂ c ∈ I.map (MvPowerSeries.map (σ := σ) i₁))
    (M : ℕ) :
    ∃ W₀ : Submodule k (Fin ((descBox σ M).card + 1) → k),
      descSpan M I c = Submodule.span Ω
        ((fun x => ⇑j ∘ x) '' (W₀ : Set (Fin ((descBox σ M).card + 1) → k))) := by
  let _ : Algebra k Ω := j.toAlgebra
  exact descent_submodule (descSpan M I c) fun L _ i₁ i₂ hag => by
    obtain ⟨hI, hc⟩ := hinv L _ i₁ i₂ hag
    rw [descSpan_map, descSpan_map, hI, descSpan_congr M _ (hI ▸ hc)]

private theorem descentZero_map_comap {Ω : Type u} [Field Ω] (j : k →+* Ω)
    (I : Ideal (MvPowerSeries σ Ω))
    (hinv : ∀ (L : Type u) (_ : Field L) (i₁ i₂ : Ω →+* L), i₁.comp j = i₂.comp j →
        I.map (MvPowerSeries.map (σ := σ) i₁) = I.map (MvPowerSeries.map (σ := σ) i₂)) :
    (I.comap (MvPowerSeries.map (σ := σ) j)).map (MvPowerSeries.map (σ := σ) j) = I := by
  classical
  refine le_antisymm Ideal.map_comap_le fun g hg => ?_
  set I₀ := I.comap (MvPowerSeries.map (σ := σ) j) with hI₀
  let a : ℕ → Ideal (MvPowerSeries σ k) := fun M =>
    (I ⊔ seriesMaximalIdeal σ Ω ^ M).comap (MvPowerSeries.map (σ := σ) j)
  have ha : Antitone a := fun M M' h =>
    Ideal.comap_mono (sup_le_sup_left (Ideal.pow_le_pow_right h) _)
  have hinf : ⨅ M, a M = I₀ := by
    refine le_antisymm (fun x hx => ?_) (le_iInf fun M => Ideal.comap_mono le_sup_left)
    refine Ideal.mem_comap.2 (MonicSystem.scaling_mem_ideal_of_approx I fun M => ?_)
    obtain ⟨y, hy, z, hz, hyz⟩ :=
      Submodule.mem_sup.1 (Ideal.mem_comap.1 ((Submodule.mem_iInf _).1 hx M))
    exact ⟨y, hy, by rw [← hyz, add_sub_cancel_left]; exact hz⟩
  refine MonicSystem.scaling_mem_ideal_of_approx _ fun r => ?_
  have := descent_isAdicComplete (σ := σ) k
  obtain ⟨M₀, hM₀⟩ := chevalley_exists_le a ha r
  rw [hinf, ← seriesMaximalIdeal_eq] at hM₀
  obtain ⟨W₀, hW⟩ := descentZero_level j I 0 (fun L _ i₁ i₂ hag =>
    ⟨hinv L _ i₁ i₂ hag, by simp⟩) (max M₀ r)
  set M := max M₀ r
  have hgv : descVec M 0 g ∈ descSpan M I 0 :=
    Submodule.subset_span ⟨0, g, hg, by simp⟩
  rw [hW] at hgv
  obtain ⟨l, hl, hsum⟩ := (Finsupp.mem_span_image_iff_linearCombination Ω).1 hgv
  have hsplit : ∀ e ∈ l.support, ∃ α ∈ I₀, ∃ β ∈ seriesMaximalIdeal σ k ^ r,
      α + β = descLift M e := by
    intro e he
    have hmem : ⇑j ∘ e ∈ descSpan M I 0 := by
      rw [hW]
      exact Submodule.subset_span ⟨e, hl he, rfl⟩
    have h1 := descent_extract j hmem
    rw [mul_zero, sub_zero] at h1
    have h2 : descLift M e ∈ a M₀ := ha (le_max_left M₀ r) (Ideal.mem_comap.2 h1)
    obtain ⟨α, hα, β, hβ, hαβ⟩ := Submodule.mem_sup.1 (hM₀ h2)
    exact ⟨α, hα, β, hβ, hαβ⟩
  choose! α hα β hβ hαβ using hsplit
  refine ⟨∑ e ∈ l.support, MvPowerSeries.C (l e) * MvPowerSeries.map j (α e),
    Ideal.sum_mem _ fun e he => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hα e he)), ?_⟩
  have htr : descTrunc M g = descTrunc M (∑ e ∈ l.support,
      MvPowerSeries.C (l e) * MvPowerSeries.map j (descLift M e)) := by
    have h := hsum
    simp only [Finsupp.linearCombination_apply, Finsupp.sum] at h
    have h' : ∑ e ∈ l.support, l e • (⇑j ∘ e) = ∑ e ∈ l.support,
        descVec M (l e * j (e 0)) (MvPowerSeries.C (l e) * MvPowerSeries.map j (descLift M e)) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      have : ⇑j ∘ e = descVec M (j (e 0)) (MvPowerSeries.map j (descLift M e)) := by
        rw [← descVec_map, descVec_lift]
      rw [this, descVec_smul]
    rw [h', descVec_sum] at h
    exact (descVec_eq h).2.symm
  have h1 : g - ∑ e ∈ l.support, MvPowerSeries.C (l e) * MvPowerSeries.map j (descLift M e) ∈
      seriesMaximalIdeal σ Ω ^ r :=
    Ideal.pow_le_pow_right (le_max_right M₀ r)
      (descTrunc_eq_zero (by rw [descTrunc_sub, htr, sub_self]))
  have h2 : ∑ e ∈ l.support, MvPowerSeries.C (l e) * MvPowerSeries.map j (β e) ∈
      seriesMaximalIdeal σ Ω ^ r :=
    Ideal.sum_mem _ fun e he => Ideal.mul_mem_left _ _ (descent_map_mem_pow j (hβ e he))
  have hid : g - ∑ e ∈ l.support, MvPowerSeries.C (l e) * MvPowerSeries.map j (α e) =
      (g - ∑ e ∈ l.support, MvPowerSeries.C (l e) * MvPowerSeries.map j (descLift M e)) +
        ∑ e ∈ l.support, MvPowerSeries.C (l e) * MvPowerSeries.map j (β e) := by
    rw [sub_add, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← hαβ e he, map_add]
    ring
  rw [hid]
  exact Ideal.add_mem _ h1 h2

private theorem descentZero_element {Ω : Type u} [Field Ω] (j : k →+* Ω)
    (I : Ideal (MvPowerSeries σ Ω)) (c : MvPowerSeries σ Ω)
    (hinv : ∀ (L : Type u) (_ : Field L) (i₁ i₂ : Ω →+* L), i₁.comp j = i₂.comp j →
        I.map (MvPowerSeries.map (σ := σ) i₁) = I.map (MvPowerSeries.map (σ := σ) i₂) ∧
          MvPowerSeries.map i₁ c - MvPowerSeries.map i₂ c ∈ I.map (MvPowerSeries.map (σ := σ) i₁)) :
    ∃ c' : MvPowerSeries σ k, MvPowerSeries.map j c' - c ∈ I := by
  classical
  set I₀ := I.comap (MvPowerSeries.map (σ := σ) j) with hI₀
  have hlev : ∀ M, ∃ z : MvPowerSeries σ k,
      MvPowerSeries.map j z - c ∈ I ⊔ seriesMaximalIdeal σ Ω ^ M := by
    intro M
    obtain ⟨W₀, hW⟩ := descentZero_level j I c hinv M
    have hcv : descVec M 1 c ∈ descSpan M I c :=
      Submodule.subset_span ⟨1, 0, I.zero_mem, by simp⟩
    rw [hW] at hcv
    obtain ⟨l, hl, hsum⟩ := (Finsupp.mem_span_image_iff_linearCombination Ω).1 hcv
    have h0 := congrFun hsum 0
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
      Function.comp_apply, smul_eq_mul] at h0
    obtain ⟨e, he, hne⟩ : ∃ e ∈ l.support, e 0 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have hz : ∑ e ∈ l.support, l e * j (e 0) = 0 :=
        Finset.sum_eq_zero fun e he => by rw [hcon e he, map_zero, mul_zero]
      rw [hz] at h0
      simp [descVec] at h0
    have he' : (e 0)⁻¹ • e ∈ W₀ := W₀.smul_mem _ (hl he)
    have hmem : ⇑j ∘ ((e 0)⁻¹ • e) ∈ descSpan M I c := by
      rw [hW]
      exact Submodule.subset_span ⟨_, he', rfl⟩
    have h1 := descent_extract j hmem
    have h10 : ((e 0)⁻¹ • e) 0 = 1 := by simp [hne]
    rw [h10, map_one, map_one, one_mul] at h1
    exact ⟨_, h1⟩
  choose z hz using hlev
  let a : ℕ → Ideal (MvPowerSeries σ k) := fun M =>
    (I ⊔ seriesMaximalIdeal σ Ω ^ M).comap (MvPowerSeries.map (σ := σ) j)
  have ha : Antitone a := fun M M' h =>
    Ideal.comap_mono (sup_le_sup_left (Ideal.pow_le_pow_right h) _)
  have hinf : ⨅ M, a M = I₀ := by
    refine le_antisymm (fun x hx => ?_) (le_iInf fun M => Ideal.comap_mono le_sup_left)
    refine Ideal.mem_comap.2 (MonicSystem.scaling_mem_ideal_of_approx I fun M => ?_)
    obtain ⟨y, hy, w, hw, hyw⟩ :=
      Submodule.mem_sup.1 (Ideal.mem_comap.1 ((Submodule.mem_iInf _).1 hx M))
    exact ⟨y, hy, by rw [← hyw, add_sub_cancel_left]; exact hw⟩
  have := descent_isAdicComplete (σ := σ) k
  have hch : ∀ r, ∃ M, a M ≤ I₀ ⊔ seriesMaximalIdeal σ k ^ r := fun r => by
    obtain ⟨M, hM⟩ := chevalley_exists_le a ha r
    rw [hinf, ← seriesMaximalIdeal_eq] at hM
    exact ⟨M, hM⟩
  choose Mr hMr using hch
  let Ms : ℕ → ℕ := fun r => ∑ i ∈ Finset.range (r + 1), (Mr i + 1)
  have hMs_succ : ∀ r, Ms (r + 1) = Ms r + (Mr (r + 1) + 1) := fun r =>
    Finset.sum_range_succ _ (r + 1)
  have hMs_ge : ∀ r, Mr r + r ≤ Ms r := by
    intro r
    induction r with
    | zero => simp [Ms]
    | succ r ih => rw [hMs_succ]; omega
  have hsup : ∀ {M M'}, M ≤ M' → I ⊔ seriesMaximalIdeal σ Ω ^ M' ≤ I ⊔ seriesMaximalIdeal σ Ω ^ M :=
    fun h => sup_le_sup_left (Ideal.pow_le_pow_right h) _
  have hd : ∀ r, ∃ α ∈ I₀, ∃ β ∈ seriesMaximalIdeal σ k ^ r, α + β = z (Ms (r + 1)) - z (Ms r) := by
    intro r
    have h1 : MvPowerSeries.map j (z (Ms (r + 1)) - z (Ms r)) ∈ I ⊔ seriesMaximalIdeal σ Ω ^ Ms r := by
      have e1 : MvPowerSeries.map j (z (Ms (r + 1)) - z (Ms r)) =
          (MvPowerSeries.map j (z (Ms (r + 1))) - c) - (MvPowerSeries.map j (z (Ms r)) - c) := by
        rw [map_sub]
        ring
      rw [e1]
      exact Ideal.sub_mem _ (hsup (by rw [hMs_succ]; omega) (hz _)) (hz _)
    have h2 : z (Ms (r + 1)) - z (Ms r) ∈ a (Mr r) :=
      ha (show Mr r ≤ Ms r by have := hMs_ge r; omega) (Ideal.mem_comap.2 h1)
    obtain ⟨α, hα, β, hβ, hαβ⟩ := Submodule.mem_sup.1 (hMr r h2)
    exact ⟨α, hα, β, hβ, hαβ⟩
  choose α hα β hβ hαβ using hd
  let S : ℕ → MvPowerSeries σ k := fun R => z (Ms 0) + ∑ r ∈ Finset.range R, β r
  let c' : MvPowerSeries σ k := fun n => MvPowerSeries.coeff n (S (n.degree + 1))
  have hc'S : ∀ R, c' - S R ∈ seriesMaximalIdeal σ k ^ R := fun R =>
    SeriesDescent.mem_pow_of_coeff fun n hn => by
      have hle : n.degree + 1 ≤ R := hn
      rw [map_sub, sub_eq_zero]
      show MvPowerSeries.coeff n (S (n.degree + 1)) = MvPowerSeries.coeff n (S R)
      simp only [S]
      rw [← Finset.sum_range_add_sum_Ico _ hle, ← add_assoc, map_add (MvPowerSeries.coeff n) _
        (∑ r ∈ Finset.Ico (n.degree + 1) R, β r), map_sum,
        Finset.sum_eq_zero fun r hr => SeriesDescent.coeff_eq_zero_of_mem_pow (hβ r)
          (by have := (Finset.mem_Ico.1 hr).1; omega), add_zero]
  have hSz : ∀ R, z (Ms R) - S R = ∑ r ∈ Finset.range R, α r := by
    intro R
    have htel := Finset.sum_range_sub (fun r => z (Ms r)) R
    have e1 : ∑ r ∈ Finset.range R, (z (Ms (r + 1)) - z (Ms r)) =
        ∑ r ∈ Finset.range R, α r + ∑ r ∈ Finset.range R, β r := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => (hαβ r).symm
    simp only [S]
    rw [e1] at htel
    linear_combination (-1 : MvPowerSeries σ k) * htel
  refine ⟨c', MonicSystem.scaling_mem_ideal_of_approx I fun R => ?_⟩
  have hmem : MvPowerSeries.map j c' - c ∈ I ⊔ seriesMaximalIdeal σ Ω ^ R := by
    have e1 : MvPowerSeries.map j c' - c = MvPowerSeries.map j (c' - S R) -
        MvPowerSeries.map j (z (Ms R) - S R) + (MvPowerSeries.map j (z (Ms R)) - c) := by
      simp only [map_sub]
      ring
    rw [e1]
    refine Ideal.add_mem _ (Ideal.sub_mem _ ?_ ?_) (hsup (by have := hMs_ge R; omega) (hz _))
    · exact Ideal.mem_sup_right (descent_map_mem_pow j (hc'S R))
    · refine Ideal.mem_sup_left ?_
      rw [hSz]
      exact Ideal.mem_comap.1 (Ideal.sum_mem _ fun r _ => hα r)
  obtain ⟨y, hy, w, hw, hyw⟩ := Submodule.mem_sup.1 hmem
  exact ⟨y, hy, by rw [← hyw, add_sub_cancel_left]; exact hw⟩

end DescentZeroMain

section DescentZeroFinal

variable {N : ℕ} {σ ι : Type*} [Fintype σ] {k : Type u} [Field k] [CharZero k]
  (F : MonicSystem (MvPowerSeries σ k) ι)

private theorem descentZero_invariant [NeZero N] [Finite ι] {Ω : Type u} [Field Ω] [CharZero Ω]
    (j : k →+* Ω) (hΩ : IsSaturatedField Ω) (g : Gauge N) (hg : GoodLarge g)
    (hσ : Fintype.card σ ≤ N) {c : ι → MvPowerSeries σ Ω} {v : Centre σ Ω}
    (hopt : (F.map (MvPowerSeries.map (σ := σ) j)).IsOptimal g c v)
    (L : Type u) [Field L] (i₁ i₂ : Ω →+* L) (hag : i₁.comp j = i₂.comp j) :
    (∀ a, (v.ideal a).map (MvPowerSeries.map (σ := σ) i₁) =
      (v.ideal a).map (MvPowerSeries.map (σ := σ) i₂)) ∧
    ∀ i, MvPowerSeries.map i₁ (c i) - MvPowerSeries.map i₂ (c i) ∈
      (v.ideal 1).map (MvPowerSeries.map (σ := σ) i₁) := by
  have : IsSepClosed Ω := hΩ.isSepClosed
  have : CharZero L := charZero_of_injective_ringHom i₁.injective
  obtain ⟨L', _, hL'0, ⟨e⟩, hL'⟩ := exists_isSaturatedField L
  set Fo := F.map (MvPowerSeries.map (σ := σ) j) with hFo
  have hsys : Fo.map (MvPowerSeries.map (σ := σ) (e.comp i₂)) =
      Fo.map (MvPowerSeries.map (σ := σ) (e.comp i₁)) := by
    rw [hFo, MonicSystem.map_map, MonicSystem.map_map, ← MvPowerSeries.map_comp,
      ← MvPowerSeries.map_comp, RingHom.comp_assoc, RingHom.comp_assoc, hag]
  obtain ⟨v₁, -, hw₁, hI₁, had₁⟩ := Fo.transport_admissible_map (e.comp i₁) hopt.1
  obtain ⟨v₂, -, hw₂, hI₂, had₂⟩ := Fo.transport_admissible_map (e.comp i₂) hopt.1
  rw [hsys] at had₂
  have hinv : (Fo.map (MvPowerSeries.map (σ := σ) (e.comp i₁))).inv g = Fo.inv g := by
    refine le_antisymm ?_ (MonicSystem.descentZero_inv_le_inv_map Fo (e.comp i₁) g)
    have := (Fo.map (MvPowerSeries.map (σ := σ) (e.comp i₁))).inv_le g had₁
    rwa [hw₁, hopt.2] at this
  have o₁ : (Fo.map (MvPowerSeries.map (σ := σ) (e.comp i₁))).IsOptimal g _ v₁ :=
    ⟨had₁, by rw [hw₁, hopt.2, hinv]⟩
  have o₂ : (Fo.map (MvPowerSeries.map (σ := σ) (e.comp i₁))).IsOptimal g _ v₂ :=
    ⟨had₂, by rw [hw₂, hopt.2, hinv]⟩
  have hu := MonicSystem.scaling_isOptimal_unique
    (Fo.map (MvPowerSeries.map (σ := σ) (e.comp i₁))) hL' g hg hσ o₁ o₂
  refine ⟨fun a => ?_, fun i => ?_⟩
  · have h := hu.1 a
    rw [hI₁, hI₂, descent_idealMapComp, descent_idealMapComp] at h
    rw [← MonicSystem.descent_comap_map_ideal e ((v.ideal a).map (MvPowerSeries.map (σ := σ) i₁)), h,
      MonicSystem.descent_comap_map_ideal]
  · have h := hu.2 i
    dsimp only at h
    rw [hI₁, descent_idealMapComp, descent_mapComp, descent_mapComp, ← map_sub] at h
    have h' := Ideal.mem_comap.2 h
    rwa [MonicSystem.descent_comap_map_ideal] at h'

theorem MonicSystem.descentZero_exists_admissible [NeZero N] [Finite ι] {Ω : Type u} [Field Ω] [CharZero Ω]
    (j : k →+* Ω) (hΩ : IsSaturatedField Ω) (g : Gauge N) (hg : GoodLarge g)
    (hσ : Fintype.card σ ≤ N) {c : ι → MvPowerSeries σ Ω} {v : Centre σ Ω}
    (hopt : (F.map (MvPowerSeries.map (σ := σ) j)).IsOptimal g c v) :
    ∃ (c' : ι → MvPowerSeries σ k) (v' : Centre σ k), F.Admissible c' v' ∧ v'.w = v.w ∧
      (∀ a, (v'.ideal a).map (MvPowerSeries.map (σ := σ) j) = v.ideal a) ∧
      ∀ i, MvPowerSeries.map j (c' i) - c i ∈ v.ideal 1 := by
  classical
  have hinv := descentZero_invariant F j hΩ g hg hσ hopt
  have hdesc : ∀ a, ((v.ideal a).comap (MvPowerSeries.map (σ := σ) j)).map
      (MvPowerSeries.map (σ := σ) j) = v.ideal a := fun a =>
    descentZero_map_comap j (v.ideal a) fun L _ i₁ i₂ hag => (hinv L i₁ i₂ hag).1 a
  have hc : ∀ i, ∃ c' : MvPowerSeries σ k, MvPowerSeries.map j c' - c i ∈ v.ideal 1 := fun i =>
    descentZero_element j (v.ideal 1) (c i) fun L _ i₁ i₂ hag =>
      ⟨(hinv L i₁ i₂ hag).1 1, (hinv L i₁ i₂ hag).2 i⟩
  choose c' hc' using hc
  let U : σ → Set (σ → k) := fun s => linearPart ''
    {x | MvPowerSeries.map j x ∈ v.ideal (v.w s) ∧ x ∈ seriesMaximalIdeal σ k}
  have hspan : ∀ s, linearPart (v.Y s) ∈ Submodule.span Ω ((fun u => ⇑j ∘ u) '' U s) := by
    intro s
    set S := Submodule.span Ω ((fun u => ⇑j ∘ u) '' U s) with hS
    rcases (v.nonneg s).lt_or_eq with hpos | hzero
    · have hle : v.ideal (v.w s) ≤ seriesMaximalIdeal σ Ω := v.ideal_le_seriesMaximalIdeal hpos
      let J : Ideal (MvPowerSeries σ Ω) :=
        { carrier := {x | x ∈ seriesMaximalIdeal σ Ω ∧ linearPart x ∈ S}
          add_mem' := fun {x y} hx hy => ⟨Ideal.add_mem _ hx.1 hy.1, by
            rw [← linearPartMap_apply, map_add]
            exact S.add_mem hx.2 hy.2⟩
          zero_mem' := ⟨Ideal.zero_mem _, by
            rw [← linearPartMap_apply, map_zero]
            exact S.zero_mem⟩
          smul_mem' := fun b x hx => ⟨Ideal.mul_mem_left _ _ hx.1, by
            rw [smul_eq_mul, descent_linearPart_mul _ _ (mem_seriesMaximalIdeal.1 hx.1)]
            exact S.smul_mem _ hx.2⟩ }
      have hIJ : v.ideal (v.w s) ≤ J := by
        rw [← hdesc (v.w s), Ideal.map_le_iff_le_comap]
        intro x hx
        have hx' : MvPowerSeries.map j x ∈ v.ideal (v.w s) := Ideal.mem_comap.1 hx
        have hxm : MvPowerSeries.map j x ∈ seriesMaximalIdeal σ Ω := hle hx'
        have hxm' : x ∈ seriesMaximalIdeal σ k := by
          rw [mem_seriesMaximalIdeal] at hxm ⊢
          rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_map,
            MvPowerSeries.coeff_zero_eq_constantCoeff_apply] at hxm
          exact (map_eq_zero j).1 hxm
        refine ⟨hxm, ?_⟩
        rw [descent_linearPart_map]
        exact Submodule.subset_span ⟨_, ⟨x, ⟨hx', hxm'⟩, rfl⟩, rfl⟩
      exact (hIJ (v.Y_mem_ideal s)).2
    · have htop : ∀ t, (fun t' => if t = t' then (1 : Ω) else 0) ∈ S := by
        intro t
        refine Submodule.subset_span ⟨Pi.single t 1, ⟨MvPowerSeries.X t, ⟨?_,
          X_mem_seriesMaximalIdeal t⟩, linearPart_X t⟩, ?_⟩
        · rw [← hzero, v.ideal_of_nonpos le_rfl]
          exact Submodule.mem_top
        · funext t'
          by_cases h : t' = t
          · subst h
            simp
          · simp [h, Ne.symm h]
      rw [pi_eq_sum_univ (linearPart (v.Y s))]
      exact S.sum_mem fun t _ => S.smul_mem _ (htop t)
  obtain ⟨u, hu, hli⟩ := descent_choose_basis j U (fun s => linearPart (v.Y s)) hspan
    v.isParameters.linearIndependent
  choose Y' hY' hY'lin using hu
  have hpar : IsParameters Y' := ⟨fun s => (hY' s).2, by
    have : (fun s => linearPart (Y' s)) = u := funext hY'lin
    rw [this]
    exact hli⟩
  let v' : Centre σ k := ⟨Y', v.w, hpar, v.nonneg⟩
  have hparΩ : IsParameters (fun s => MvPowerSeries.map j (Y' s)) := by
    refine ⟨fun s => ?_, ?_⟩
    · have := (hY' s).2
      rw [mem_seriesMaximalIdeal] at this ⊢
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_map,
        MvPowerSeries.coeff_zero_eq_constantCoeff_apply, this, map_zero]
    · have : (fun s => linearPart (MvPowerSeries.map j (Y' s))) = fun s => ⇑j ∘ u s := by
        funext s
        rw [descent_linearPart_map, hY'lin]
      rw [this]
      exact descent_linearIndependent_map j hli
  have hequiv := v.equiv_of_mem_ideal hparΩ fun s => (hY' s).1
  have hmapI : ∀ a, (v'.ideal a).map (MvPowerSeries.map (σ := σ) j) = v.ideal a := by
    intro a
    rw [← hequiv a]
    simp only [Centre.ideal]
    rw [Ideal.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨b, hb, by simp [v', familyMonomial, map_prod, map_pow]⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨_, ⟨b, hb, rfl⟩, by simp [v', familyMonomial, map_prod, map_pow]⟩
  have hadmΩ : (F.map (MvPowerSeries.map (σ := σ) j)).Admissible
      (fun i => MvPowerSeries.map j (c' i)) v :=
    (F.map _).admissible_of_sub_mem hopt.1 hc'
  refine ⟨c', v', ⟨hopt.1.1, fun i l hl1 hl => ?_⟩, rfl, hmapI, hc'⟩
  have key : MvPowerSeries.map j ((Polynomial.taylor (c' i) (F.f i)).coeff (F.deg - l)) ∈
      v.ideal l := by
    have h := hadmΩ.2 i l hl1 hl
    simp only [MonicSystem.map_f, MonicSystem.map_deg] at h
    rwa [← Polynomial.map_taylor, Polynomial.coeff_map] at h
  rw [← MonicSystem.descent_comap_map_ideal j (v'.ideal l), Ideal.mem_comap, hmapI]
  exact key

end DescentZeroFinal

end LargeCharacteristic.CharZero

end

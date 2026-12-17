import LargeCharacteristic.Invariant.GenericityCost
import LargeCharacteristic.Invariant.AnyField
import LargeCharacteristic.Foundations.Ultraproduct

noncomputable section

namespace LargeCharacteristic

open MvPowerSeries
open scoped ENNReal

variable {p : ℕ}

theorem genericity_taylor_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (c : A)
    (f : Polynomial A) :
    Polynomial.taylor (φ c) (f.map φ) = (Polynomial.taylor c f).map φ := by
  rw [Polynomial.taylor_apply, Polynomial.taylor_apply, Polynomial.map_comp]
  simp

theorem genericity_ideal_le_span_bounded {V k : Type*} [Fintype V] [Field k] (C : Centre V k)
    {r : ℕ} (hr : 0 < r) (hw : ∀ v, (1 : ℝ) / r ≤ C.w v) {l μ : ℕ} (hl : l ≤ μ)
    (T : Finset (V →₀ ℕ)) (hT : ∀ b : V →₀ ℕ, (∀ v, b v ≤ r * μ) → b ∈ T) :
    C.ideal l ≤ Ideal.span (familyMonomial C.Y ''
      ↑(T.filter fun b => ((l : ℕ) : ℝ) ≤ exponentWeight C.w b)) := by
  classical
  rw [Centre.ideal, Ideal.span_le]
  rintro _ ⟨b, hb, rfl⟩
  by_cases hbT : ∀ v, b v ≤ r * μ
  · exact Ideal.subset_span ⟨b, Finset.mem_filter.mpr ⟨hT b hbT, hb⟩, rfl⟩
  · push Not at hbT
    obtain ⟨v, hv⟩ := hbT
    set b' : V →₀ ℕ := Finsupp.single v (r * μ) with hb'
    have hle : b' ≤ b := by
      intro t
      rw [hb', Finsupp.single_apply]
      split_ifs with h
      · subst h
        omega
      · exact Nat.zero_le _
    have hsplit : familyMonomial C.Y b = familyMonomial C.Y b' * familyMonomial C.Y (b - b') := by
      rw [← familyMonomial_add, add_tsub_cancel_of_le hle]
    rw [SetLike.mem_coe, hsplit]
    apply Ideal.mul_mem_right
    apply Ideal.subset_span
    refine ⟨b', Finset.mem_filter.mpr ⟨hT b' fun t => ?_, ?_⟩, rfl⟩
    · rw [hb', Finsupp.single_apply]
      split_ifs <;> omega
    · have hwt : exponentWeight C.w b' = ((r * μ : ℕ) : ℝ) * C.w v := by
        unfold exponentWeight
        rw [Finset.sum_eq_single v (fun t _ ht => by simp [hb', Ne.symm ht])
          (by simp)]
        simp [hb']
      rw [hwt]
      have hr' : (0 : ℝ) < r := by exact_mod_cast hr
      calc ((l : ℕ) : ℝ) ≤ μ := by exact_mod_cast hl
        _ = ((r * μ : ℕ) : ℝ) * (1 / r) := by
          push_cast
          field_simp
        _ ≤ ((r * μ : ℕ) : ℝ) * C.w v := mul_le_mul_of_nonneg_left (hw v) (by positivity)

section UltraLimit

variable {I : Type*} (U : Ultrafilter I) {K : I → Type*} [∀ x, Field (K x)] {V : Type*}

theorem genericity_powerSeriesHom_congr
    {Φ : (∀ x, MvPowerSeries V (K x)) →+* MvPowerSeries V (Ultraproduct U K)}
    (hΦ : ∀ f n, coeff n (Φ f) = Ultraproduct.mk U K fun x => coeff n (f x))
    {f f' : ∀ x, MvPowerSeries V (K x)} (h : ∀ᶠ x in (U : Filter I), f x = f' x) :
    Φ f = Φ f' := by
  ext n
  rw [hΦ, hΦ]
  apply Ideal.Quotient.eq.mpr
  show ∀ᶠ x in (U : Filter I), ((fun x => coeff n (f x)) - fun x => coeff n (f' x)) x = 0
  filter_upwards [h] with x hx
  simp [hx]

theorem genericity_mk_ne_zero {a : ∀ x, K x} (h : ∀ᶠ x in (U : Filter I), a x ≠ 0) :
    Ultraproduct.mk U K a ≠ 0 := by
  intro h0
  have h1 : ∀ᶠ x in (U : Filter I), a x = 0 := Ideal.Quotient.eq_zero_iff_mem.mp h0
  obtain ⟨x, hx1, hx2⟩ := (h.and h1).exists
  exact hx1 hx2

theorem genericity_powerSeriesHom_C
    {Φ : (∀ x, MvPowerSeries V (K x)) →+* MvPowerSeries V (Ultraproduct U K)}
    (hΦ : ∀ f n, coeff n (Φ f) = Ultraproduct.mk U K fun x => coeff n (f x)) (a : ∀ x, K x) :
    Φ (fun x => C (a x)) = C (Ultraproduct.mk U K a) := by
  classical
  ext n
  rw [hΦ, coeff_C]
  split_ifs with hn
  · simp only [coeff_C, if_pos hn]
  · simp only [coeff_C, if_neg hn]
    exact map_zero _

theorem genericity_powerSeriesHom_X
    {Φ : (∀ x, MvPowerSeries V (K x)) →+* MvPowerSeries V (Ultraproduct U K)}
    (hΦ : ∀ f n, coeff n (Φ f) = Ultraproduct.mk U K fun x => coeff n (f x)) (v : V) :
    Φ (fun _ => X v) = X v := by
  classical
  ext n
  rw [hΦ, coeff_X]
  split_ifs with hn
  · simp only [coeff_X, if_pos hn]
    exact map_one _
  · simp only [coeff_X, if_neg hn]
    exact map_zero _

theorem genericity_isParameters [Fintype V]
    {Φ : (∀ x, MvPowerSeries V (K x)) →+* MvPowerSeries V (Ultraproduct U K)}
    (hΦ : ∀ f n, coeff n (Φ f) = Ultraproduct.mk U K fun x => coeff n (f x))
    (Yf : ∀ x, V → MvPowerSeries V (K x)) (h : ∀ᶠ x in (U : Filter I), IsParameters (Yf x)) :
    IsParameters (fun v => Φ (fun x => Yf x v)) := by
  classical
  refine ⟨fun v => ?_, ?_⟩
  · rw [mem_seriesMaximalIdeal, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hΦ,
      ← map_zero (Ultraproduct.mk U K)]
    apply Ideal.Quotient.eq.mpr
    show ∀ᶠ x in (U : Filter I), ((fun x => coeff 0 (Yf x v)) - 0) x = 0
    filter_upwards [h] with x hx
    have := hx.mem_maximalIdeal v
    rw [mem_seriesMaximalIdeal] at this
    simp [this]
  · let M : Matrix V V (∀ x, K x) := Matrix.of fun v t => fun x => linearPart (Yf x v) t
    have hrow : (fun v => linearPart (Φ fun x => Yf x v)) =
        ((Ultraproduct.mk U K).mapMatrix M).row := by
      funext v t
      simp [M, linearPart, hΦ, RingHom.mapMatrix_apply, Matrix.row]
    rw [hrow, Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, ← RingHom.map_det]
    apply genericity_mk_ne_zero U
    filter_upwards [h] with x hx
    have h1 : M.det x = ((Pi.evalRingHom K x).mapMatrix M).det := by
      rw [← RingHom.map_det]
      rfl
    have h2 : (Pi.evalRingHom K x).mapMatrix M = Matrix.of fun v t => linearPart (Yf x v) t := by
      ext v t
      rfl
    rw [h1, h2, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.linearIndependent_rows_iff_isUnit]
    exact hx.linearIndependent

end UltraLimit

section UltraInv

variable {I : Type*} (U : Ultrafilter I) {K : I → Type*} [∀ x, Field (K x)] {V : Type*}

theorem genericity_inv_ultraproduct_lt [Fact p.Prime] {N : ℕ} [NeZero N] {R ι : Type*}
    [CommRing R] [Finite ι] [Fintype V] [∀ x, CharP (K x) p]
    (F : MonicSystem R ι) (g : Gauge N) (hg : g.Good p) (hV : Fintype.card V ≤ N)
    (Th : ∀ x, R →+* MvPowerSeries V (K x))
    {Φ : (∀ x, MvPowerSeries V (K x)) →+* MvPowerSeries V (Ultraproduct U K)}
    (hΦ : ∀ f n, coeff n (Φ f) = Ultraproduct.mk U K fun x => coeff n (f x))
    (cr : ℝ) (h : ∀ᶠ x in (U : Filter I), (F.map (Th x)).inv g < ENNReal.ofReal cr) :
    (F.map (Φ.comp (RingHom.pi Th))).inv g < ENNReal.ofReal cr := by
  classical
  obtain ⟨c', hc'lt, hgap⟩ := g.exists_lt_forall_costSet_notMem_Ioo F.deg cr
  have hfirst : 0 < g.first := g.pos _
  obtain ⟨r, hr⟩ := exists_nat_gt (2 * g.first / (cr - c'))
  have hcr : 0 < cr - c' := sub_pos.mpr hc'lt
  have hr0 : (0 : ℝ) < r := lt_trans (by positivity) hr
  have hrpos : 0 < r := by exact_mod_cast hr0
  have hbound : c' + 2 * g.first * (1 / r) < cr := by
    have h1 := (div_lt_iff₀ hcr).mp hr
    have h2 : 2 * g.first * (1 / r) < cr - c' := by
      rw [mul_one_div, div_lt_iff₀ hr0]
      linarith
    linarith
  have hex : ∀ x, ∃ (c : ι → MvPowerSeries V (K x)) (v : Centre V (K x)),
      (F.map (Th x)).inv g < ENNReal.ofReal cr → (F.map (Th x)).IsOptimal g c v := by
    intro x
    by_cases hx : (F.map (Th x)).inv g < ENNReal.ofReal cr
    · obtain ⟨c, v, hv⟩ := (F.map (Th x)).exists_isOptimal g hg hV (ne_top_of_lt hx)
      exact ⟨c, v, fun _ => hv⟩
    · exact ⟨0, Centre.standard 0 (fun _ => le_rfl), fun h' => absurd h' hx⟩
  choose cx vx hopt using hex
  have hψ : ∀ x, (F.map (Th x)).inv g < ENNReal.ofReal cr → g.psi (vx x).w ≤ c' := by
    intro x hx
    have ho := hopt x hx
    have hlt : g.psi (vx x).w < cr := by
      rw [← ho.2] at hx
      exact (ENNReal.ofReal_lt_ofReal_iff'.mp hx).1
    have hmem := (F.map (Th x)).genericity_psi_mem_costSet g hV ho
    rw [MonicSystem.map_deg] at hmem
    by_contra hle
    exact hgap _ hmem ⟨lt_of_not_ge hle, hlt⟩
  let w2 : ∀ x, V → ℝ := fun x v => max ((vx x).w v) (1 / r)
  have hw2 : ∀ x v, (1 : ℝ) / r ≤ w2 x v := fun x v => le_max_right _ _
  have hw20 : ∀ x v, 0 ≤ w2 x v := fun x v => le_trans (by positivity) (hw2 x v)
  let T : Finset (V →₀ ℕ) := (Fintype.piFinset fun _ : V => Finset.range (r * F.deg + 1)).image
    Finsupp.equivFunOnFinite.symm
  have hT : ∀ b : V →₀ ℕ, (∀ v, b v ≤ r * F.deg) → b ∈ T := by
    intro b hb
    refine Finset.mem_image.mpr ⟨b, Fintype.mem_piFinset.mpr fun v =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hb v)), ?_⟩
    simp
  let d : I → Fin (F.deg + 1) → Finset (V →₀ ℕ) := fun x l =>
    T.filter fun b => (((l : ℕ) : ℕ) : ℝ) ≤ exponentWeight (w2 x) b
  obtain ⟨d₀, -, hd₀⟩ := genericity_eventually_eq_of_finite U (f := d)
    (S := Set.pi Set.univ fun _ => (↑T.powerset : Set (Finset (V →₀ ℕ))))
    (Set.Finite.pi fun _ => T.powerset.finite_toSet) (Filter.Eventually.of_forall fun x => by
      simp only [Set.mem_pi, Set.mem_univ, true_implies, Finset.mem_coe, Finset.mem_powerset]
      exact fun l => Finset.filter_subset _ _)
  have hgood : ∀ᶠ x in (U : Filter I), (F.map (Th x)).inv g < ENNReal.ofReal cr ∧ d x = d₀ :=
    h.and hd₀
  obtain ⟨x₀, hx₀, hdx₀⟩ := hgood.exists
  let w' : V → ℝ := w2 x₀
  let Y : V → MvPowerSeries V (Ultraproduct U K) := fun v => Φ (fun x => (vx x).Y v)
  have hY : IsParameters Y :=
    genericity_isParameters U hΦ (fun x => (vx x).Y) (Filter.Eventually.of_forall fun x =>
      (vx x).isParameters)
  let C' : Centre (V) (Ultraproduct U K) := ⟨Y, w', hY, hw20 x₀⟩
  let c : ι → MvPowerSeries V (Ultraproduct U K) := fun i => Φ (fun x => cx x i)
  have hadm : (F.map (Φ.comp (RingHom.pi Th))).Admissible c C' := by
    refine ⟨fun v => max_le ((hopt x₀ hx₀).1.1 v) ?_, fun i l hl1 hlμ => ?_⟩
    · rw [div_le_one hr0]
      exact_mod_cast hrpos
    have hcoef : (Polynomial.taylor (c i) ((F.map (Φ.comp (RingHom.pi Th))).f i)).coeff
        ((F.map (Φ.comp (RingHom.pi Th))).deg - l) =
        Φ (fun x => (Polynomial.taylor (cx x i) ((F.map (Th x)).f i)).coeff (F.deg - l)) := by
      simp only [MonicSystem.map_f, MonicSystem.map_deg]
      rw [← Polynomial.map_map, show c i = Φ (fun x => cx x i) from rfl, genericity_taylor_map,
        Polynomial.coeff_map]
      congr 1
      funext x
      have h1 := congrArg (fun q => q.coeff (F.deg - l))
        (genericity_taylor_map (Pi.evalRingHom (fun x => MvPowerSeries V (K x)) x) (fun x => cx x i)
          ((F.f i).map (RingHom.pi Th)))
      have hP : (Pi.evalRingHom (fun x => MvPowerSeries V (K x)) x).comp (RingHom.pi Th) = Th x := RingHom.ext fun _ => rfl
      simp only [Polynomial.coeff_map, Polynomial.map_map, hP] at h1
      exact h1.symm
    rw [hcoef]
    have hlt : l < F.deg + 1 := by
      simp only [MonicSystem.map_deg] at hlμ
      omega
    let L : Fin (F.deg + 1) := ⟨l, hlt⟩
    have hspan : ∀ᶠ x in (U : Filter I),
        (Polynomial.taylor (cx x i) ((F.map (Th x)).f i)).coeff (F.deg - l) ∈
          Ideal.span (Set.range fun b : ↥(d₀ L) => familyMonomial (vx x).Y (b : V →₀ ℕ)) := by
      filter_upwards [hgood] with x ⟨hx, hdx⟩
      have hadm' := (hopt x hx).1.2 i l hl1 hlμ
      let C2 : Centre V (K x) := ⟨(vx x).Y, w2 x, (vx x).isParameters, hw20 x⟩
      have hmono : (vx x).ideal l ≤ C2.ideal l := by
        refine Ideal.span_mono fun _ ⟨b, hb, he⟩ => ⟨b, hb.trans ?_, he⟩
        exact Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)
      have hb := genericity_ideal_le_span_bounded C2 hrpos (hw2 x) (l := l) (μ := F.deg)
        (by simpa using hlμ) T hT (hmono hadm')
      have hdL : d x L = d₀ L := congrFun hdx L
      have hset : familyMonomial C2.Y '' ↑(T.filter fun b => ((l : ℕ) : ℝ) ≤ exponentWeight C2.w b) =
          Set.range fun b : ↥(d₀ L) => familyMonomial (vx x).Y (b : V →₀ ℕ) := by
        rw [← hdL]
        ext z
        simp [d, L, C2]
      rw [hset] at hb
      simpa using hb
    have hrep : ∀ x, ∃ rr : ↥(d₀ L) → MvPowerSeries V (K x),
        (Polynomial.taylor (cx x i) ((F.map (Th x)).f i)).coeff (F.deg - l) ∈
          Ideal.span (Set.range fun b : ↥(d₀ L) => familyMonomial (vx x).Y (b : V →₀ ℕ)) →
        ∑ b, rr b * familyMonomial (vx x).Y (b : V →₀ ℕ) =
          (Polynomial.taylor (cx x i) ((F.map (Th x)).f i)).coeff (F.deg - l) := by
      intro x
      by_cases hm : (Polynomial.taylor (cx x i) ((F.map (Th x)).f i)).coeff (F.deg - l) ∈
          Ideal.span (Set.range fun b : ↥(d₀ L) => familyMonomial (vx x).Y (b : V →₀ ℕ))
      · obtain ⟨rr, hrr⟩ := Ideal.mem_span_range_iff_exists_fun.mp hm
        exact ⟨rr, fun _ => hrr⟩
      · exact ⟨0, fun h' => absurd h' hm⟩
    choose rr hrr using hrep
    have hae : ∀ᶠ x in (U : Filter I),
        (fun x => (Polynomial.taylor (cx x i) ((F.map (Th x)).f i)).coeff (F.deg - l)) x =
          (∑ b : ↥(d₀ L), (fun x => rr x b) *
            ∏ v, (fun x => (vx x).Y v) ^ (b : V →₀ ℕ) v) x := by
      filter_upwards [hspan] with x hx
      rw [← hrr x hx]
      simp [Finset.sum_apply, Finset.prod_apply, familyMonomial]
    rw [genericity_powerSeriesHom_congr U hΦ hae, map_sum]
    refine Ideal.sum_mem _ fun b _ => ?_
    rw [map_mul]
    apply Ideal.mul_mem_left
    have hfm : Φ (∏ v, (fun x => (vx x).Y v) ^ (b : V →₀ ℕ) v) = familyMonomial Y (b : V →₀ ℕ) := by
      rw [map_prod]
      simp [familyMonomial, map_pow, Y]
    rw [hfm]
    apply C'.familyMonomial_mem_ideal
    have hb : (b : V →₀ ℕ) ∈ d x₀ L := by
      rw [hdx₀]
      exact b.2
    exact (Finset.mem_filter.mp hb).2
  have hψ' : g.psi w' ≤ c' + 2 * g.first * (1 / r) :=
    (g.psi_max_le hg.1 (vx x₀).nonneg (by positivity)).trans (by linarith [hψ x₀ hx₀])
  have hψ0 : 0 ≤ g.psi w' := g.psi_nonneg (hw20 x₀)
  calc (F.map (Φ.comp (RingHom.pi Th))).inv g ≤ ENNReal.ofReal (g.psi C'.w) :=
        (F.map (Φ.comp (RingHom.pi Th))).inv_le g hadm
    _ < ENNReal.ofReal cr :=
        ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨by simp only [C']; linarith, by linarith⟩

end UltraInv

end LargeCharacteristic

end

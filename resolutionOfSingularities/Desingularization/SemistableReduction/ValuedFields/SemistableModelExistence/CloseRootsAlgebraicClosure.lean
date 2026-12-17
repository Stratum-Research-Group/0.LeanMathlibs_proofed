import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.TaylorExpansionConditions
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion.Closeness
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

def Closure (w : Valuation Ω ℝ≥0) (x y : Ω) : Prop := w x ≤ 1 ∧ w (y - x) < 1

theorem closeness_le_one {x y : Ω} (h : Closure w x y) : w y ≤ 1 := by
  have : y = (y - x) + x := by ring
  rw [this]; exact (w.map_add _ _).trans (max_le h.2.le h.1)

theorem closeness_add {x y x' y' : Ω} (h : Closure w x y) (h' : Closure w x' y') : Closure w (x + x') (y + y') := by
  refine ⟨(w.map_add _ _).trans (max_le h.1 h'.1), ?_⟩
  rw [add_sub_add_comm]; exact (w.map_add _ _).trans_lt (max_lt h.2 h'.2)

theorem closeness_mul {x y x' y' : Ω} (h : Closure w x y) (h' : Closure w x' y') : Closure w (x * x') (y * y') := by
  refine ⟨by rw [map_mul]; exact mul_le_one' h.1 h'.1, ?_⟩
  have e : y * y' - x * x' = (y - x) * y' + x * (y' - x') := by ring
  rw [e]
  refine (w.map_add _ _).trans_lt (max_lt ?_ ?_)
  · rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left zero_le h.2 (closeness_le_one h')
  · rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right h.1 zero_le h'.2

theorem closeness_pow {x y : Ω} (h : Closure w x y) (n : ℕ) : Closure w (x ^ n) (y ^ n) := by
  induction n with
  | zero => exact ⟨by simp, by simp⟩
  | succ n ih => rw [pow_succ, pow_succ]; exact closeness_mul ih h

theorem sum_mem {ι : Type*} (s : Finset ι) (F G : ι → Ω) (h : ∀ i ∈ s, Closure w (F i) (G i)) :
    Closure w (∑ i ∈ s, F i) (∑ i ∈ s, G i) := by
  have := Finset.sum_induction (fun i => (F i, G i)) (fun z : Ω × Ω => Closure w z.1 z.2)
    (fun a b ha hb => closeness_add ha hb) ⟨by simp, by simp⟩ h
  simpa only [Prod.fst_sum, Prod.snd_sum] using this

theorem prod_mem {ι : Type*} (s : Finset ι) (F G : ι → Ω) (h : ∀ i ∈ s, Closure w (F i) (G i)) :
    Closure w (∏ i ∈ s, F i) (∏ i ∈ s, G i) := by
  have := Finset.prod_induction (fun i => (F i, G i)) (fun z : Ω × Ω => Closure w z.1 z.2)
    (fun a b ha hb => closeness_mul ha hb) ⟨by simp, by simp⟩ h
  simpa only [Prod.fst_prod, Prod.snd_prod] using this

theorem aeval_close {s : ℕ} {W W1 : Fin s → Ω}
    (hW : ∀ l, w (W l) ≤ 1) (hc : ∀ l, w (W1 l - W l) < 1) (P : MvPolynomial (Fin s) k)
    (hP : ∀ d, w (algebraMap k Ω (P.coeff d)) ≤ 1) :
    w (MvPolynomial.aeval W P) ≤ 1 ∧ w (MvPolynomial.aeval W1 P - MvPolynomial.aeval W P) < 1 := by
  have := sum_mem (w := w) P.support
    (fun d => algebraMap k Ω (P.coeff d) * ∏ i ∈ d.support, W i ^ d i)
    (fun d => algebraMap k Ω (P.coeff d) * ∏ i ∈ d.support, W1 i ^ d i)
    (fun d _ => closeness_mul ⟨hP d, by simp⟩ (prod_mem _ _ _ fun i _ => closeness_pow ⟨hW i, hc i⟩ _))
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  exact this

theorem residueIndependent_of_close {s : ℕ} {W W1 : Fin s → Ω}
    (hW : ∀ l, w (W l) ≤ 1) (hc : ∀ l, w (W1 l - W l) < 1) (h : IsResidueAlgIndependent k w W) :
    IsResidueAlgIndependent k w W1 := by
  intro P hP hP'
  have h0 := h P hP hP'
  obtain ⟨-, h2⟩ := aeval_close hW hc P (fun d => by simpa using hP d)
  have : MvPolynomial.aeval W1 P =
      MvPolynomial.aeval W P + (MvPolynomial.aeval W1 P - MvPolynomial.aeval W P) := by ring
  rw [this, Valuation.map_add_eq_of_lt_left, h0]
  rwa [h0]

theorem valuationIndependent_of_eq {m : ℕ} {x x' : Fin m → Ω} (h : ∀ i, w (x' i) = w (x i)) (hx : IsValueIndependent k w x) :
    IsValueIndependent k w x' := by
  refine ⟨fun i hi => hx.1 i ?_, fun a γ hγ ha => hx.2 a γ hγ ?_⟩
  · have := h i; rw [hi, map_zero] at this; exact (w.zero_iff).1 this.symm
  · simpa only [h] using ha

theorem isAlgebraic_of_isRoot {F : IntermediateField k Ω} {f : Polynomial Ω} (hf : ∀ n, f.coeff n ∈ F)
    (h0 : f ≠ 0) {c : Ω} (hc : f.eval c = 0) : IsAlgebraic F c := by
  obtain ⟨g, hg⟩ := (mem_lifts f).1 ((lifts_iff_coeff_lifts (f := algebraMap F Ω) f).2
    fun n => ⟨⟨_, hf n⟩, rfl⟩)
  refine ⟨g, ?_, ?_⟩
  · rintro rfl; simp at hg; exact h0 hg.symm
  · rw [aeval_def, eval₂_eq_eval_map, hg, hc]

noncomputable def algebraicClosure (F : IntermediateField k Ω) : IntermediateField k Ω :=
  (_root_.algebraicClosure F Ω).restrictScalars k

theorem mem_algebraicClosure {F : IntermediateField k Ω} {x : Ω} : x ∈ algebraicClosure F ↔ IsIntegral F x := Iff.rfl

theorem le_algebraicClosure (F : IntermediateField k Ω) : F ≤ algebraicClosure F := fun x hx =>
  mem_algebraicClosure.2 (isIntegral_algebraMap (R := F) (A := Ω) (x := ⟨x, hx⟩))

theorem mem_algebraicClosure_of_isRoot {F : IntermediateField k Ω} {f : Polynomial Ω} (hf : ∀ n, f.coeff n ∈ F)
    (h0 : f ≠ 0) {c : Ω} (hc : f.eval c = 0) : c ∈ algebraicClosure F :=
  mem_algebraicClosure.2 (isAlgebraic_of_isRoot hf h0 hc).isIntegral

theorem eval_mem {S : Type*} [SetLike S Ω] [SubringClass S Ω] {B : S} {f : Polynomial Ω}
    (hf : ∀ n, f.coeff n ∈ B) {x : Ω} (hx : x ∈ B) : f.eval x ∈ B := by
  rw [eval_eq_sum_range]; exact _root_.sum_mem fun n _ => mul_mem (hf n) (pow_mem hx n)

theorem eval_expand (R : Subalgebra (valuationRing k w) Ω) (Θ : R →ₐ[valuationRing k w] PowerSeries Ω) (T U : Ω) (N : ℕ)
    (Rp : Subalgebra (valuationRing k w) Ω) (hT : T ∈ Rp)
    (hrem : ∀ g : R, ∃ r ∈ Rp, (g : Ω) = (PowerSeries.trunc N (Θ g)).eval U + U ^ N * r)
    (φ : Polynomial R) : ∃ s ∈ Rp, (φ.map R.val.toRingHom).eval T =
      (PowerSeries.trunc N (φ.eval₂ Θ.toRingHom (PowerSeries.C T))).eval U + U ^ N * s := by
  induction φ using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨s1, hs1, e1⟩ := hp
    obtain ⟨s2, hs2, e2⟩ := hq
    refine ⟨s1 + s2, add_mem hs1 hs2, ?_⟩
    rw [Polynomial.map_add, eval_add, eval₂_add, map_add, eval_add, e1, e2]; ring
  | monomial n c =>
    obtain ⟨s, hs, e⟩ := hrem c
    refine ⟨s * T ^ n, mul_mem hs (pow_mem hT n), ?_⟩
    have h1 : ((Polynomial.monomial n c).map R.val.toRingHom).eval T = (c : Ω) * T ^ n := by simp
    rw [h1, eval₂_monomial, ← map_pow, PowerSeries.trunc_mul_C, eval_mul, eval_C, e]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring

theorem coeff_eval₂_mem (R : Subalgebra (valuationRing k w) Ω) (Θ : R →ₐ[valuationRing k w] PowerSeries Ω) (T : Ω)
    {S : Type*} [SetLike S Ω] [SubringClass S Ω] (B : S)
    (hT : T ∈ B) (hΘ : ∀ g n, PowerSeries.coeff n (Θ g) ∈ B) (φ : Polynomial R) (m : ℕ) :
    PowerSeries.coeff m (φ.eval₂ Θ.toRingHom (PowerSeries.C T)) ∈ B := by
  induction φ using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, map_add]; exact add_mem hp hq
  | monomial n c =>
    rw [eval₂_monomial, ← map_pow, PowerSeries.coeff_mul_C]
    exact mul_mem (hΘ c m) (pow_mem hT n)

theorem coeff_trunc_mem {S : Type*} [SetLike S Ω] [SubringClass S Ω] {B : S} {F : PowerSeries Ω}
    (hF : ∀ m, PowerSeries.coeff m F ∈ B) (N m : ℕ) : (PowerSeries.trunc N F).coeff m ∈ B := by
  rw [PowerSeries.coeff_trunc]; split_ifs
  · exact hF m
  · exact zero_mem B

theorem eval_trunc_two (F : PowerSeries Ω) (U : Ω) :
    (PowerSeries.trunc 2 F).eval U = PowerSeries.coeff 0 F + PowerSeries.coeff 1 F * U := by
  have : PowerSeries.trunc 2 F =
      Polynomial.C (PowerSeries.coeff 0 F) + Polynomial.C (PowerSeries.coeff 1 F) * X := by
    ext m; rw [PowerSeries.coeff_trunc]
    rcases m with _ | _ | m <;> simp [coeff_C, coeff_X]
  rw [this]; simp

theorem exponent_le_count {l : IntermediateField k Ω} {U : Ω} {ψ : Polynomial Ω} :
    potential w l U ψ ≤ count ψ (fun τ => w τ ≤ w U) := by
  classical
  unfold potential count
  refine Multiset.card_le_card (Multiset.monotone_filter_right _ fun τ hτ => ?_)
  have h0 := hτ 0 l.zero_mem
  rw [sub_zero] at h0
  have : τ = U - (U - τ) := by ring
  rw [this]; exact (w.map_sub _ _).trans (max_le le_rfl h0.le)

theorem count_prod {ι : Type*} (s : Finset ι) (g : ι → Polynomial Ω) (h : ∀ i ∈ s, g i ≠ 0) (P : Ω → Prop) :
    count (∏ i ∈ s, g i) P = ∑ i ∈ s, count (g i) P := by
  classical
  unfold count
  rw [Polynomial.roots_prod g s (Finset.prod_ne_zero_iff.2 h), Multiset.filter_bind, Multiset.card_bind]
  rfl

theorem count_le_of_dvd {f g : Polynomial Ω} (h : f ∣ g) (hg : g ≠ 0) (P : Ω → Prop) : count f P ≤ count g P := by
  classical
  unfold count
  exact Multiset.card_le_card (Multiset.filter_le_filter _ (Polynomial.roots.le_of_dvd hg h))

theorem prod_image_dvd {ι : Type*} [DecidableEq (Polynomial Ω)] (s : Finset ι) (g : ι → Polynomial Ω) :
    ∏ P ∈ s.image g, P ∣ ∏ i ∈ s, g i := by
  refine (Finset.prod_dvd_prod_of_dvd _ _ fun b hb => dvd_pow_self b ?_).trans
    (Finset.prod_comp (fun P : Polynomial Ω => P) g).symm.dvd
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
  exact (Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha, rfl⟩⟩ :
    0 < (s.filter fun a' => g a' = g a).card).ne'

theorem le_one_of_close {x y : Ω} (hx : w x ≤ 1) (h : w (y - x) ≤ 1) : w y ≤ 1 := by
  have : y = (y - x) + x := by ring
  rw [this]; exact (w.map_add _ _).trans (max_le h hx)

section
variable {l : IntermediateField k Ω} (S : MonomialChart w l) (i : S.Index)

theorem update_self (z : Ω) : update S i z (some i) = z := by simp [update]

theorem update_ne (z : Ω) {j : S.Index} (h : j ≠ i) : update S i z (some j) = S.parameter j := by simp [update, h]

theorem update_none (z : Ω) : update S i z none = centerCoordinateAt S i z := by simp [update]

theorem basePoint_eq : S.x0 = algebraMap k Ω S.π / ∏ j, S.x j := by
  rw [← S.prod_eq, mul_div_assoc, div_self (Finset.prod_ne_zero_iff.2 fun j _ => S.valIndep.1 j), mul_one]

theorem basePointAt_mem (F : IntermediateField k Ω) (w₀ : Ω) (hw : w₀ ∈ F) (ht : ∀ j, j ≠ i → S.parameter j ∈ F) :
    centerCoordinateAt S i w₀ ∈ F := by
  rcases i with ii | ii
  · show algebraMap k Ω S.π / (w₀ * ∏ j ∈ Finset.univ.erase ii, S.x j) ∈ F
    refine div_mem (F.algebraMap_mem _) (mul_mem hw (_root_.prod_mem fun j hj => ?_))
    exact ht (Sum.inl j) fun h => Finset.ne_of_mem_erase hj (Sum.inl_injective h)
  · show S.x0 ∈ F
    rw [basePoint_eq]
    exact div_mem (F.algebraMap_mem _) (_root_.prod_mem fun j _ => ht (Sum.inl j) Sum.inl_ne_inr)

theorem basePointAt_norm (w₀ : Ω) (h : w (valuationAt S i w₀) = w (S.valuation i)) : w (centerCoordinateAt S i w₀) = w S.x0 := by
  rcases i with ii | ii
  · have hE : ∏ j ∈ Finset.univ.erase ii, S.x j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => S.valIndep.1 j
    have hxi : S.x ii ≠ 0 := S.valIndep.1 ii
    have hπ : algebraMap k Ω S.π = S.x0 * (S.x ii * ∏ j ∈ Finset.univ.erase ii, S.x j) := by
      rw [Finset.mul_prod_erase _ _ (Finset.mem_univ ii)]; exact S.prod_eq.symm
    have hw0 : w w₀ = w (S.x ii) := h
    show w (algebraMap k Ω S.π / (w₀ * ∏ j ∈ Finset.univ.erase ii, S.x j)) = w S.x0
    have hne : w (S.x ii) * w (∏ j ∈ Finset.univ.erase ii, S.x j) ≠ 0 :=
      mul_ne_zero ((w.ne_zero_iff).2 hxi) ((w.ne_zero_iff).2 hE)
    rw [hπ, map_div₀, map_mul, map_mul, map_mul, hw0, mul_div_assoc, div_self hne, mul_one]
  · rfl

theorem update_mem {P : Ω → Prop} (z : Ω) (hz : P z) (ht : ∀ j, j ≠ i → P (S.parameter j)) (h0 : P (centerCoordinateAt S i z))
    (o : Option S.Index) : P (update S i z o) := by
  rcases o with _ | j
  · rw [update_none]; exact h0
  rcases eq_or_ne j i with rfl | h
  · rw [update_self]; exact hz
  · rw [update_ne S i z h]; exact ht j h

theorem valuation_spec (w₀ : Ω) (δ : ℝ≥0) (hδ : δ ≤ 1) (h : w (S.parameter i - w₀) < w (S.valuation i) * δ) :
    w (valuationAt S i w₀) = w (S.valuation i) ∧ 0 < w (S.valuation i) ∧ w (S.valuation i) ≤ 1 := by
  rcases i with j0 | j0
  · have hx := S.x_mem j0
    have hx0 : 0 < w (S.x j0) := (w.pos_iff).2 (S.valIndep.1 j0)
    have h' : w (S.x j0 - w₀) < w (S.x j0) * δ := h
    have h1 : w (w₀ - S.x j0) < w (S.x j0) := by
      rw [w.map_sub_swap]; exact h'.trans_le (mul_le_of_le_one_right zero_le hδ)
    exact ⟨w.map_eq_of_sub_lt h1, hx0, hx.2.le⟩
  · simp [valuationAt, MonomialChart.valuation]

theorem valuationAt_inl (w₀ : Ω) (j0 : Fin S.r) (h : i = Sum.inl j0) : valuationAt S i w₀ = w₀ ∧ S.valuation i = S.x j0 := by
  subst h; exact ⟨rfl, rfl⟩

theorem exists_lift {G : Polynomial Ω} (hG : ∀ n, G.coeff n ∈ S.base) :
    ∃ Gt : (MvPolynomial (Option S.Index) (valuationRing k w))[X], specialization Gt (translatedCoordinate S) = G := by
  have hrange : Set.range (translatedCoordinate S) = insert S.x0 (Set.range S.parameter) := by
    ext z; constructor
    · rintro ⟨o, rfl⟩
      rcases o with _ | j
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨j, rfl⟩
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some j, rfl⟩
  have hB : S.base = (MvPolynomial.aeval (translatedCoordinate S)).range := by
    rw [MonomialChart.base, ← hrange, Algebra.adjoin_range_eq_range_aeval]
  obtain ⟨Gt, hGt⟩ := (mem_lifts G).1 ((lifts_iff_coeff_lifts
    (f := (MvPolynomial.aeval (R := valuationRing k w) (translatedCoordinate S)).toRingHom) G).2 fun n => by
      have h := hG n
      rw [hB] at h
      obtain ⟨P, hP⟩ := h
      exact ⟨P, hP⟩)
  exact ⟨Gt, hGt⟩

end

end Desingularization.SemistableReduction.RegularModels.ChartExpansion.Closeness

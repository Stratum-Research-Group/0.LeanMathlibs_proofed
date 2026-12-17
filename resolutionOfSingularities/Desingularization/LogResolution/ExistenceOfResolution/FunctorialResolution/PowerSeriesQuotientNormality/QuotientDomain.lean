import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.OrderInequalities
import Mathlib.RingTheory.Ideal.Quotient.Operations
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.QuotientDomain
section

open MvPowerSeries

variable {A : Type*} [CommRing A] {n : ℕ}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo (ξ : A) (k : ℕ) (f : MvPowerSeries (Fin n) A) : MvPowerSeries (Fin n) (A ⧸ Ideal.span {ξ}) :=
  MvPowerSeries.map (Ideal.Quotient.mk (Ideal.span {ξ})) (homogeneousComponent k f)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.coeff_initialFormModulo (ξ : A) (k : ℕ) (f : MvPowerSeries (Fin n) A) (d : Fin n →₀ ℕ) :
    coeff d (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ k f) = if Finsupp.degree d = k then Ideal.Quotient.mk _ (coeff d f) else 0 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo, coeff_map, coeff_homogeneousComponent]
  split_ifs <;> simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo_add (ξ : A) (k : ℕ) (f g : MvPowerSeries (Fin n) A) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ k (f + g) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ k f + _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ k g := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo, map_add]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo_sub (ξ : A) (k : ℕ) (f g : MvPowerSeries (Fin n) A) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ k (f - g) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ k f - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ k g := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo, map_sub]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo_of_lt_order (ξ : A) {f : MvPowerSeries (Fin n) A} {k : ℕ} (h : (k : ℕ∞) < f.order) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ k f = 0 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo, homogeneousComponent_of_lt_order_eq_zero h, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.homogeneousComponent_zero_eq_C (F : MvPowerSeries (Fin n) A) :
    homogeneousComponent 0 F = C (constantCoeff F) := by
  classical
  ext d
  rw [coeff_homogeneousComponent, coeff_C]
  by_cases hd : d = 0
  · subst hd; simp
  · rw [if_neg (fun h => hd ((Finsupp.degree_eq_zero_iff d).1 h)), if_neg hd]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo_mul (ξ : A) {f g : MvPowerSeries (Fin n) A} {i j : ℕ} (hf : (i : ℕ∞) ≤ f.order) (hg : (j : ℕ∞) ≤ g.order) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ (i + j) (f * g) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ i f * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ j g := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo, homogeneousComponent_mul_of_le_order hf hg, map_mul]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo_mul_left_eq_zero {ξ : A} {F h : MvPowerSeries (Fin n) A} (hF : constantCoeff F = ξ) {k : ℕ}
    (hk : (k : ℕ∞) ≤ h.order) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ k (F * h) = 0 := by
  have e := homogeneousComponent_mul_of_le_order (f := F) (g := h) (p := 0) (q := k) zero_le hk
  rw [zero_add] at e
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo, e, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.homogeneousComponent_zero_eq_C, map_C, hF,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton ξ)), map_zero, zero_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.exists_of_initialFormModulo_eq_zero {ξ : A} {F g : MvPowerSeries (Fin n) A} (hF : constantCoeff F = ξ) {k : ℕ}
    (hk : (k : ℕ∞) ≤ g.order) (h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ k g = 0) : ∃ q, ((k + 1 : ℕ) : ℕ∞) ≤ (g - F * q).order := by
  classical
  have hdiv : ∀ d : Fin n →₀ ℕ, Finsupp.degree d = k → ∃ c, coeff d g = ξ * c := by
    intro d hd
    have := congrArg (coeff d) h0
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.coeff_initialFormModulo, if_pos hd, map_zero, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at this
    exact this
  let q : MvPowerSeries (Fin n) A := fun d => if hd : Finsupp.degree d = k then Classical.choose (hdiv d hd) else 0
  have hq : ∀ d, coeff d q = if hd : Finsupp.degree d = k then Classical.choose (hdiv d hd) else 0 := fun d => rfl
  have hqo : (k : ℕ∞) ≤ q.order := nat_le_order fun d hd => by rw [hq, dif_neg (Nat.ne_of_lt hd)]
  refine ⟨q, nat_le_order fun d hd => ?_⟩
  rw [map_sub]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hd with h | h
  · rw [coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.2 h) hk),
      coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.2 h) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.le_order_mul_left_of_le_order hqo)), sub_zero]
  · have e := homogeneousComponent_mul_of_le_order (f := F) (g := q) (p := 0) (q := k) zero_le hqo
    rw [zero_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.homogeneousComponent_zero_eq_C, hF] at e
    have e2 : coeff d (F * q) = coeff d (homogeneousComponent k (F * q)) := by
      rw [coeff_homogeneousComponent, if_pos h]
    rw [e2, e, coeff_C_mul, coeff_homogeneousComponent, if_pos h, hq, dif_pos h,
      ← Classical.choose_spec (hdiv d h), sub_self]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo_eq_zero_of_le_order_sub_mul [IsDomain A] {ξ : A} {F g q : MvPowerSeries (Fin n) A} (hF : constantCoeff F = ξ) (hξ : ξ ≠ 0)
    {k : ℕ} (hk : (k : ℕ∞) ≤ g.order) (hq : ((k + 1 : ℕ) : ℕ∞) ≤ (g - F * q).order) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ k g = 0 := by
  have h1 : (k : ℕ∞) ≤ (F * q).order := by
    have e : F * q = g - (g - F * q) := by ring
    rw [e]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.le_order_sub_of_le_order hk (le_trans (by exact_mod_cast Nat.le_succ k) hq)
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.le_order_of_le_order_mul (by rw [hF]; exact hξ) h1
  have e : g = (g - F * q) + F * q := by ring
  rw [e, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo_of_lt_order ξ (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) hq), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo_mul_left_eq_zero hF h2, zero_add]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HasOrderAtLeast (F : MvPowerSeries (Fin n) A) (k : ℕ) (x : MvPowerSeries (Fin n) A ⧸ Ideal.span {F}) : Prop :=
  ∃ f, Ideal.Quotient.mk _ f = x ∧ (k : ℕ∞) ≤ f.order

variable {F : MvPowerSeries (Fin n) A}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.hasOrderAtLeast_order_zero (x : MvPowerSeries (Fin n) A ⧸ Ideal.span {F}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HasOrderAtLeast F 0 x := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨f, rfl, zero_le⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.hasOrderAtLeast_of_eq_zero (k : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HasOrderAtLeast F k 0 := ⟨0, map_zero _, by simp⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HasOrderAtLeast.mono {k l : ℕ} {x} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HasOrderAtLeast F l x) (hkl : k ≤ l) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HasOrderAtLeast F k x := by
  obtain ⟨f, rfl, hf⟩ := h
  exact ⟨f, rfl, le_trans (by exact_mod_cast hkl) hf⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HasOrderAtLeast.sub {k : ℕ} {x y} (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HasOrderAtLeast F k x) (hy : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HasOrderAtLeast F k y) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HasOrderAtLeast F k (x - y) := by
  obtain ⟨f, rfl, hf⟩ := hx
  obtain ⟨g, rfl, hg⟩ := hy
  exact ⟨f - g, map_sub _ _ _, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.le_order_sub_of_le_order hf hg⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HasOrderAtLeast.mul {k l : ℕ} {x y} (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HasOrderAtLeast F k x) (hy : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HasOrderAtLeast F l y) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HasOrderAtLeast F (k + l) (x * y) := by
  obtain ⟨f, rfl, hf⟩ := hx
  obtain ⟨g, rfl, hg⟩ := hy
  exact ⟨f * g, map_mul _ _ _, le_trans (by push_cast; exact add_le_add hf hg) le_order_mul⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HasOrderAtLeast.mul_left {k : ℕ} {x} (y) (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HasOrderAtLeast F k x) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HasOrderAtLeast F k (y * x) := by
  simpa using (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.hasOrderAtLeast_order_zero y).mul hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.hasOrderAtLeast_mk_iff {k : ℕ} {f : MvPowerSeries (Fin n) A} :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HasOrderAtLeast F k (Ideal.Quotient.mk _ f) ↔ ∃ q, (k : ℕ∞) ≤ (f - F * q).order := by
  constructor
  · rintro ⟨g, hg, hk⟩
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hg
    obtain ⟨q, hq⟩ := hg
    refine ⟨-q, ?_⟩
    have e : f - F * -q = g := by
      have e0 : f - F * -q = f + q * F := by ring
      rw [e0, hq]; ring
    rw [e]; exact hk
  · rintro ⟨q, hq⟩
    refine ⟨f - F * q, ?_, hq⟩
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton']
    exact ⟨-q, by ring⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.eq_zero_of_forall_hasOrderAtLeast [IsDomain A] (hF0 : constantCoeff F ≠ 0) {x : MvPowerSeries (Fin n) A ⧸ Ideal.span {F}}
    (h : ∀ k, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HasOrderAtLeast F k x) : x = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.dvd_of_forall_le_order_sub_mul hF0 fun N => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.hasOrderAtLeast_mk_iff.1 (h N)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.hasOrderAtLeast_succ_iff [IsDomain A] {ξ : A} (hF : constantCoeff F = ξ) (hξ : ξ ≠ 0) {k : ℕ} {f : MvPowerSeries (Fin n) A}
    (hk : (k : ℕ∞) ≤ f.order) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HasOrderAtLeast F (k + 1) (Ideal.Quotient.mk _ f) ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ k f = 0 := by
  constructor
  · intro h
    obtain ⟨q, hq⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.hasOrderAtLeast_mk_iff.1 h
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo_eq_zero_of_le_order_sub_mul hF hξ hk hq
  · intro h
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.hasOrderAtLeast_mk_iff.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.exists_of_initialFormModulo_eq_zero hF hk h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.exists_exact_representative [IsDomain A] {ξ : A} (hF : constantCoeff F = ξ) (hξ : ξ ≠ 0)
    {x : MvPowerSeries (Fin n) A ⧸ Ideal.span {F}} (hx : x ≠ 0) :
    ∃ (e : ℕ) (f : MvPowerSeries (Fin n) A), Ideal.Quotient.mk _ f = x ∧ (e : ℕ∞) ≤ f.order ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ e f ≠ 0 := by
  classical
  have hex : ∃ k, ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HasOrderAtLeast F k x := by
    by_contra h
    push Not at h
    exact hx (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.eq_zero_of_forall_hasOrderAtLeast (by rw [hF]; exact hξ) h)
  let k0 := Nat.find hex
  have hk0 : ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HasOrderAtLeast F k0 x := Nat.find_spec hex
  have hpos : k0 ≠ 0 := fun h => hk0 (h ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.hasOrderAtLeast_order_zero x)
  obtain ⟨f, hf, hord⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HasOrderAtLeast F (k0 - 1) x := by
    by_contra h
    exact Nat.find_min hex (by omega : k0 - 1 < k0) h
  refine ⟨k0 - 1, f, hf, hord, fun h0 => hk0 ?_⟩
  have := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.hasOrderAtLeast_succ_iff hF hξ hord).2 h0
  rw [hf, Nat.sub_add_cancel (Nat.pos_of_ne_zero hpos)] at this
  exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.isDomain_quotient_span [IsDomain A] {ξ : A} (hF : constantCoeff F = ξ) (hξ : ξ ≠ 0) [IsDomain (A ⧸ Ideal.span {ξ})] :
    IsDomain (MvPowerSeries (Fin n) A ⧸ Ideal.span {F}) := by
  have hnt : Nontrivial (MvPowerSeries (Fin n) A ⧸ Ideal.span {F}) := by
    refine ⟨⟨1, 0, fun h => ?_⟩⟩
    have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HasOrderAtLeast F 1 (Ideal.Quotient.mk (Ideal.span {F}) 1) := by rw [map_one, h]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.hasOrderAtLeast_of_eq_zero 1
    have := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.hasOrderAtLeast_succ_iff (k := 0) hF hξ zero_le).1 h1
    have h2 := congrArg (coeff 0) this
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.coeff_initialFormModulo, if_pos (by simp)] at h2
    simp at h2
  have hnz : NoZeroDivisors (MvPowerSeries (Fin n) A ⧸ Ideal.span {F}) := by
    refine ⟨fun {x y} hxy => ?_⟩
    by_contra hne
    push Not at hne
    obtain ⟨d, f, rfl, hfo, hfi⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.exists_exact_representative hF hξ hne.1
    obtain ⟨e, g, rfl, hgo, hgi⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.exists_exact_representative hF hξ hne.2
    have hi : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ (d + e) (f * g) ≠ 0 := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo_mul ξ hfo hgo]; exact mul_ne_zero hfi hgi
    apply hi
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.hasOrderAtLeast_succ_iff hF hξ (le_trans (by push_cast; exact add_le_add hfo hgo) le_order_mul), map_mul, hxy]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.hasOrderAtLeast_of_eq_zero _
  exact NoZeroDivisors.to_isDomain _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.QuotientDomain

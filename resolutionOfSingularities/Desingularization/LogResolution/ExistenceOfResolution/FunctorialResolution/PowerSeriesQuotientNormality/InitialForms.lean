import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.OrderInequalities
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.QuotientDomain
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.InitialForms
section

open MvPowerSeries

variable {A : Type*} [CommRing A] {n : ℕ}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.HomogeneousCompletelyIntegrallyClosed (K : Type*) [CommRing K] (n : ℕ) : Prop :=
  ∀ (P Q C : MvPowerSeries (Fin n) K) (e d γ : ℕ), P.IsHomogeneous e → Q.IsHomogeneous d → C.IsHomogeneous γ →
    P ≠ 0 → Q ≠ 0 → C ≠ 0 →
    (∀ k : ℕ, ∃ (W : MvPowerSeries (Fin n) K) (ρ : ℕ), W.IsHomogeneous ρ ∧ C * P ^ k = Q ^ k * W) → Q ∣ P

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo_isHomogeneous (ξ : A) (k : ℕ) (f : MvPowerSeries (Fin n) A) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ k f).IsHomogeneous k := by
  intro d hd
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.coeff_initialFormModulo] at hd
  split_ifs at hd with h
  · rw [← h, Finsupp.degree_eq_weight_one]; rfl
  · exact absurd rfl hd

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.le_order_of_isHomogeneous {K : Type*} [CommRing K] {P : MvPowerSeries (Fin n) K} {e : ℕ}
    (hP : P.IsHomogeneous e) : (e : ℕ∞) ≤ P.order :=
  nat_le_order fun d hd => by
    by_contra h
    have h2 : Finsupp.degree d = e := by rw [Finsupp.degree_eq_weight_one]; exact hP h
    omega

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.order_eq_of_isHomogeneous {K : Type*} [CommRing K] {P : MvPowerSeries (Fin n) K} {e : ℕ}
    (hP : P.IsHomogeneous e) (h0 : P ≠ 0) : P.order = e := by
  refine le_antisymm ?_ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.le_order_of_isHomogeneous hP)
  obtain ⟨d, hd⟩ : ∃ d, coeff d P ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (MvPowerSeries.ext h)
  have h2 : Finsupp.degree d = e := by rw [Finsupp.degree_eq_weight_one]; exact hP hd
  rw [← h2]
  exact order_le hd

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.le_order_pow_of_le_order {f : MvPowerSeries (Fin n) A} {e : ℕ} (hf : (e : ℕ∞) ≤ f.order) (k : ℕ) :
    ((k * e : ℕ) : ℕ∞) ≤ (f ^ k).order := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    refine le_trans ?_ le_order_mul
    push_cast at ih ⊢
    rw [add_mul, one_mul]
    exact add_le_add ih hf

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo_pow (ξ : A) {f : MvPowerSeries (Fin n) A} {e : ℕ} (hf : (e : ℕ∞) ≤ f.order) (k : ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ (k * e) (f ^ k) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ e f ^ k := by
  induction k with
  | zero =>
    simp only [zero_mul, pow_zero]
    ext d
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.coeff_initialFormModulo]
    split_ifs with h
    · rw [(Finsupp.degree_eq_zero_iff d).1 h]; simp
    · rw [coeff_one, if_neg (fun h' => h (by rw [h']; simp))]
  | succ k ih =>
    rw [pow_succ, pow_succ, add_mul, one_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo_mul ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.le_order_pow_of_le_order hf k) hf, ih]

variable {F : MvPowerSeries (Fin n) A}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.exact_representative_unique [IsDomain A] {ξ : A} (hF : constantCoeff F = ξ) (hξ : ξ ≠ 0) {f g : MvPowerSeries (Fin n) A}
    (hfg : Ideal.Quotient.mk (Ideal.span {F}) f = Ideal.Quotient.mk _ g) {e1 e2 : ℕ} (hf : (e1 : ℕ∞) ≤ f.order)
    (hf0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ e1 f ≠ 0) (hg : (e2 : ℕ∞) ≤ g.order) (hg0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ e2 g ≠ 0) : e1 = e2 ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ e1 f = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo ξ e2 g := by
  have h12 : e1 = e2 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · apply hf0
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.hasOrderAtLeast_succ_iff hF hξ hf, hfg]
      exact ⟨g, rfl, le_trans (by exact_mod_cast h) hg⟩
    · apply hg0
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.hasOrderAtLeast_succ_iff hF hξ hg, ← hfg]
      exact ⟨f, rfl, le_trans (by exact_mod_cast h) hf⟩
  subst h12
  refine ⟨rfl, ?_⟩
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hfg
  obtain ⟨q, hq⟩ := hfg
  have hq' : f = g + F * q := by rw [← sub_eq_iff_eq_add', ← hq, mul_comm]
  have h1 : (e1 : ℕ∞) ≤ (F * q).order := by
    have : F * q = f - g := by rw [hq', add_sub_cancel_left]
    rw [this]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.le_order_sub_of_le_order hf hg
  rw [hq', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo_add, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.initialFormModulo_mul_left_eq_zero hF (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.le_order_of_le_order_mul (by rw [hF]; exact hξ) h1), add_zero]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.InitialForms

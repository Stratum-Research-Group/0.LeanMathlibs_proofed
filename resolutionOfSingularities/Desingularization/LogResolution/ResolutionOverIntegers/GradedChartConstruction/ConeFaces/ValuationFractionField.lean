import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ConeFaces.ToricNormalityDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality
namespace AddValuationExtension

theorem exists_addValuation_eq_on_subring (K : Type*) [Field K] (R : Subring K)
    (hK : ∀ x : K, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x = a / b)
    (v : K → WithTop ℤ) (hv : ∀ f ∈ R, ∀ g ∈ R, v (f * g) = v f + v g ∧ min (v f) (v g) ≤ v (f + g))
    (h0 : ∀ f ∈ R, v f = ⊤ ↔ f = 0) : ∃ w : AddValuation K (WithTop ℤ), ∀ f ∈ R, w f = v f := by
  classical
  choose a ha b hb hb0 hab using hK
  have hfin : ∀ c ∈ R, c ≠ 0 → v c ≠ ⊤ := fun c hc hc0 h => hc0 ((h0 c hc).1 h)
  have hv1 : v 1 = 0 := by
    have h1 := (hv 1 R.one_mem 1 R.one_mem).1
    rw [mul_one] at h1
    have hne : v 1 ≠ ⊤ := hfin 1 R.one_mem one_ne_zero
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hne
    rw [← hn] at h1 ⊢
    have : n = n + n := by exact_mod_cast h1
    have : n = 0 := by omega
    simp [this]
  let w : K → WithTop ℤ := fun x => v (a x) + (((-(v (b x)).untop (hfin _ (hb x) (hb0 x)) : ℤ)) : WithTop ℤ)
  have hw : ∀ x, w x + v (b x) = v (a x) := by
    intro x
    have hn := WithTop.coe_untop (v (b x)) (hfin _ (hb x) (hb0 x))
    simp only [w]
    rw [add_assoc]
    conv_lhs => arg 2; arg 2; rw [← hn]
    rw [← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero, add_zero]
  have key : ∀ x, ∀ c ∈ R, ∀ d ∈ R, d ≠ 0 → x = c / d → w x + v d = v c := by
    intro x c hc d hd hd0 hx
    have hcross : a x * d = c * b x := by
      have e1 : a x / b x = c / d := (hab x).symm.trans hx
      rwa [div_eq_div_iff (hb0 x) hd0] at e1
    have h2 : v (a x) + v d = v c + v (b x) := by
      rw [← (hv _ (ha x) _ hd).1, ← (hv _ hc _ (hb x)).1, hcross]
    apply WithTop.add_right_cancel (hfin _ (hb x) (hb0 x))
    rw [add_right_comm, hw, h2]
  have hwR : ∀ f ∈ R, w f = v f := by
    intro f hf
    have := key f f hf 1 R.one_mem one_ne_zero (div_one f).symm
    rwa [hv1, add_zero] at this
  refine ⟨AddValuation.of w ?_ ?_ ?_ ?_, fun f hf => hwR f hf⟩
  · rw [hwR 0 R.zero_mem]; exact (h0 0 R.zero_mem).2 rfl
  · rw [hwR 1 R.one_mem, hv1]
  · intro x y
    have hbd : b x * b y ≠ 0 := mul_ne_zero (hb0 x) (hb0 y)
    have hbdR : b x * b y ∈ R := R.mul_mem (hb x) (hb y)
    have hsum : x + y = (a x * b y + a y * b x) / (b x * b y) := by
      conv_lhs => rw [hab x, hab y]
      rw [div_add_div _ _ (hb0 x) (hb0 y)]; ring
    have k := key (x + y) _ (R.add_mem (R.mul_mem (ha x) (hb y)) (R.mul_mem (ha y) (hb x))) _ hbdR hbd hsum
    have hs : v (b x * b y) ≠ ⊤ := hfin _ hbdR hbd
    rw [← WithTop.add_le_add_iff_right hs, k, (hv _ (hb x) _ (hb y)).1]
    refine le_trans ?_ (hv _ (R.mul_mem (ha x) (hb y)) _ (R.mul_mem (ha y) (hb x))).2
    rw [(hv _ (ha x) _ (hb y)).1, (hv _ (ha y) _ (hb x)).1, ← hw x, ← hw y, add_assoc (w x), add_assoc (w y),
      add_comm (v (b y)) (v (b x)), min_add_add_right]
  · intro x y
    have hbd : b x * b y ≠ 0 := mul_ne_zero (hb0 x) (hb0 y)
    have hbdR : b x * b y ∈ R := R.mul_mem (hb x) (hb y)
    have hprod : x * y = (a x * a y) / (b x * b y) := by
      conv_lhs => rw [hab x, hab y]
      rw [div_mul_div_comm]
    have k := key (x * y) _ (R.mul_mem (ha x) (ha y)) _ hbdR hbd hprod
    have hs : v (b x * b y) ≠ ⊤ := hfin _ hbdR hbd
    apply WithTop.add_right_cancel hs
    rw [k, (hv _ (hb x) _ (hb y)).1, (hv _ (ha x) _ (ha y)).1, ← hw x, ← hw y]
    ac_rfl

end AddValuationExtension

universe u in
theorem valuationExtendsToFractionField : ValuationExtendsToFractionField.{u} := by
  intro K _ R hK v hv h0
  exact AddValuationExtension.exists_addValuation_eq_on_subring K R hK v hv h0

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality

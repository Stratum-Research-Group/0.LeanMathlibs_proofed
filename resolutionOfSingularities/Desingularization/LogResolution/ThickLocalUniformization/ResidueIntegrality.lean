import Desingularization.LogResolution.ThickLocalUniformization.CoordinateSystemDefs
open scoped NNReal
open Polynomial

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.CenterLocalizationPSpan
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

def valueLtOneIdeal : Ideal w.integer where
  carrier := {x | w (x : Ω) < 1}
  add_mem' := fun {a b} ha hb => lt_of_le_of_lt (w.map_add _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' := fun c x hx => by
    show w ((c : Ω) * x) < 1
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' c.2) hx

noncomputable def residueMap (R : Subring Ω) (h : R ≤ w.integer) : R →+* w.integer ⧸ valueLtOneIdeal w :=
  (Ideal.Quotient.mk _).comp (Subring.inclusion h)

theorem eval₂_residueMap_eq_zero_iff (R : Subring Ω) (h : R ≤ w.integer) (G : R[X]) (f : w.integer) :
    G.eval₂ (residueMap w R h) (Ideal.Quotient.mk _ f) = 0 ↔ w ((G.map R.subtype).eval (f : Ω)) < 1 := by
  have e1 : G.eval₂ (residueMap w R h) (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ (G.eval₂ (Subring.inclusion h) f) :=
    (hom_eval₂ _ _ _ _).symm
  have e2 : ((G.eval₂ (Subring.inclusion h) f : w.integer) : Ω) = (G.map R.subtype).eval (f : Ω) := by
    rw [eval_map]; exact hom_eval₂ G (Subring.inclusion h) w.integer.subtype f
  rw [e1, Ideal.Quotient.eq_zero_iff_mem, ← e2]; rfl

theorem isResidueIntegral_iff (R : Subring Ω) (h : R ≤ w.integer) (f : w.integer) :
    IsResidueIntegral w R f ↔ (residueMap w R h).IsIntegralElem (Ideal.Quotient.mk _ f) := by
  constructor
  · rintro ⟨G, hm, hc, hG⟩
    have hl : G ∈ lifts R.subtype := (lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, hc n⟩, rfl⟩
    obtain ⟨G', rfl, -, hm'⟩ := lifts_and_natDegree_eq_and_monic hl hm
    exact ⟨G', hm', (eval₂_residueMap_eq_zero_iff w R h G' f).2 hG⟩
  · rintro ⟨G, hm, hG⟩
    exact ⟨G.map R.subtype, hm.map _, fun i => by rw [coeff_map]; exact (G.coeff i).2, (eval₂_residueMap_eq_zero_iff w R h G f).1 hG⟩

theorem isResidueIntegralOfTower : IsResidueIntegralOfTower.{u} := by
  intro Ω _ w Kf L R T hR hT hcl hL hτ f hf hf1
  have hR' : R ≤ w.integer := hR
  have hT' : T ≤ w.integer := hT
  obtain ⟨l, hl, hfl⟩ := hcl f hf 1 one_pos
  have hl1 : w l ≤ 1 := by
    rw [show l = f - (f - l) by ring]
    exact le_trans (w.map_sub _ _) (max_le hf1 hfl.le)
  let _ := (residueMap w R hR').toAlgebra
  have h1 : ∀ τ : T, IsIntegral R (residueMap w T hT' τ) := fun τ => by
    rcases hτ τ τ.2 with ⟨ρ, hρ, h⟩ | h
    · have : residueMap w T hT' τ = algebraMap R _ ⟨ρ, hρ⟩ := Ideal.Quotient.eq.2 h
      rw [this]; exact isIntegral_algebraMap
    · exact (isResidueIntegral_iff w R hR' ⟨τ, hT' τ.2⟩).1 h
  obtain ⟨G, hm, hG⟩ := (isResidueIntegral_iff w T hT' ⟨l, hl1⟩).1 (hL l hl hl1)
  let φ : T →+* integralClosure R (w.integer ⧸ valueLtOneIdeal w) := (residueMap w T hT').codRestrict _ h1
  have h2 : IsIntegral (integralClosure R (w.integer ⧸ valueLtOneIdeal w)) (Ideal.Quotient.mk (valueLtOneIdeal w) ⟨l, hl1⟩) :=
    ⟨G.map φ, hm.map _, by rw [eval₂_map]; exact hG⟩
  have h3 : IsIntegral R (Ideal.Quotient.mk (valueLtOneIdeal w) ⟨l, hl1⟩) := isIntegral_trans _ h2
  have e : Ideal.Quotient.mk (valueLtOneIdeal w) ⟨f, hf1⟩ = Ideal.Quotient.mk (valueLtOneIdeal w) ⟨l, hl1⟩ := Ideal.Quotient.eq.2 hfl
  exact (isResidueIntegral_iff w R hR' ⟨f, hf1⟩).2 (e ▸ h3)

end Desingularization.LogResolution.ThickLocalUniformization.CenterLocalizationPSpan

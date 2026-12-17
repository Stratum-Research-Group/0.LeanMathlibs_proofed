import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.FaceLatticeConditions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.MonomialTerm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.MonomialResidues
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

section
variable {B : Subfield g.Eb} {L : DiscreteSubfieldOver g B} {r m : ℕ} {t : Fin m → Fin r → g.Ebˣ}

theorem mul_mem_monomials {q q' : L.E × (Fin r → ℤ)} (hq : q ∈ polytopeMonoid L t) (hq' : q' ∈ polytopeMonoid L t) : (q.1 * q'.1, q.2 + q'.2) ∈ polytopeMonoid L t := by
  intro s
  have e : (((q.1 * q'.1 : L.E) : g.Eb)) * ((∏ i, t s i ^ (q.2 + q'.2) i : g.Ebˣ) : g.Eb) =
      ((q.1 : g.Eb) * ((∏ i, t s i ^ q.2 i : g.Ebˣ) : g.Eb)) * ((q'.1 : g.Eb) * ((∏ i, t s i ^ q'.2 i : g.Ebˣ) : g.Eb)) := by
    simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul, Subfield.coe_mul]
    ring
  show g.vE _ ≤ 1
  rw [e, map_mul]
  exact mul_le_one' (hq s) (hq' s)

theorem mul_mem_unitMonomials {q q' : L.E × (Fin r → ℤ)} (hq : q ∈ polytopeMonoidNonzero L t) (hq' : q' ∈ polytopeMonoidNonzero L t) : (q.1 * q'.1, q.2 + q'.2) ∈ polytopeMonoidNonzero L t :=
  ⟨mul_mem_monomials hq.1 hq'.1, mul_ne_zero hq.2 hq'.2⟩

theorem one_mem_unitMonomials : ((1 : L.E), (0 : Fin r → ℤ)) ∈ polytopeMonoidNonzero L t := by
  refine ⟨fun s => ?_, one_ne_zero⟩
  show g.vE _ ≤ 1
  simp

theorem exists_pow_mul_inv_neg_mem_polytopeMonoid {q : L.E × (Fin r → ℤ)} (hq0 : q.1 ≠ 0) : ∃ n : ℕ, (L.subfieldUniformizer ^ n * q.1⁻¹, -q.2) ∈ polytopeMonoid L t := by
  have hpos : ∀ s, 0 < g.vE ((q.1 : g.Eb) * ((∏ i, t s i ^ q.2 i : g.Ebˣ) : g.Eb)) := fun s =>
    zero_lt_iff.2 ((map_ne_zero _).2 (mul_ne_zero (fun h => hq0 (Subtype.ext h)) (Units.ne_zero _)))
  choose N hN using fun s => exists_pow_lt_of_lt_one (hpos s) L.lt
  refine ⟨Finset.univ.sup N, fun s => ?_⟩
  have e : (((L.subfieldUniformizer ^ Finset.univ.sup N * q.1⁻¹ : L.E) : g.Eb)) * ((∏ i, t s i ^ (-q.2) i : g.Ebˣ) : g.Eb) =
      L.ϖ ^ Finset.univ.sup N * ((q.1 : g.Eb) * ((∏ i, t s i ^ q.2 i : g.Ebˣ) : g.Eb))⁻¹ := by
    simp only [Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, Units.val_inv_eq_inv_val, Subfield.coe_mul, SubmonoidClass.coe_pow, Subfield.coe_inv, mul_inv]
    rw [mul_assoc]; rfl
  show g.vE _ ≤ 1
  rw [e, map_mul, map_inv₀, map_pow]
  rw [← div_eq_mul_inv]
  refine div_le_one_of_le₀ ?_ zero_le
  exact (pow_le_pow_of_le_one zero_le L.lt.le (Finset.le_sup (Finset.mem_univ s))).trans (hN s).le
end

theorem exists_residueMap_levelIntegerToInteger_eq (L : DiscreteSubfield g) (c : kk) : ∃ u : L.valuation.integer, g.ρ (levelIntegerToInteger L u) = c := by
  obtain ⟨x, rfl⟩ := g.ρ_surj c
  obtain ⟨c0, hc0, hx⟩ := g.full x.1 x.2
  have hc0E : c0 ∈ L.E := L.le hc0
  have h1 : g.vE c0 ≤ 1 := by
    have : c0 = x.1 - (x.1 - c0) := by ring
    rw [this]; exact (Valuation.map_sub _ _ _).trans (max_le x.2 hx.le)
  refine ⟨⟨⟨c0, hc0E⟩, h1⟩, ?_⟩
  rw [← sub_eq_zero, ← map_sub, g.ρ_ker]
  show g.vE (c0 - x.1) < 1
  rwa [← Valuation.map_neg, neg_sub]

section
variable {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {r s m : ℕ} {t : Fin m → Fin r → g.Ebˣ} {e : Fin r → L.FormFieldˣ} {z : Fin s → L.FormField}

theorem monomialTerm_mem_logChartAlgebra {q : L.E × (Fin r → ℤ)} (hq : q ∈ polytopeMonoid L.toDiscreteSubfieldOver t) : monomialTerm e q ∈ logChartAlgebra L t e z :=
  Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩))

theorem coordinate_mem_logChartAlgebra (i : Fin s) : z i ∈ logChartAlgebra L t e z := Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))

theorem not_isUnitIn_of_valuation_lt_one {ξ : Subalgebra L.valuation.integer L.FormField} (hv : IsInClosedFiber L ξ) {d : L.E} (hd1 : g.vE (d : g.Eb) < 1) :
    ¬ IsUnitIn ξ (algebraMap L.E L.FormField d) := by
  intro hd
  obtain ⟨y, hy, hy1, hdy⟩ := L.unif d.1 d.2 hd1
  have hd0 : (algebraMap L.E L.FormField d) ≠ 0 := hd.2.1
  have hyK : algebraMap L.E L.FormField ⟨y, hy⟩ ∈ ξ := ξ.algebraMap_mem (⟨⟨y, hy⟩, hy1⟩ : L.valuation.integer)
  have hdeq : algebraMap L.E L.FormField d = L.uniformizerForm * algebraMap L.E L.FormField ⟨y, hy⟩ := by
    rw [FunctionFieldFormOver.uniformizerForm, ← map_mul]; congr 1; exact Subtype.ext hdy
  have hp0 : L.uniformizerForm ≠ 0 := by rintro h; rw [h, zero_mul] at hdeq; exact hd0 hdeq
  refine hv.2 ⟨hv.1, hp0, ?_⟩
  have : L.uniformizerForm⁻¹ = algebraMap L.E L.FormField ⟨y, hy⟩ * (algebraMap L.E L.FormField d)⁻¹ := by
    rw [hdeq]; field_simp [hp0, show algebraMap L.E L.FormField ⟨y, hy⟩ ≠ 0 from fun h => by rw [h, mul_zero] at hdeq; exact hd0 hdeq]
  rw [this]; exact ξ.mul_mem hyK hd.2.2

theorem valuation_eq_one_of_isUnitIn {ξ : Subalgebra L.valuation.integer L.FormField} (hv : IsInClosedFiber L ξ) {d : L.E} (hd : IsUnitIn ξ (algebraMap L.E L.FormField d)) :
    g.vE (d : g.Eb) = 1 := by
  have hd0 : d ≠ 0 := fun h => hd.2.1 (by rw [h, map_zero])
  rcases lt_trichotomy (g.vE (d : g.Eb)) 1 with h | h | h
  · exact absurd hd (not_isUnitIn_of_valuation_lt_one hv h)
  · exact h
  · exfalso
    refine not_isUnitIn_of_valuation_lt_one (d := d⁻¹) hv ?_ (by rw [map_inv₀]; exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.inv hd)
    rw [Subfield.coe_inv, map_inv₀]; exact inv_lt_one_of_one_lt₀ h

section
variable {ξ : Subalgebra L.valuation.integer L.FormField} {K' : Type u} [Field K'] [Algebra kk K'] {ρ : ξ →+* K'}

theorem ne_zero_iff_isUnitIn (hρ : IsResidueMap L ξ ρ) (f : ξ) : ρ f ≠ 0 ↔ IsUnitIn ξ (f : L.FormField) := by
  rw [Ne, hρ.ker f]
  constructor
  · intro h; by_contra hn; exact h ⟨f.2, hn⟩
  · exact fun h hn => hn.2 h

theorem exists_residue_eq_mul_of_exponent_eq (hv : IsInClosedFiber L ξ) (hρ : IsResidueMap L ξ ρ) {q q' : L.E × (Fin r → ℤ)} (hq : IsUnitIn ξ (monomialTerm e q)) (hq' : IsUnitIn ξ (monomialTerm e q'))
    (h2 : q.2 = q'.2) (x y : ξ) (hx : (x : L.FormField) = monomialTerm e q) (hy : (y : L.FormField) = monomialTerm e q') :
    ∃ κ : kk, κ ≠ 0 ∧ ρ x = algebraMap kk K' κ * ρ y := by
  have hq0 : q'.1 ≠ 0 := fun h => hq'.2.1 (Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_eq_zero e h)
  have hdiv : monomialTerm e q = algebraMap L.E L.FormField (q.1 / q'.1) * monomialTerm e q' := by
    have := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_div e q q'
    rw [h2, sub_self, Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_const] at this
    rw [this, div_mul_cancel₀ _ hq'.2.1]
  have hdU : IsUnitIn ξ (algebraMap L.E L.FormField (q.1 / q'.1)) := by
    have : algebraMap L.E L.FormField (q.1 / q'.1) = monomialTerm e q / monomialTerm e q' := by rw [hdiv, mul_div_cancel_right₀ _ hq'.2.1]
    rw [this, div_eq_mul_inv]; exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.mul hq (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.inv hq')
  have hval := valuation_eq_one_of_isUnitIn hv hdU
  let u : L.valuation.integer := ⟨q.1 / q'.1, hval.le⟩
  refine ⟨g.ρ (levelIntegerToInteger L.toDiscreteSubfieldOver u), fun h => ?_, ?_⟩
  · have := (g.ρ_ker _).1 h
    exact absurd hval (ne_of_lt this)
  · have hxy : x = algebraMap L.valuation.integer ξ u * y := Subtype.ext (by rw [hx, hdiv, ← hy]; rfl)
    rw [hxy, map_mul, hρ.compat u]
end

theorem isFace_unitFace {A' ξ : Subalgebra L.valuation.integer L.FormField} (hPA : logChartAlgebra L t e z ≤ A') (hAξ : A' ≤ ξ) :
    IsFace L.toDiscreteSubfieldOver t (unitFace L t e ξ) := by
  have hmem : ∀ q ∈ polytopeMonoid L.toDiscreteSubfieldOver t, monomialTerm e q ∈ ξ := fun q hq => hAξ (hPA (monomialTerm_mem_logChartAlgebra (z := z) hq))
  refine ⟨fun q hq => hq.1, ⟨one_mem_unitMonomials, ?_⟩, fun q hq q' hq' => ?_⟩
  · rw [show ((1 : L.E), (0 : Fin r → ℤ)) = ((1 : L.E), (0 : Fin r → ℤ)) from rfl, Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_const, map_one]
    exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isUnitIn_one ξ
  · constructor
    · rintro ⟨-, hu⟩
      rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul] at hu
      exact ⟨⟨hq, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.of_mul_left hu (hmem q hq.1) (hmem q' hq'.1)⟩,
        ⟨hq', Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.of_mul_left (by rwa [mul_comm]) (hmem q' hq'.1) (hmem q hq.1)⟩⟩
    · rintro ⟨⟨-, hu⟩, ⟨-, hu'⟩⟩
      exact ⟨mul_mem_unitMonomials hq hq', by rw [Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_mul]; exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.mul hu hu'⟩
end

end Desingularization.SemistableReduction.LevelIdeals.MonomialResidues

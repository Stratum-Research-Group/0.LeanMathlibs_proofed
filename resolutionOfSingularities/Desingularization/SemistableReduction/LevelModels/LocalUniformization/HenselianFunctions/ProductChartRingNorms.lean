import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.UnitBallNormBounds
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselizationSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushMapsBall
namespace BallPointExtension
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem norm_lt_of_nnnorm_lt {x y : Ω} (h : ‖x‖₊ < ‖y‖₊) : ‖x‖ < ‖y‖ := by
  have := NNReal.coe_lt_coe.mpr h; simpa using this

theorem norm_sub_lt_one_of_isInUnitBall {S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {r : ℕ} {x : Fin r → Ω} {π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω} (hπ : IsInUnitBall (normValuation Ω) S x π)
    (f : S) : ‖π f - f‖ < 1 := by
  have h : ‖π f - f‖₊ < 1 := hπ.1 f
  have := NNReal.coe_lt_coe.mpr h; simpa using this

theorem norm_apply_eq_of_div_monomial_norm_one (C' : ValuationChart (normValuation Ω) L) (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω)
    (hS : (S : Set Ω) = localHenselization (normValuation Ω) C'.R) (π : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hπ : IsInUnitBall (normValuation Ω) S C'.x π) (z : S)
    (e : Fin C'.r → ℤ) (hw : (z : Ω) / ∏ l, C'.x l ^ e l ∈ localHenselization (normValuation Ω) C'.R)
    (hw1 : ‖(z : Ω) / ∏ l, C'.x l ^ e l‖ = 1) : ‖π z‖ = ‖(z : Ω)‖ := by
  have hxS : ∀ l, C'.x l ∈ S := fun l => by
    have : C'.x l ∈ localHenselization (normValuation Ω) C'.R := HenselizationSubalgebra.mem_localHenselization (C'.x_mem l).1
    rw [← hS] at this; exact this
  have hwS : (z : Ω) / ∏ l, C'.x l ^ e l ∈ S := by
    have := hw; rw [← hS] at this; exact this
  let xS : Fin C'.r → S := fun l => ⟨C'.x l, hxS l⟩
  have hx : ∀ l, ‖π (xS l)‖ = ‖C'.x l‖ := fun l => norm_eq_of_norm_sub_lt_norm (norm_lt_of_nnnorm_lt (hπ.2 l (xS l) rfl))
  let wS : S := ⟨_, hwS⟩
  have hwn : ‖π wS‖ = 1 := by
    rw [← hw1]; exact norm_eq_of_norm_sub_lt_norm (by rw [hw1]; exact norm_sub_lt_one_of_isInUnitBall hπ wS)
  let D : S := ∏ l, xS l ^ (-e l).toNat
  let Nn : S := wS * ∏ l, xS l ^ (e l).toNat
  have hDc : (D : Ω) = ∏ l, C'.x l ^ (-e l).toNat := by simp [D, xS]
  have hNc : (Nn : Ω) = ((z : Ω) / ∏ l, C'.x l ^ e l) * ∏ l, C'.x l ^ (e l).toNat := by simp [Nn, xS, wS]
  have hM : ∏ l, C'.x l ^ e l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (MonomialElements.boundaryCoord_ne_zero C' l)
  have key : ∏ l, C'.x l ^ (e l).toNat = (∏ l, C'.x l ^ e l) * ∏ l, C'.x l ^ (-e l).toNat := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (MonomialElements.boundaryCoord_ne_zero C' l)]; congr 1; omega
  have hzD : z * D = Nn := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, hDc, hNc, key, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hM]
  have hD : ‖π D‖ = ‖(D : Ω)‖ := by
    rw [hDc]; simp only [D, map_prod, map_pow, norm_prod, norm_pow, hx]
  have hN : ‖π Nn‖ = ‖(Nn : Ω)‖ := by
    rw [hNc]; simp only [Nn, map_mul, map_prod, map_pow, norm_mul, norm_prod, norm_pow, hx, hwn, hw1]
  have hD0 : ‖(D : Ω)‖ ≠ 0 := by
    rw [hDc, norm_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => by
      rw [norm_pow]; exact pow_ne_zero _ (norm_ne_zero_iff.2 (MonomialElements.boundaryCoord_ne_zero C' l))
  have h1 : ‖π z‖ * ‖(D : Ω)‖ = ‖(z : Ω)‖ * ‖(D : Ω)‖ := by
    calc ‖π z‖ * ‖(D : Ω)‖ = ‖π z‖ * ‖π D‖ := by rw [hD]
      _ = ‖π Nn‖ := by rw [← norm_mul, ← map_mul, hzD]
      _ = ‖(Nn : Ω)‖ := hN
      _ = ‖(z : Ω)‖ * ‖(D : Ω)‖ := by rw [← hzD, Subalgebra.coe_mul, norm_mul]
  exact mul_right_cancel₀ hD0 h1

theorem norm_le_one_of_mem_productChartRing (C : ValuationChart (normValuation Ω) L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussTuple (normValuation Ω) L.val a 1) (f : productChartRing C a) :
    ‖(f : Ω)‖ ≤ 1 := by
  obtain ⟨g, hg, h, hh, h1, hf⟩ := (f.2 : (f : Ω) ∈ localizationAtCenter (normValuation Ω) (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)))
  have hn1 : ‖h‖ = 1 := by
    have : ‖h‖₊ = 1 := h1
    rw [← coe_nnnorm, this]; rfl
  rw [hf, norm_div, hn1, div_one]; exact norm_le_one_of_mem_sup_adjoin C hG hg

theorem productChartRing_algHom_ext (C : ValuationChart (normValuation Ω) L) {N : ℕ} {a : Fin N → Ω} (φ₁ φ₂ : productChartRing C a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
    (h1 : ∀ f : productChartRing C a, (f : Ω) ∈ C.R → φ₁ f = φ₂ f) (h2 : ∀ i (f : productChartRing C a), (f : Ω) = a i → φ₁ f = φ₂ f)
    (h0 : ∀ f : productChartRing C a, ‖(f : Ω)‖ = 1 → φ₂ f ≠ 0) : φ₁ = φ₂ := by
  set B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω := C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) with hBdef
  have hB : ∀ x, x ∈ B → ∀ hx : x ∈ productChartRing C a, φ₁ ⟨x, hx⟩ = φ₂ ⟨x, hx⟩ := by
    intro x hx
    rw [hBdef, ← Algebra.adjoin_eq C.R, ← Algebra.adjoin_union] at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      intro hx'
      rcases hx with hx | ⟨i, rfl⟩
      · exact h1 _ (by simpa using hx)
      · exact h2 i _ rfl
    | algebraMap c =>
      intro hx'
      have e : (⟨algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω c, hx'⟩ : productChartRing C a) = algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (productChartRing C a) c := rfl
      rw [e, AlgHom.commutes, AlgHom.commutes]
    | add x y hx hy ihx ihy =>
      intro h'
      have hx' : x ∈ productChartRing C a := MonomialElements.le_centerSubalgebra B (by rw [hBdef, ← Algebra.adjoin_eq C.R, ← Algebra.adjoin_union]; exact hx)
      have hy' : y ∈ productChartRing C a := MonomialElements.le_centerSubalgebra B (by rw [hBdef, ← Algebra.adjoin_eq C.R, ← Algebra.adjoin_union]; exact hy)
      have e : (⟨x + y, h'⟩ : productChartRing C a) = ⟨x, hx'⟩ + ⟨y, hy'⟩ := rfl
      rw [e, map_add, map_add, ihx hx', ihy hy']
    | mul x y hx hy ihx ihy =>
      intro h'
      have hx' : x ∈ productChartRing C a := MonomialElements.le_centerSubalgebra B (by rw [hBdef, ← Algebra.adjoin_eq C.R, ← Algebra.adjoin_union]; exact hx)
      have hy' : y ∈ productChartRing C a := MonomialElements.le_centerSubalgebra B (by rw [hBdef, ← Algebra.adjoin_eq C.R, ← Algebra.adjoin_union]; exact hy)
      have e : (⟨x * y, h'⟩ : productChartRing C a) = ⟨x, hx'⟩ * ⟨y, hy'⟩ := rfl
      rw [e, map_mul, map_mul, ihx hx', ihy hy']
  ext f
  obtain ⟨g, hg, h, hh, hn, hf⟩ := (f.2 : (f : Ω) ∈ localizationAtCenter (normValuation Ω) B)
  have h0' : h ≠ 0 := by intro e; rw [e, map_zero] at hn; exact zero_ne_one hn
  let gR : productChartRing C a := ⟨g, MonomialElements.le_centerSubalgebra B hg⟩
  let hR : productChartRing C a := ⟨h, MonomialElements.le_centerSubalgebra B hh⟩
  have hfe : f * hR = gR := Subtype.ext (by show (f : Ω) * h = g; rw [hf, div_mul_cancel₀ _ h0'])
  have hn1 : ‖((hR : productChartRing C a) : Ω)‖ = 1 := by
    have : ‖h‖₊ = 1 := hn
    show ‖h‖ = 1
    rw [← coe_nnnorm, this]; rfl
  have eh : φ₁ hR = φ₂ hR := hB h hh _
  have eg : φ₁ gR = φ₂ gR := hB g hg _
  have e1 : φ₁ f * φ₁ hR = φ₂ f * φ₂ hR := by rw [← map_mul, ← map_mul, hfe, eg]
  rw [eh] at e1
  exact mul_right_cancel₀ (h0 hR hn1) e1

end BallPointExtension
end PushMapsBall
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.ProductChartExtensionPredicates
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity


universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

namespace CoefficientMapContent

variable {kb Kb K : Type u} [Field kb] [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CoefficientMapContent.coe_ne_zero_of_not_mem {k L : Type u} [CommRing k] [Field L] [Algebra k L] {A : Subalgebra k L} {p : Ideal A} {b : A}
    (hb : b ∉ p) : (b : L) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CoefficientMapContent.exists_eq_div_of_mem_localizationAt {k L : Type u} [CommRing k] [Field L] [Algebra k L] {A : Subalgebra k L} {p : Ideal A}
    (hp : p.IsPrime) {x : L} (hx : x ∈ localizationAt A p) : ∃ a b : A, b ∉ p ∧ x = a / b := by
  have h1 : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).1 hp.ne_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
    · exact ⟨1, b, hb, by simp⟩
  | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
  | add x y _ _ a b =>
    obtain ⟨a, s, hs, rfl⟩ := a; obtain ⟨b, t, ht, rfl⟩ := b
    exact ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
      push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]⟩
  | mul x y _ _ a b =>
    obtain ⟨a, s, hs, rfl⟩ := a; obtain ⟨b, t, ht, rfl⟩ := b
    exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by push_cast; rw [div_mul_div_comm]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CoefficientMapContent.coeffMapEval_C (ib : Kb →ₐ[kb] K) {N : ℕ} (β : Fin N → K) (Rb : Subalgebra kb Kb) (r : Rb) :
    coeffMapEval ib β Rb (MvPolynomial.C r) = ib r := by
  simp [coeffMapEval]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CoefficientMapContent.coeffMapEval_mem_productChart (ib : Kb →ₐ[kb] K) {N : ℕ} (β : Fin N → K) (Rb : Subalgebra kb Kb) (h : K)
    (F : MvPolynomial (Fin N) Rb) : coeffMapEval ib β Rb F ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb h := by
  induction F using MvPolynomial.induction_on with
  | C r =>
    rw [coeffMapEval_C]
    exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨r, r.2, rfl⟩))
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine mul_mem hp (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, ?_⟩)))
    simp [coeffMapEval]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CoefficientMapContent.coeffMapEval_injective (ib : Kb →ₐ[kb] K) {N : ℕ} (β : Fin N → K) (Rb : Subalgebra kb Kb)
    (hind : AlgebraicIndependent ib.fieldRange β) : Function.Injective (coeffMapEval ib β Rb) := by
  let j : Rb →+* ib.fieldRange :=
    ((ib : Kb →+* K).comp Rb.val.toRingHom).codRestrict ib.fieldRange
      (fun r => ib.mem_fieldRange.2 ⟨r, rfl⟩)
  have hj : Function.Injective j := by
    intro a b hab
    have e : ib (a : Kb) = ib b := congrArg Subtype.val hab
    exact Subtype.ext ((ib : Kb →+* K).injective e)
  have key : ∀ F, coeffMapEval ib β Rb F = MvPolynomial.aeval β (MvPolynomial.map j F) := by
    intro F
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, coeffMapEval, RingHom.comp_apply, MvPolynomial.eval_map]
    rfl
  intro a b hab
  apply MvPolynomial.map_injective j hj
  apply algebraicIndependent_iff_injective_aeval.1 hind
  rw [← key, ← key]; exact hab

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CoefficientMapContent.exists_coeff_ne_zero_of_eval₂_ne_zero {N : ℕ} {R O : Type u} [CommRing R] [CommRing O] (τ : R →+* O) (b : Fin N → O)
    (G : MvPolynomial (Fin N) R) (hG : MvPolynomial.eval₂ τ b G ≠ 0) : ∃ e, τ (G.coeff e) ≠ 0 := by
  by_contra hc
  push Not at hc
  apply hG
  rw [MvPolynomial.eval₂_eq]
  exact Finset.sum_eq_zero fun e _ => by rw [hc e, zero_mul]

end CoefficientMapContent

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CoefficientMapContent in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.memLocalizationAtKerOfProductChart (O : Type u) [CommRing O] [IsDomain O] : MemLocalizationAtKerOfProductChart O := by
  intro kb Kb K _ _ _ _ _ ib N β Rb h Ph τO b₀ φ hind hPh hh0 hunit hfrac hcov hφ x hx
  classical
  have hpr : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨a, s, hs, hxas⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CoefficientMapContent.exists_eq_div_of_mem_localizationAt hpr hx
  have hs0 : (s : K) ≠ 0 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CoefficientMapContent.coe_ne_zero_of_not_mem hs
  have hφs : φ s ≠ 0 := fun h0 => hs (RingHom.mem_ker.2 h0)
  obtain ⟨F, m, hF⟩ := hcov a a.2
  obtain ⟨G, n, hG⟩ := hcov s s.2
  have hmem := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CoefficientMapContent.coeffMapEval_mem_productChart ib β Rb h
  have hhA : h ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb h := hPh ▸ hmem Ph
  have hφh : φ ⟨h, hhA⟩ = MvPolynomial.eval₂ τO b₀ Ph := by
    rw [← hφ Ph (hmem Ph)]; congr 1; exact Subtype.ext hPh.symm
  have hsG : s * (⟨h, hhA⟩ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb h) ^ n = ⟨coeffMapEval ib β Rb G, hmem G⟩ :=
    Subtype.ext (by push_cast; exact hG)
  have hevG : MvPolynomial.eval₂ τO b₀ G ≠ 0 := by
    rw [← hφ G (hmem G), ← hsG, map_mul, map_pow, hφh]
    exact mul_ne_zero hφs (hunit.pow n).ne_zero
  have hevG' : MvPolynomial.eval₂ τO b₀ (G * Ph ^ m) ≠ 0 := by
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow]
    exact mul_ne_zero hevG (hunit.pow m).ne_zero
  have hkey : ib x * coeffMapEval ib β Rb (G * Ph ^ m) = coeffMapEval ib β Rb (F * Ph ^ n) := by
    rw [map_mul, map_mul, map_pow, map_pow, hPh, ← hF, ← hG, hxas]
    field_simp
  generalize G * Ph ^ m = G' at hkey hevG'
  generalize F * Ph ^ n = F' at hkey
  obtain ⟨c, hc, d, hd, hd0, hxcd⟩ := hfrac x
  have hcd : MvPolynomial.C (⟨c, hc⟩ : Rb) * G' = MvPolynomial.C (⟨d, hd⟩ : Rb) * F' := by
    apply Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CoefficientMapContent.coeffMapEval_injective ib β Rb hind
    rw [map_mul, map_mul, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CoefficientMapContent.coeffMapEval_C, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CoefficientMapContent.coeffMapEval_C, ← hkey, ← mul_assoc]
    congr 1
    show ib c = ib d * ib x
    rw [← map_mul, hxcd, mul_div_cancel₀ _ hd0]
  obtain ⟨e, he⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CoefficientMapContent.exists_coeff_ne_zero_of_eval₂_ne_zero τO b₀ G' hevG'
  have hce := congrArg (MvPolynomial.coeff e) hcd
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul] at hce
  have hce' : c * ((G'.coeff e : Rb) : Kb) = d * ((F'.coeff e : Rb) : Kb) := congrArg Subtype.val hce
  have hg0 : G'.coeff e ∉ RingHom.ker τO := fun h0 => he (RingHom.mem_ker.1 h0)
  have hg0' : ((G'.coeff e : Rb) : Kb) ≠ 0 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CoefficientMapContent.coe_ne_zero_of_not_mem hg0
  have hxfg : x = ((F'.coeff e : Rb) : Kb) * ((G'.coeff e : Rb) : Kb)⁻¹ := by
    rw [hxcd, div_eq_iff hd0]
    field_simp
    linear_combination hce'
  rw [hxfg]
  exact mul_mem (Algebra.subset_adjoin (Or.inl (F'.coeff e).2))
    (Algebra.subset_adjoin (Or.inr ⟨G'.coeff e, hg0, rfl⟩))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

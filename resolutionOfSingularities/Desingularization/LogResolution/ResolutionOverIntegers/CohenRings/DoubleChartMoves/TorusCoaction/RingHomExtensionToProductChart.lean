import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.ProductChartExtensionPredicates
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators

namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity


universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

namespace CoefficientMapExtension

variable {kb Kb K : Type u} [Field kb] [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K]
  (ib : Kb →ₐ[kb] K) {N : ℕ} (β : Fin N → K) (Rb : Subalgebra kb Kb)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CoefficientMapExtension.coeffMapEval_C (r : Rb) : coeffMapEval ib β Rb (MvPolynomial.C r) = ib r := by
  simp [coeffMapEval]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CoefficientMapExtension.coeffMapEval_X (b : Fin N) : coeffMapEval ib β Rb (MvPolynomial.X b) = β b := by
  simp [coeffMapEval]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CoefficientMapExtension.coeffMapEval_injective (hβ : AlgebraicIndependent ib.fieldRange β) :
    Function.Injective (coeffMapEval ib β Rb) := by
  let j : Rb →+* ib.fieldRange :=
    ((ib : Kb →+* K).comp Rb.val.toRingHom).codRestrict ib.fieldRange
      (fun x => AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)
  have hj : Function.Injective j := fun a b hab => by
    have h1 : ib (a : Kb) = ib (b : Kb) := congrArg Subtype.val hab
    exact Subtype.ext ((ib : Kb →+* K).injective h1)
  have hψ : coeffMapEval ib β Rb =
      (MvPolynomial.aeval β : MvPolynomial (Fin N) ib.fieldRange →ₐ[ib.fieldRange] K).toRingHom.comp
        (MvPolynomial.map j) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · rw [coeffMapEval_C]; simp [j]
    · rw [coeffMapEval_X]; simp
  intro x y hxy
  rw [hψ] at hxy
  exact MvPolynomial.map_injective j hj (hβ hxy)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CoefficientMapExtension.coeffMapEval_mem_productChart (h : K) (F : MvPolynomial (Fin N) Rb) : coeffMapEval ib β Rb F ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb h := by
  unfold coeffMapEval
  rw [RingHom.comp_apply, MvPolynomial.eval_map]
  refine MvPolynomial.eval₂_mem (s := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb h) (fun i _ => ?_) (fun i => ?_)
  · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, (F.coeff i).2, rfl⟩))
  · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CoefficientMapExtension.exists_mul_pow_eq_coeffMapEval (h : K) (Ph : MvPolynomial (Fin N) Rb) (hPh : coeffMapEval ib β Rb Ph = h) (h0 : h ≠ 0) :
    ∀ a ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb h, ∃ F m, a * h ^ m = coeffMapEval ib β Rb F := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨y, hy, rfl⟩ | ⟨b, rfl⟩) | hx
    · exact ⟨MvPolynomial.C ⟨y, hy⟩, 0, by rw [pow_zero, mul_one, coeffMapEval_C]⟩
    · exact ⟨MvPolynomial.X b, 0, by rw [pow_zero, mul_one, coeffMapEval_X]⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨1, 1, by rw [pow_one, inv_mul_cancel₀ h0, map_one]⟩
  | algebraMap c =>
    refine ⟨MvPolynomial.C (algebraMap kb Rb c), 0, ?_⟩
    rw [pow_zero, mul_one, coeffMapEval_C, Subalgebra.coe_algebraMap, ib.commutes]
  | add x y _ _ hx hy =>
    obtain ⟨F, m, hF⟩ := hx
    obtain ⟨G, n, hG⟩ := hy
    refine ⟨F * Ph ^ n + G * Ph ^ m, m + n, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, hPh, ← hF, ← hG]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨F, m, hF⟩ := hx
    obtain ⟨G, n, hG⟩ := hy
    exact ⟨F * G, m + n, by rw [map_mul, ← hF, ← hG]; ring⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CoefficientMapExtension.add_mul_pow_eq_of_mul_eq_one {O : Type u} [CommRing O] (x y P w : O) (m n : ℕ) (hw : P * w = 1) :
    (x * P ^ n + y * P ^ m) * w ^ (m + n) = x * w ^ m + y * w ^ n := by
  calc _ = x * w ^ m * (P * w) ^ n + y * w ^ n * (P * w) ^ m := by ring
    _ = _ := by rw [hw, one_pow, one_pow, mul_one, mul_one]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CoefficientMapExtension.mul_pow_eq_of_mul_pow_eq {O : Type u} [CommRing O] (x y P w : O) (m n : ℕ) (hw : P * w = 1)
    (he : x * P ^ n = y * P ^ m) : x * w ^ m = y * w ^ n := by
  calc _ = x * w ^ m * (P * w) ^ n := by rw [hw, one_pow, mul_one]
    _ = (x * P ^ n) * w ^ (m + n) := by ring
    _ = (y * P ^ m) * w ^ (m + n) := by rw [he]
    _ = y * w ^ n * (P * w) ^ m := by ring
    _ = _ := by rw [hw, one_pow, mul_one]

end CoefficientMapExtension

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CoefficientMapExtension in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.existsRingHomExtensionToProductChart (O : Type u) [CommRing O] : ExistsRingHomExtensionToProductChart O := by
  intro kb Kb K _ _ _ _ _ ib N β Rb h Ph τO b₀ hβ hPh h0 hu
  have hinj := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CoefficientMapExtension.coeffMapEval_injective ib β Rb hβ
  have hrep := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CoefficientMapExtension.exists_mul_pow_eq_coeffMapEval ib β Rb h Ph hPh h0
  refine ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CoefficientMapExtension.coeffMapEval_mem_productChart ib β Rb h, hrep, ?_⟩
  classical
  obtain ⟨u, hu'⟩ := hu
  let w : O := ↑u⁻¹
  have hw : MvPolynomial.eval₂ τO b₀ Ph * w = 1 := by rw [← hu']; exact u.mul_inv
  have wd : ∀ (a : K) F m G n, a * h ^ m = coeffMapEval ib β Rb F → a * h ^ n = coeffMapEval ib β Rb G →
      MvPolynomial.eval₂ τO b₀ F * w ^ m = MvPolynomial.eval₂ τO b₀ G * w ^ n := by
    intro a F m G n hF hG
    have hFG : F * Ph ^ n = G * Ph ^ m :=
      hinj (by rw [map_mul, map_mul, map_pow, map_pow, hPh, ← hF, ← hG]; ring)
    have he := congrArg (MvPolynomial.eval₂ τO b₀) hFG
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow,
      MvPolynomial.eval₂_pow] at he
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CoefficientMapExtension.mul_pow_eq_of_mul_pow_eq _ _ _ w m n hw he
  let A := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.productChart ib β Rb h
  let Fo : A → MvPolynomial (Fin N) Rb := fun a => Classical.choose (hrep a a.2)
  let mo : A → ℕ := fun a => Classical.choose (Classical.choose_spec (hrep a a.2))
  have hFo : ∀ a : A, (a : K) * h ^ mo a = coeffMapEval ib β Rb (Fo a) :=
    fun a => Classical.choose_spec (Classical.choose_spec (hrep a a.2))
  let g : A → O := fun a => MvPolynomial.eval₂ τO b₀ (Fo a) * w ^ mo a
  have hg : ∀ (a : A) F m, (a : K) * h ^ m = coeffMapEval ib β Rb F →
      g a = MvPolynomial.eval₂ τO b₀ F * w ^ m :=
    fun a F m hF => wd a (Fo a) (mo a) F m (hFo a) hF
  refine ⟨{ toFun := g, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, ?_⟩
  · show g 1 = 1
    rw [hg 1 1 0 (by simp)]
    simp
  · intro a b
    show g (a * b) = g a * g b
    rw [hg (a * b) (Fo a * Fo b) (mo a + mo b)
      (by rw [map_mul, ← hFo a, ← hFo b, Subalgebra.coe_mul]; ring)]
    show _ = MvPolynomial.eval₂ τO b₀ (Fo a) * w ^ mo a * (MvPolynomial.eval₂ τO b₀ (Fo b) * w ^ mo b)
    rw [MvPolynomial.eval₂_mul]
    ring
  · show g 0 = 0
    rw [hg 0 0 0 (by simp)]
    simp
  · intro a b
    show g (a + b) = g a + g b
    rw [hg (a + b) (Fo a * Ph ^ mo b + Fo b * Ph ^ mo a) (mo a + mo b)
      (by rw [map_add, map_mul, map_mul, map_pow, map_pow, hPh, Subalgebra.coe_add, ← hFo a, ← hFo b]; ring)]
    show _ = MvPolynomial.eval₂ τO b₀ (Fo a) * w ^ mo a + MvPolynomial.eval₂ τO b₀ (Fo b) * w ^ mo b
    rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul,
      MvPolynomial.eval₂_pow, MvPolynomial.eval₂_pow]
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.CoefficientMapExtension.add_mul_pow_eq_of_mul_eq_one _ _ _ w (mo a) (mo b) hw
  · intro F hF
    show g ⟨_, hF⟩ = _
    rw [hg _ F 0 (by rw [pow_zero, mul_one]), pow_zero, mul_one]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

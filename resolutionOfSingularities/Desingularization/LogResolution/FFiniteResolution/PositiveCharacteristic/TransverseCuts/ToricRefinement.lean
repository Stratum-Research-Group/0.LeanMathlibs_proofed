import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.LocalPrincipalizationOrCube
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.ConstantCoeffSectionUniqueness
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
universe u

namespace MonomialValuations
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

noncomputable def toMonoidWithZeroHom (w : SeminormPoint k K) (h : w.R = ⊤) : K →*₀ ℝ where
  toFun := w.v
  map_zero' := (w.supp 0 w.R.zero_mem).2 (fun hu => hu.2.1 rfl)
  map_one' := w.one
  map_mul' := fun x y => w.mul x (by rw [h]; trivial) y (by rw [h]; trivial)

theorem toMonoidWithZeroHom_apply (w : SeminormPoint k K) (h : w.R = ⊤) (x : K) : toMonoidWithZeroHom w h x = w.v x := rfl

theorem isMonomial_mul (hRS : RegularChartLogCoord k) {η : SeminormPoint k K} (C : LogRegularLocalRing η) {f g : K} (hf : C.IsMonomial f) (hg : C.IsMonomial g) :
    C.IsMonomial (f * g) := ((hRS.mon C).2.2.2.1 f g hf hg).1

theorem isMonomial_inv (hRS : RegularChartLogCoord k) {η : SeminormPoint k K} (C : LogRegularLocalRing η) {f : K} (hf : C.IsMonomial f) : C.IsMonomial f⁻¹ :=
  ((hRS.mon C).2.2.2.1 f f hf hf).2.1

theorem isMonomial_pow (hRS : RegularChartLogCoord k) {η : SeminormPoint k K} (C : LogRegularLocalRing η) {f : K} (hf : C.IsMonomial f) (n : ℕ) :
    C.IsMonomial (f ^ n) := by
  induction n with
  | zero =>
    have hne : f ≠ 0 := ((hRS.mon C).2.2.2.1 f f hf hf).2.2
    rw [pow_zero, show (1 : K) = f * f⁻¹ from (mul_inv_cancel₀ hne).symm]
    exact isMonomial_mul hRS C hf (isMonomial_inv hRS C hf)
  | succ n ih =>
    rw [pow_succ]
    exact isMonomial_mul hRS C ih hf

theorem exists_pow_lt_of_lt_one {s : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (c : Fin s → ℝ) (hc : ∀ a, 0 < c a) :
    ∃ N : ℕ, 0 < N ∧ ∀ a, x ^ N < c a := by
  choose M hM using fun a => _root_.exists_pow_lt_of_lt_one (hc a) hx1
  refine ⟨1 + ∑ a, M a, by omega, fun a => lt_of_le_of_lt ?_ (hM a)⟩
  refine pow_le_pow_of_le_one hx0 hx1.le ?_
  have hle : M a ≤ ∑ b, M b :=
    Finset.single_le_sum (f := M) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  omega
end MonomialValuations

open Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.MonomialValuations in
theorem existsStableChartAtMultiGaussExtension_of_toricRefinement {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (n : ℕ) (hChartsAlongAxesGaussExt : ChartsAlongAxesAfterGaussExtension k n) (hToricRefinement : ToricRefinement k)
    (hRS : RegularChartLogCoord k) (hG : GaussExtensionProperties k) : ExistsStableChartAtMultiGaussExtension k n := by
  classical
  intro K _ _ j K₀ χ η A R₀ P hSet htr hFB p hp0 hp1
  obtain ⟨s, c, ℓ, hc, -, hK'⟩ := hChartsAlongAxesGaussExt K₀ χ η A R₀ P hSet htr hFB {p} (by simpa using hp0.symm) Empty
    (fun a => a.elim) (fun a => a.elim) (fun a => a.elim) (1 / 2) 2 (fun a => a.elim) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨N, hN0, hN⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.MonomialValuations.exists_pow_lt_of_lt_one (η.nonneg p) hp1 c (fun a => (hc a).1)
  refine ⟨s, N, c, hN0, fun a => ⟨hN a, (hc a).2⟩, ?_⟩
  intro K' _ _ i v η' hV hGE
  obtain ⟨C₁, hch, hDen, hSp, hSv, hKext, hKtor, -⟩ := hK' K' i v η' hV hGE
  have htop := hG.top hV hGE (fun a => (hc a).1)
  have hη'top : η'.R = ⊤ := htop.1.2 hSet.val
  have hres : ∀ f, η.v f = η'.v (i f) := hGE.1.2
  have hva : ∀ a, η'.v (v a) = c a := hGE.2.2.1
  have hMp : C₁.IsMonomial (i p) := (hSp p (Finset.mem_singleton_self p)).1
  set Ψ' : Finset K' := insert (i p) (Finset.univ.image fun a => i p ^ N / v a) with hΨ'
  have hMon : ∀ ψ ∈ Ψ', C₁.IsMonomial ψ := by
    intro ψ hψ
    rcases Finset.mem_insert.1 hψ with rfl | hψ
    · exact hMp
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hψ
      rw [div_eq_mul_inv]
      exact isMonomial_mul hRS C₁ (isMonomial_pow hRS C₁ hMp N) (isMonomial_inv hRS C₁ (hSv a).1)
  obtain ⟨C₂, -, hS2, -, -, -, -, hDen12, hKept12⟩ := hToricRefinement η' C₁ Ψ' hη'top hch hMon
  have hpΨ : i p ∈ Ψ' := Finset.mem_insert_self _ _
  have hqΨ : ∀ a, i p ^ N / v a ∈ Ψ' := fun a =>
    Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨a, Finset.mem_univ a, rfl⟩)
  have hvp : η'.v (i p) < 1 := by
    rw [← hres]
    exact hp1
  have hvq : ∀ a, η'.v (i p ^ N / v a) < 1 := by
    intro a
    rw [← toMonoidWithZeroHom_apply η' hη'top, map_div₀, map_pow, toMonoidWithZeroHom_apply, toMonoidWithZeroHom_apply, ← hres, hva]
    exact (div_lt_one (hc a).1).2 (hN a)
  refine ⟨C₂, hDen12 _ hDen, fun a => (hS2 _ (hqΨ a)).2.1 (hvq a).le, (hS2 _ hpΨ).1,
    (hS2 _ hpΨ).2.2 hvp,
    fun q hq τ' hτ' => hKept12 τ' (ExtensionFixingPresentations.isConstantCoeffSection_of_isExtensionFixing hV q.id0 hτ') (hKext q hq τ' hτ'),
    fun b τ' hτ' => hKept12 τ' (ExtensionFixingPresentations.isConstantCoeffSection_of_isTorusOfVariable hV hτ') (hKtor b τ' hτ'.1 hτ'.2)⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

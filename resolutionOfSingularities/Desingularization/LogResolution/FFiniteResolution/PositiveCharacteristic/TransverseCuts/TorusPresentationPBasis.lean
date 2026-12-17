import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.UnitPowerSeries
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PGeneratingSets
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TorusCarriedAndCubeTorusProduct
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_mvPolynomial_of_mem_polynomialSubalgebra {S : Subalgebra k K} {σ : Type} {F : MvPowerSeries σ K} (hF : F ∈ polynomialSubalgebra S σ) :
    ∃ P : MvPolynomial σ K, (∀ d, P.coeff d ∈ S) ∧ (P : MvPowerSeries σ K) = F := by
  classical
  induction hF using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨f, hf, rfl⟩ | ⟨i, rfl⟩
    · refine ⟨MvPolynomial.C f, fun d => ?_, MvPolynomial.coe_C f⟩
      rw [MvPolynomial.coeff_C]
      split_ifs
      · exact hf
      · exact S.zero_mem
    · refine ⟨MvPolynomial.X i, fun d => ?_, MvPolynomial.coe_X i⟩
      rw [MvPolynomial.coeff_X']
      split_ifs
      · exact S.one_mem
      · exact S.zero_mem
  | algebraMap c =>
    refine ⟨MvPolynomial.C (algebraMap k K c), fun d => ?_, ?_⟩
    · rw [MvPolynomial.coeff_C]
      split_ifs
      · exact S.algebraMap_mem c
      · exact S.zero_mem
    · rw [MvPolynomial.coe_C, MvPowerSeries.algebraMap_apply]
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    refine ⟨P + Q, fun d => ?_, MvPolynomial.coe_add P Q⟩
    rw [MvPolynomial.coeff_add_apply]
    exact S.add_mem (hP d) (hQ d)
  | mul x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    refine ⟨P * Q, fun d => ?_, MvPolynomial.coe_mul P Q⟩
    rw [MvPolynomial.coeff_mul]
    exact Subalgebra.sum_mem _ fun x _ => S.mul_mem (hP _) (hQ _)

noncomputable def prodOneAddXPowPolynomial {N : ℕ} (a : Fin N → ℕ) : MvPolynomial (Fin N) K := ∏ i, (1 + MvPolynomial.X i) ^ a i

theorem coe_prodOneAddXPowPolynomial {N : ℕ} (a : Fin N → ℕ) :
    ((prodOneAddXPowPolynomial a : MvPolynomial (Fin N) K) : MvPowerSeries (Fin N) K) = ∏ i, (1 + X i) ^ a i := by
  show MvPolynomial.coeToMvPowerSeries.ringHom (∏ i, (1 + MvPolynomial.X i) ^ a i) = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_add, map_one, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]

theorem coeff_zero_prodOneAddXPowPolynomial {N : ℕ} (a : Fin N → ℕ) : (prodOneAddXPowPolynomial a : MvPolynomial (Fin N) K).coeff 0 = 1 := by
  rw [← MvPolynomial.constantCoeff_eq, prodOneAddXPowPolynomial, map_prod]
  simp

theorem isRationalModulo_expansion_of_mem_component {j : ℕ} {G : TorusGrading k K j} {tor : LocalPresentation k K} (h : IsTorusPresentation G tor) {l : Fin j → ℤ} {f : K}
    (hf : f ∈ G.pc l) : IsRationalModulo (Set.univ : Set K) 0 (tor.τ f) := by
  obtain ⟨-, -, hN, hτ⟩ := h
  have e := hτ l f hf
  refine ⟨prodOneAddXPowPolynomial (fun i => (-l (Fin.cast hN i)).toNat), MvPolynomial.C f * prodOneAddXPowPolynomial (fun i => (l (Fin.cast hN i)).toNat),
    0, fun _ => trivial, fun _ => trivial, coeff_zero_prodOneAddXPowPolynomial _, fun _ => trivial, ?_⟩
  rw [MvPolynomial.coe_mul, MvPolynomial.coe_C, coe_prodOneAddXPowPolynomial, coe_prodOneAddXPowPolynomial, map_zero, zero_mul, sub_eq_zero, mul_comm]
  exact e

theorem isPGenerating_top_of_union_component (hp : 1 < ringExpChar K) {j : ℕ} (G : TorusGrading k K j) :
    IsPGenerating (⊤ : Subalgebra k K) {f | ∃ l, f ∈ G.pc l} := by
  refine ⟨hp, fun _ _ => Algebra.mem_top, fun f _ => ?_⟩
  have hsum : ∀ a ∈ ⨆ l, G.pc l, a ∈ powExpCharClosure (⊤ : Subalgebra k K) {f | ∃ l, f ∈ G.pc l} := by
    intro a ha
    refine Submodule.iSup_induction _ (motive := fun x => x ∈ powExpCharClosure (⊤ : Subalgebra k K) {f | ∃ l, f ∈ G.pc l}) ha
      (fun l x hx => mem_powExpCharClosure_of_mem ⟨l, hx⟩) (zero_mem _) (fun x y hx hy => add_mem hx hy)
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac f
  rw [div_eq_mul_inv]
  exact mul_mem (hsum a ha) (inv_mem_powExpCharClosure hp (hsum b hb) Algebra.mem_top)

theorem movesPBasisRationally_of_isTorusPresentation (hp : 1 < ringExpChar K) {j : ℕ} {G : TorusGrading k K j} {tor : LocalPresentation k K} (h : IsTorusPresentation G tor) :
    MovesPBasisRationally k tor.τ :=
  ⟨_, isPGenerating_top_of_union_component hp G, fun f ⟨_, hf⟩ => isRationalModulo_expansion_of_mem_component h hf⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TorusCarriedAndCubeTorusProduct

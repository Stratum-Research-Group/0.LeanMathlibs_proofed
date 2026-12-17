import Desingularization.SemistableReduction.LogChartAlgebra.FormallyEtalePowerSeriesLift
import Desingularization.SemistableReduction.LogChartAlgebra.TaylorMonomialAlgebra
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorMaps
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u

lemma isFractionRing_of_forall_eq_div {k K : Type u} [Field k] [Field K] [Algebra k K] (A : Subalgebra k K)
    (h : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) : IsFractionRing A K := by
  rw [IsFractionRing, isLocalization_iff]
  refine ⟨fun b => ?_, fun x => ?_, fun {a b} hab => ?_⟩
  · have hb : (b : A) ≠ 0 := nonZeroDivisors.ne_zero b.2
    refine isUnit_iff_ne_zero.mpr fun h0 => hb (Subtype.ext ?_)
    simp at h0
  · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := h x
    refine ⟨(⟨a, ha⟩, ⟨⟨b, hb⟩, mem_nonZeroDivisors_of_ne_zero fun h0 => hb0 (congrArg Subtype.val h0)⟩), ?_⟩
    simp [div_mul_cancel₀ _ hb0]
  · exact ⟨1, by simpa using Subtype.ext hab⟩

lemma map_laurentMonomial {K B : Type*} [Field K] [CommRing B] (g : K →+* B) {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) :
    g (laurentMonomial e a) = ((∏ i, Units.map g.toMonoidHom (e i) ^ a i : Bˣ) : B) := by
  have h2 : ∀ u : Kˣ, g (u : K) = ((Units.map g.toMonoidHom u : Bˣ) : B) := fun u => rfl
  rw [laurentMonomial, h2, map_prod]
  simp only [map_zpow]

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d : ℕ}
  {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K}

noncomputable def taylorMap (hLI : MonomialsLinearIndependent (k := k) e Q y W) (T : K) :
    monomialSubalgebra (k := k) e Q y W →ₐ[k] MvPowerSeries (TaylorVars r c d) K :=
  (taylorMonomialAlgebra k T (laurentMonomialHom e Q) (Sum.elim y W)).comp (monomialAlgebraEquiv hLI).symm.toAlgHom

lemma constantCoeff_taylorMap (hLI : MonomialsLinearIndependent (k := k) e Q y W) (T : K) (p : monomialSubalgebra (k := k) e Q y W) :
    constantCoeff (taylorMap hLI T p) = (p : K) := by
  have := congrArg (fun F => F ((monomialAlgebraEquiv hLI).symm p)) (constantCoeffAlgHom_comp_taylorMonomialAlgebra k T (laurentMonomialHom e Q) (Sum.elim y W))
  simp only [AlgHom.comp_apply] at this
  change constantCoeffAlgHom k (taylorMonomialAlgebra k T (laurentMonomialHom e Q) (Sum.elim y W) ((monomialAlgebraEquiv hLI).symm p)) = _
  refine this.trans ?_
  change evalMonomialAlgebra (k := k) e Q y W _ = _
  rw [← monomialAlgebraEquiv_apply hLI, AlgEquiv.apply_symm_apply]

lemma taylorMap_monomial (hLI : MonomialsLinearIndependent (k := k) e Q y W) (T : K) (t : MonomialExponents Q c d) (x : K)
    (hx : x = laurentMonomial e (t.1 : Fin r → ℤ) * t.2.prod fun i n => Sum.elim y W i ^ n) :
    taylorMap hLI T ⟨x, hx ▸ laurentMonomial_mul_prod_mem_monomialSubalgebra t⟩ = monomialHom (taylorMonomialHom T (laurentMonomialHom e Q)) (translatedVariables r T (Sum.elim y W)) (Multiplicative.ofAdd t) := by
  have : (monomialAlgebraEquiv hLI).symm ⟨x, hx ▸ laurentMonomial_mul_prod_mem_monomialSubalgebra t⟩ = AddMonoidAlgebra.single t 1 := by
    rw [AlgEquiv.symm_apply_eq]
    apply Subtype.ext
    rw [monomialAlgebraEquiv_apply, evalMonomialAlgebra_single, one_smul]
    exact hx
  change taylorMonomialAlgebra k T (laurentMonomialHom e Q) (Sum.elim y W) ((monomialAlgebraEquiv hLI).symm _) = _
  rw [this, taylorMonomialAlgebra_single]

theorem exists_algHom_extend_taylorMap [Algebra.FormallyEtale (monomialSubalgebra (k := k) e Q y W) K] (hLI : MonomialsLinearIndependent (k := k) e Q y W)
    (T : K) : ∃ τ : K →ₐ[k] MvPowerSeries (TaylorVars r c d) K, (∀ f, constantCoeff (τ f) = f) ∧
      ∀ p : monomialSubalgebra (k := k) e Q y W, τ p = taylorMap hLI T p := by
  obtain ⟨ψ, hψ, h0⟩ := exists_powerSeries_lift_of_formallyEtale (P := monomialSubalgebra (k := k) e Q y W) (S := K) (taylorMap hLI T).toRingHom
    (RingHom.id K) (fun p => constantCoeff_taylorMap hLI T p)
  refine ⟨{ ψ with commutes' := fun a => ?_ }, h0, fun p => RingHom.congr_fun hψ p⟩
  show ψ (algebraMap k K a) = _
  rw [IsScalarTower.algebraMap_apply k (monomialSubalgebra (k := k) e Q y W) K a]
  exact (RingHom.congr_fun hψ _).trans ((taylorMap hLI T).commutes a)

end
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorMaps

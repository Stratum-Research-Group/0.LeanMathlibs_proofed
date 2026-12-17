import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.VanishingBelowDegree
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMap
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TaylorMaps
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u

lemma isFractionRing_of_forall_eq_div {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (A : Subalgebra vk.integer K)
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
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {r c d : ℕ}
  {e : Fin r → Kˣ} {Q : Set (k × (Fin r → ℤ))} {y : Fin c → K} {W : Fin d → K}

noncomputable def taylorMapIntegralCoeff (hQ : IsPolytopeMonoid vk Q) (hLI : LogMonomialsLinearIndependent (k := k) e Q y W) (T : K) :
    monoidTermAlgebra (vk := vk) e Q y W →ₐ[vk.integer] MvPowerSeries (TaylorVariables r c d) K :=
  (((taylorMap (Q := Q) k T (unitExponentHom e Q) (Sum.elim y W)).restrictScalars vk.integer).comp (integralCoeffSubalgebra (c := c) (d := d) hQ).val).comp
    (integralCoeffSubalgebraEquiv hQ hLI).symm.toAlgHom

lemma constantCoeff_taylorMapIntegralCoeff (hQ : IsPolytopeMonoid vk Q) (hLI : LogMonomialsLinearIndependent (k := k) e Q y W) (T : K) (p : monoidTermAlgebra (vk := vk) e Q y W) :
    constantCoeff (taylorMapIntegralCoeff hQ hLI T p) = (p : K) := by
  have := congrArg (fun F => F (((integralCoeffSubalgebraEquiv hQ hLI).symm p : integralCoeffSubalgebra (c := c) (d := d) hQ) : AddMonoidAlgebra k (MonomialExponents Q c d)))
    (constantCoeff_comp_taylorMap (Q := Q) k T (unitExponentHom e Q) (Sum.elim y W))
  simp only [AlgHom.comp_apply] at this
  change constantCoeffAlgHom k (taylorMap k T (unitExponentHom e Q) (Sum.elim y W)
    (((integralCoeffSubalgebraEquiv hQ hLI).symm p : integralCoeffSubalgebra (c := c) (d := d) hQ) : AddMonoidAlgebra k (MonomialExponents Q c d))) = _
  refine this.trans ?_
  change evalMonomialAlgebra e Q y W _ = _
  rw [← integralCoeffSubalgebraEquiv_apply hQ hLI, AlgEquiv.apply_symm_apply]

lemma taylorMapIntegralCoeff_monomial (hQ : IsPolytopeMonoid vk Q) (hLI : LogMonomialsLinearIndependent (k := k) e Q y W) (T : K) (t : MonomialExponents Q c d) {b : k} (hb : (b, t.1) ∈ Q) (x : K)
    (hx : x = b • (laurentMonomial e (t.1 : Fin r → ℤ) * t.2.prod fun i n => Sum.elim y W i ^ n)) :
    taylorMapIntegralCoeff hQ hLI T ⟨x, hx ▸ smul_monomial_mem_monoidTermAlgebra t hb⟩ =
      b • monomialHom (taylorUnitHom T (unitExponentHom e Q)) (shiftedVariables r T (Sum.elim y W)) (Multiplicative.ofAdd t) := by
  have : (integralCoeffSubalgebraEquiv hQ hLI).symm ⟨x, hx ▸ smul_monomial_mem_monoidTermAlgebra t hb⟩ = ⟨AddMonoidAlgebra.single t b, single_mem_integralCoeffSubalgebra hQ t hb⟩ := by
    rw [AlgEquiv.symm_apply_eq]
    apply Subtype.ext
    show x = evalMonomialAlgebra e Q y W (AddMonoidAlgebra.single t b)
    rw [evalMonomialAlgebra_single]
    exact hx
  change taylorMap k T (unitExponentHom e Q) (Sum.elim y W)
    (((integralCoeffSubalgebraEquiv hQ hLI).symm _ : integralCoeffSubalgebra (c := c) (d := d) hQ) : AddMonoidAlgebra k (MonomialExponents Q c d)) = _
  rw [this]
  show taylorMap (Q := Q) k T (unitExponentHom e Q) (Sum.elim y W) (AddMonoidAlgebra.single t b) = _
  rw [taylorMap, AddMonoidAlgebra.lift_single]

lemma taylorMapIntegralCoeff_monomialTerm (hQ : IsPolytopeMonoid vk Q) (hLI : LogMonomialsLinearIndependent (k := k) e Q y W) (T : K) (q : k × (Fin r → ℤ)) (hq : q ∈ Q)
    (h : monomialTerm e q ∈ monoidTermAlgebra (vk := vk) e Q y W) :
    taylorMapIntegralCoeff hQ hLI T ⟨monomialTerm e q, h⟩ = C (monomialTerm e q) * Units.val (prodZPowHom (oneAddUnit (c := c) (d := d) T) q.2).toMul := by
  have h1 := taylorMapIntegralCoeff_monomial hQ hLI T ((q.2, 0) : MonomialExponents Q c d) (b := q.1) hq (monomialTerm e q) (by simp [monomialTerm, laurentMonomial, Algebra.smul_def])
  refine h1.trans ?_
  have hC : q.1 • (C (laurentMonomial e q.2) : MvPowerSeries (TaylorVariables r c d) K) = C (monomialTerm e q) := by
    rw [Algebra.smul_def, MvPowerSeries.algebraMap_apply, ← map_mul]; rfl
  rw [monomialHom_apply, Finsupp.prod_zero_index, mul_one, ← hC, smul_mul_assoc]
  rfl

lemma taylorMapIntegralCoeff_variable (hQ : IsPolytopeMonoid vk Q) (hLI : LogMonomialsLinearIndependent (k := k) e Q y W) (T : K) (j : Fin c ⊕ Fin d)
    (h : Sum.elim y W j ∈ monoidTermAlgebra (vk := vk) e Q y W) :
    taylorMapIntegralCoeff hQ hLI T ⟨Sum.elim y W j, h⟩ = C (Sum.elim y W j) + C T * X (Sum.inr j) := by
  have h1Q : ((1 : k), (0 : Fin r → ℤ)) ∈ Q := by
    obtain ⟨m, t, -, rfl⟩ := hQ; exact Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid
  have h1 := taylorMapIntegralCoeff_monomial hQ hLI T ((0, Finsupp.single j 1) : MonomialExponents Q c d) (b := 1) h1Q (Sum.elim y W j) (by simp [laurentMonomial_zero])
  refine h1.trans ?_
  rw [monomialHom_apply, one_smul, show Multiplicative.ofAdd ((0, Finsupp.single j 1) : MonomialExponents Q c d).1 = 1 from rfl, map_one, one_mul]
  simp [shiftedVariables]

theorem exists_extension_taylorMapIntegralCoeff [Algebra.FormallyEtale (monoidTermAlgebra (vk := vk) e Q y W) K] (hQ : IsPolytopeMonoid vk Q) (hLI : LogMonomialsLinearIndependent (k := k) e Q y W)
    (T : K) : ∃ τ : K →ₐ[k] MvPowerSeries (TaylorVariables r c d) K, (∀ f, constantCoeff (τ f) = f) ∧
      ∀ p : monoidTermAlgebra (vk := vk) e Q y W, τ p = taylorMapIntegralCoeff hQ hLI T p := by
  obtain ⟨ψ, hψ, h0⟩ := exists_ringHom_lift_of_formallyEtale (P := monoidTermAlgebra (vk := vk) e Q y W) (S := K) (taylorMapIntegralCoeff hQ hLI T).toRingHom
    (RingHom.id K) (fun p => constantCoeff_taylorMapIntegralCoeff hQ hLI T p)
  have ho : ∀ a : k, vk a ≤ 1 → ψ (algebraMap k K a) = algebraMap k (MvPowerSeries (TaylorVariables r c d) K) a := by
    intro a ha
    have h1 : ψ (algebraMap k K a) = taylorMapIntegralCoeff hQ hLI T (algebraMap vk.integer (monoidTermAlgebra (vk := vk) e Q y W) ⟨a, ha⟩) :=
      RingHom.congr_fun hψ (algebraMap vk.integer (monoidTermAlgebra (vk := vk) e Q y W) ⟨a, ha⟩)
    rw [h1, AlgHom.commutes]
    exact IsScalarTower.algebraMap_apply vk.integer k (MvPowerSeries (TaylorVariables r c d) K) ⟨a, ha⟩
  refine ⟨{ ψ with commutes' := fun a => ?_ }, h0, fun p => RingHom.congr_fun hψ p⟩
  show ψ (algebraMap k K a) = algebraMap k (MvPowerSeries (TaylorVariables r c d) K) a
  rcases le_total (vk a) 1 with ha | ha
  · exact ho a ha
  · have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero] at ha
      exact absurd ha (by simp)
    have h2 : ψ (algebraMap k K a) * ψ (algebraMap k K a⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha0, map_one, map_one]
    have h3 : algebraMap k (MvPowerSeries (TaylorVariables r c d) K) a⁻¹ * algebraMap k (MvPowerSeries (TaylorVariables r c d) K) a = 1 := by
      rw [← map_mul, inv_mul_cancel₀ ha0, map_one]
    rw [ho a⁻¹ (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ ha)] at h2
    calc ψ (algebraMap k K a)
        = ψ (algebraMap k K a) * (algebraMap k (MvPowerSeries (TaylorVariables r c d) K) a⁻¹ * algebraMap k (MvPowerSeries (TaylorVariables r c d) K) a) := by
          rw [h3, mul_one]
      _ = algebraMap k (MvPowerSeries (TaylorVariables r c d) K) a := by rw [← mul_assoc, h2, one_mul]

end
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TaylorMaps

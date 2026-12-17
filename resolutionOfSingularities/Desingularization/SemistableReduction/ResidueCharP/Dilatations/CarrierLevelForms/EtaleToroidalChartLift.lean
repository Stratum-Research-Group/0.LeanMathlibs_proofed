import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.AwayLocalization
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.GordanLemma
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ToroidalChart
noncomputable section
open scoped BigOperators
open scoped IntermediateField.algebraAdjoinAdjoin
namespace Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.EtaleLogChart
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem algebraicIndependent_of_logMonomialsLinearIndependent {r n : ℕ} {Q : Set (k × (Fin r → ℤ))} {e : Fin r → Kˣ} {w : Fin n → K}
    (h : LogMonomialsLinearIndependent (k := k) e Q w (Fin.elim0 : Fin 0 → K)) :
    AlgebraicIndependent k (Sum.elim (fun i => (e i : K)) (Sum.elim w (Fin.elim0 : Fin 0 → K))) := by
  classical
  set x : Fin r ⊕ Fin n ⊕ Fin 0 → K := Sum.elim (fun i => (e i : K)) (Sum.elim w (Fin.elim0 : Fin 0 → K)) with hx
  let τ : ((Fin r ⊕ Fin n ⊕ Fin 0) →₀ ℕ) → (Fin r → ℤ) × ((Fin n ⊕ Fin 0) →₀ ℕ) :=
    fun m => (fun i => (m (Sum.inl i) : ℤ), (Finsupp.sumFinsuppEquivProdFinsupp m).2)
  have hτ : Function.Injective τ := by
    intro m m' hmm
    ext i
    rcases i with i | j
    · have : ((m (Sum.inl i) : ℕ) : ℤ) = ((m' (Sum.inl i) : ℕ) : ℤ) := congrFun (congrArg Prod.fst hmm) i
      exact_mod_cast this
    · have := DFunLike.congr_fun (congrArg Prod.snd hmm) j
      simpa [τ, Finsupp.snd_sumFinsuppEquivProdFinsupp] using this
  have hli := LinearIndependent.comp h τ hτ
  have hval : ∀ m, (laurentMonomial e (τ m).1 * (τ m).2.prod fun i n => Sum.elim w (Fin.elim0 : Fin 0 → K) i ^ n) = ∏ i, x i ^ m i := by
    intro m
    rw [finsupp_prod_pow_eq_prod, Fintype.prod_sum_type]
    congr 1
    simp [laurentMonomial, τ, hx, Units.coe_prod]
  rw [algebraicIndependent_iff]
  intro p hp
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at hp
  have h0 := (linearIndependent_iff'.1 hli) p.support (fun m => p.coeff m) (by
    rw [← hp]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Algebra.smul_def]
    exact congrArg _ (hval m))
  ext m
  by_cases hm : m ∈ p.support
  · simpa using h0 m hm
  · simpa using MvPolynomial.notMem_support_iff.1 hm

theorem trdeg_eq_of_isEtaleInclusion (hB : SpecLocalizationProperties vk) {r n : ℕ} {Q : Set (k × (Fin r → ℤ))} {e : Fin r → Kˣ} {w : Fin n → K} {A : Subalgebra vk.integer K}
    (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) (hPA : monoidTermAlgebra (vk := vk) e Q w (Fin.elim0 : Fin 0 → K) ≤ A)
    (hEt : IsEtaleInclusion (monoidTermAlgebra (vk := vk) e Q w (Fin.elim0 : Fin 0 → K)) A hPA) (h : LogMonomialsLinearIndependent (k := k) e Q w (Fin.elim0 : Fin 0 → K)) :
    Algebra.trdeg k K = ((r + n : ℕ) : Cardinal.{u}) := by
  classical
  set P := monoidTermAlgebra (vk := vk) e Q w (Fin.elim0 : Fin 0 → K) with hPdef
  have hai := algebraicIndependent_of_logMonomialsLinearIndependent h
  set x : Fin r ⊕ Fin n ⊕ Fin 0 → K := Sum.elim (fun i => (e i : K)) (Sum.elim w (Fin.elim0 : Fin 0 → K)) with hx
  set E := IntermediateField.adjoin k (Set.range x)
  let _ : Algebra P A := (Subalgebra.inclusion hPA).toRingHom.toAlgebra
  have : Algebra.Etale P A := hEt
  have : Algebra.FormallyUnramified P A := inferInstance
  have : IsFractionRing A K := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isFractionRing_of_isFractionSubalgebra hA.2.1
  have : Algebra.FormallyUnramified A K := Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors A)
  have : IsScalarTower P A K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hPK : Algebra.FormallyUnramified P K := Algebra.FormallyUnramified.comp P A K
  have : Algebra.FiniteType vk.integer A := (Subalgebra.fg_iff_finiteType A).1 hA.1
  have : Algebra.EssFiniteType A K := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors A)
  have hoK : Algebra.EssFiniteType vk.integer K := Algebra.EssFiniteType.comp vk.integer A K
  have hPE : P ≤ E.toSubalgebra.restrictScalars vk.integer :=
    monoidTermAlgebra_le _ _ _ _ _ (fun q _ => E.mul_mem (E.algebraMap_mem q.1) (laurentMonomial_mem_adjoin e w (Fin.elim0 : Fin 0 → K) q.2))
      (fun i => IntermediateField.subset_adjoin _ _ (Set.mem_range_self (f := x) (Sum.inr (Sum.inl i))))
      (fun i => i.elim0)
  let _ : Algebra P E := ((algebraMap P K).codRestrict E fun z => hPE z.2).toAlgebra
  have : IsScalarTower P E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallyUnramified E K := Algebra.FormallyUnramified.of_restrictScalars P E K
  have : IsScalarTower vk.integer E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.EssFiniteType E K := Algebra.EssFiniteType.of_comp vk.integer E K
  have hsep : Algebra.IsSeparable E K := (Algebra.FormallyUnramified.iff_isSeparable E K).1 inferInstance
  have halg : Algebra.IsAlgebraic E K := inferInstance
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) K :=
    Algebra.IsAlgebraic.trans (Algebra.adjoin k (Set.range x)) E K
  have hTranscendenceBasis : IsTranscendenceBasis k x := hai.isTranscendenceBasis_iff_isAlgebraic.2 this
  have hc := hTranscendenceBasis.lift_cardinalMk_eq_trdeg
  rw [Cardinal.mk_fintype] at hc
  simp only [Fintype.card_sum, Fintype.card_fin, add_zero, Cardinal.lift_natCast, Cardinal.lift_uzero] at hc
  exact hc.symm
end

end Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.EtaleLogChart

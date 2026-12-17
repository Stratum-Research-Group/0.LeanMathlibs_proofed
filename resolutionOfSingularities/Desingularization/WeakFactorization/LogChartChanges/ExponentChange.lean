import Desingularization.WeakFactorization.LogChartChanges.CoordinatesAtPointWithFree
import Desingularization.Statements
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.LogChartChanges
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.LogResolution.RegularSystemMonomials
universe u

theorem isEtaleLogChart_of_exponent_change {k K : Type u} [Field k] [Field K] [Algebra k K] {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {A : Subalgebra k K}
    {r c d : ℕ} {e e'' : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K}
    {a₀ : Fin r → ℤ} (hL : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart π A e Q y W a₀) (M : (Fin r → ℤ) ≃+ (Fin r → ℤ))
    (hM : ∀ b, Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e'' b = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (M b)) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart π A e'' (Q.map M.symm.toAddMonoidHom) y W (M.symm a₀) := by
  open Desingularization.SemistableReduction.BirationalAlgebra.LogCharts in
  obtain ⟨hA, hfg, hsat, hcl, ⟨hle, het⟩, hli, ha₀, hpow, hrad⟩ := hL
  have hmem : ∀ a, a ∈ Q.map M.symm.toAddMonoidHom ↔ M a ∈ Q := fun a => by
    rw [AddSubmonoid.mem_map_equiv]; simp
  have hlm : ∀ a, laurentMonomial e'' (M.symm a) = laurentMonomial e a := fun a => by
    rw [hM, M.apply_symm_apply]
  have hset : {f | ∃ a ∈ Q.map M.symm.toAddMonoidHom, f = laurentMonomial e'' a} =
      {f | ∃ a ∈ Q, f = laurentMonomial e a} := by
    ext f; constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨M a, (hmem a).1 ha, hM a⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨M.symm a, (hmem _).2 (by simpa using ha), (hlm a).symm⟩
  have hmono : monomialSubalgebra (k := k) e'' (Q.map M.symm.toAddMonoidHom) y W = monomialSubalgebra e Q y W := by
    unfold monomialSubalgebra
    rw [hset]
  have het' : ∀ S, S = monomialSubalgebra (k := k) e Q y W → ∃ h : S ≤ A, IsEtaleInclusion S A h := by
    rintro S rfl; exact ⟨hle, het⟩
  refine ⟨hA, hfg.map _, ?_, ?_, het' _ hmono, ?_, (hmem _).2 (by simpa using ha₀), ?_, ?_⟩
  · intro a n hn hna
    rw [hmem, map_nsmul] at hna
    rw [hmem]
    exact hsat _ n hn hna
  · rw [AddSubmonoid.coe_map, ← AddMonoidHom.map_closure, hcl]
    exact AddSubgroup.map_top_of_surjective _ M.symm.surjective
  · unfold MonomialsLinearIndependent at hli ⊢
    let eQ : Q ≃ Q.map M.symm.toAddMonoidHom :=
      { toFun := fun a => ⟨M.symm a, (hmem _).2 (by simpa using a.2)⟩
        invFun := fun b => ⟨M b, (hmem _).1 b.2⟩
        left_inv := fun a => by ext1; simp
        right_inv := fun b => by ext1; simp }
    rw [← linearIndependent_equiv (eQ.prodCongr (Equiv.refl _))]
    convert hli using 1
    funext t
    show laurentMonomial e'' (M.symm (t.1 : Fin r → ℤ)) * _ = _
    rw [hlm]
    rfl
  · intro a ha
    obtain ⟨n, hn⟩ := hpow _ ((hmem a).1 ha)
    refine ⟨n, (hmem _).2 ?_⟩
    rw [map_sub, map_nsmul, M.apply_symm_apply]
    exact hn
  · intro R hR
    rw [hlm]
    exact hrad R hR
end Desingularization.WeakFactorization.LogChartChanges

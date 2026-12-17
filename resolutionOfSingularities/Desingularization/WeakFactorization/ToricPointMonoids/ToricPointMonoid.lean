import Desingularization.WeakFactorization.ToricPointMonoids.ExtendedMonoid
import Desingularization.WeakFactorization.ToricPointsAreGood
import Desingularization.WeakFactorization.WallCharts.ToricLogCharts.BasisEquivalences
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.ToricPointMonoids
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.WeakFactorization Desingularization.WeakFactorization.GoodToricPoint Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood

universe u

def toricPointMonoid {k K : Type u} [Field k] [Field K] [Algebra k K] {C : ToricChart k K} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (T : ToricPoint C R D) : AddSubmonoid (Fin C.dim → ℤ) :=
  T.faceMonoid ⊔ AddSubmonoid.closure (T.freeGenerator '' (T.freeCoords : Set (Fin C.dim)))

theorem exists_log_chart {k K : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] {C : ToricChart k K}
    {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : ToricPoint C R D) (hS : C.IsSmoothAt C.center) :
    ∃ (A : Subalgebra k K) (r d : ℕ) (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin 0 → K) (W : Fin d → K)
      (a' : Fin C.dim → ℤ) (ha' : a' ∈ toricPointMonoid T)
      (θ : AddSubgroup.closure (toricPointMonoid T : Set (Fin C.dim → ℤ)) →+ (Fin r → ℤ)),
      Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart (fun _ => ({C.monomial a'} : Set K)) A e Q y W (θ ⟨a', AddSubgroup.subset_closure ha'⟩) ∧
      R ∈ _root_.Desingularization.LogRegularModels.spec A ∧ (∀ x, Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (θ x) = C.monomial (x : Fin C.dim → ℤ)) ∧ (∀ x : AddSubgroup.closure (toricPointMonoid T : Set (Fin C.dim → ℤ)), ((x : Fin C.dim → ℤ) ∈ toricPointMonoid T ↔ θ x ∈ Q)) ∧
      Function.Surjective θ ∧ ∀ b ∈ toricPointMonoid T, ∃ N : ℕ, N • a' - b ∈ toricPointMonoid T := by
  classical
  have : Desingularization.PerfectBaseField k := Desingularization.PerfectBaseField.of_perfectField k
  
  let jj : Fin T.freeCoords.card → Fin C.dim := T.freeCoords.orderEmbOfFin rfl
  let uu : Fin T.freeCoords.card → Fin C.dim → ℤ := fun i => T.freeGenerator (jj i)
  have hjj : ∀ i, jj i ∈ T.freeCoords := fun i => T.freeCoords.orderEmbOfFin_mem rfl i
  have hu : ∀ i i', uu i (jj i') = if i = i' then 1 else 0 := by
    intro i i'
    obtain ⟨-, h1, h2⟩ := T.freeGenerator_spec (jj i) (hjj i)
    split_ifs with h
    · subst h; exact h1
    · exact h2 (jj i') (hjj i') (fun h' => h ((T.freeCoords.orderEmbOfFin rfl).injective h').symm)
  have hfree : ∀ q ∈ T.faceMonoid, ∀ i, q (jj i) = 0 :=
    fun q hq i => T.faceMonoid_apply_freeCoords q hq _ (hjj i)
  have hMeq : toricPointMonoid T = extendedMonoid T.faceMonoid uu := by
    show T.faceMonoid ⊔ AddSubmonoid.closure (T.freeGenerator '' (T.freeCoords : Set (Fin C.dim))) =
      T.faceMonoid ⊔ AddSubmonoid.closure (Set.range (T.freeGenerator ∘ jj))
    rw [Set.range_comp, Finset.range_orderEmbOfFin]
  have hfgM : (toricPointMonoid T).FG := by
    rw [hMeq]; exact extendedMonoid_fg T.faceMonoid_fg
  have hsatM : ∀ a, ∀ m : ℕ, 0 < m → m • a ∈ toricPointMonoid T → a ∈ toricPointMonoid T := by
    rw [hMeq]; exact fun a m hm h => extendedMonoid_saturated hu hfree T.faceMonoid_saturated a m hm h
  
  obtain ⟨b₀, hb₀, hb₀u, -⟩ := T.boundary_radical
  obtain ⟨ha'M, ha'u⟩ := extendedMonoid_order_unit hu hfree hb₀ hb₀u
  rw [← hMeq] at ha'M ha'u
  
  obtain ⟨A0, d, W, hA0, hcen, hCS, hFU⟩ := hS
  
  obtain ⟨r, ψ, Q'', hQfg, hQsat, hQgen, hψ⟩ := split_of_no_free_part (toricPointMonoid T) hfgM hsatM
  let Λ := AddSubgroup.closure (toricPointMonoid T : Set (Fin C.dim → ℤ))
  let χ : Λ → K := fun x => C.monomial (x : Fin C.dim → ℤ)
  let Q : Set Λ := {x | (x : Fin C.dim → ℤ) ∈ toricPointMonoid T}
  have hker : Λ ≤ C.weightHom.ker := by
    rw [AddSubgroup.closure_le]
    intro x hx
    have hle : toricPointMonoid T ≤ C.weightHom.ker.toAddSubmonoid := by
      refine sup_le (fun q hq => ?_) ?_
      · exact (AddMonoidHom.mem_ker).2 (T.weight_eq_zero_of_mem q hq)
      · rw [AddSubmonoid.closure_le]
        rintro _ ⟨j, hj, rfl⟩
        exact (AddMonoidHom.mem_ker).2 (T.freeGenerator_spec j hj).1
    exact hle hx
  have hC : IsCharacterSystem k χ W :=
    TorificationBlowupPreservesGood.isCharacterSystem_of_injective (AlgHom.id k K) χ
      (fun m : C.weightHom.ker => C.monomial (m : Fin C.dim → ℤ)) (AddSubgroup.inclusion hker)
      (AddSubgroup.inclusion_injective hker) (fun _ => rfl) W hCS
  have hFU' := TorificationBlowupPreservesGood.isFormallyUnramifiedInclusion_adjoinMapCharacters (AlgHom.id k K)
      (fun m : C.weightHom.ker => C.monomial (m : Fin C.dim → ℤ)) {m | (m : Fin C.dim → ℤ) ∈ C.exponentCone}
      χ Q W A0 hFU (by
        intro x hx
        have hxz : (x : Fin C.dim → ℤ) ∈ C.zeroWeightCone := ⟨hx, (AddMonoidHom.mem_ker).1 x.2⟩
        have hxM : (x : Fin C.dim → ℤ) ∈ toricPointMonoid T := T.zeroWeightCone_subset hxz
        exact ⟨⟨x, AddSubgroup.subset_closure hxM⟩, hxM, rfl⟩)
  let A := TorificationBlowupPreservesGood.adjoinMapCharacters (AlgHom.id k K) A0 χ Q
  have hFUA : IsFormallyUnramifiedInclusion (monoidSubalgebra k χ Q W) A := hFU'
  obtain ⟨hPA, -⟩ := hFUA
  have hA0A : A0 ≤ A := fun a ha => TorificationBlowupPreservesGood.map_mem_adjoinMapCharacters (AlgHom.id k K) χ Q ha
  have hsplit : ∀ x : Λ, x ∈ Q ↔ (ψ x).1 ∈ Q'' ∧ ∀ j : Fin 0, 0 ≤ (ψ x).2 j :=
    fun x => ⟨fun h => ⟨(hψ x).1 h, fun j => j.elim0⟩, fun h => (hψ x).2 h.1⟩
  have hPfg : (monoidSubalgebra k χ Q W).FG := by
    rw [← monomialSubalgebra_eq_monoidSubalgebra hC ψ Q Q'' hsplit]
    exact monomialSubalgebra_fg _ _ _ _ hQfg
  have hAsup : A = A0 ⊔ monoidSubalgebra k χ Q W := by
    refine le_antisymm ?_ (sup_le hA0A hPA)
    refine Algebra.adjoin_le ?_
    rintro _ (⟨a, ha, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact (le_sup_left : A0 ≤ A0 ⊔ monoidSubalgebra k χ Q W) ha
    · exact (le_sup_right : monoidSubalgebra k χ Q W ≤ A0 ⊔ monoidSubalgebra k χ Q W)
        (Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩))
  have hAfg : A.FG := by rw [hAsup]; exact hA0.1.sup hPfg
  have hAspan : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField A :=
    Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.spansFractionField_mono
      hA0A hA0.2.1
  
  let x' : Λ := ⟨_, AddSubgroup.subset_closure ha'M⟩
  have ha₀ : (ψ x').1 ∈ Q'' := (hψ x').1 ha'M
  have hord : ∀ a ∈ Q'', ∃ n : ℕ, n • (ψ x').1 - a ∈ Q'' := by
    intro a ha
    have hz : ((ψ.symm (a, 0) : Λ) : Fin C.dim → ℤ) ∈ toricPointMonoid T :=
      (hψ _).2 (by rw [AddEquiv.apply_symm_apply]; exact ha)
    obtain ⟨N, hN⟩ := ha'u _ hz
    refine ⟨N, ?_⟩
    have hw := (hψ (N • x' - ψ.symm (a, 0))).1 (by simpa [x'] using hN)
    simpa [map_sub, map_nsmul] using hw
  have hL := Desingularization.WeakFactorization.WallCharts.ToricLogCharts.isLogChart_of_character k hC ψ Q Q''
    hQfg hQsat hQgen hsplit A hAfg hAspan (by exact hFU') (ψ x').1 ha₀ hord
  have hlm : ∀ x : Λ, laurentMonomial (charUnitOnBasisFst hC ψ) (ψ x).1 = C.monomial (x : Fin C.dim → ℤ) := by
    intro x
    rw [laurentMonomial_charUnitOnBasisFst]
    have hx : ((ψ x).1, (0 : Fin 0 → ℤ)) = ψ x := Prod.ext rfl (Subsingleton.elim _ _)
    rw [hx, AddEquiv.symm_apply_apply]
  let θ : Λ →+ (Fin r → ℤ) := (AddMonoidHom.fst _ _).comp ψ.toAddMonoidHom
  have hθ : ∀ x, θ x = (ψ x).1 := fun _ => rfl
  refine ⟨A, r, d, charUnitOnBasisFst hC ψ, Q'', charValueOnBasisSnd χ ψ, W, _, ha'M, θ, ?_, ?_, ?_, ?_, ?_, ha'u⟩
  · have hm : C.monomial (x' : Fin C.dim → ℤ) = laurentMonomial (charUnitOnBasisFst hC ψ) (ψ x').1 := (hlm x').symm
    change IsEtaleLogChart (fun _ => ({C.monomial (x' : Fin C.dim → ℤ)} : Set K)) A _ Q'' _ W (ψ x').1
    rw [hm]
    exact hL
  · have hAeq : A = Algebra.adjoin k ((A0 : Set K) ∪ C.monomial '' (toricPointMonoid T : Set (Fin C.dim → ℤ))) := by
      show Algebra.adjoin k (⇑(AlgHom.id k K) '' (A0 : Set K) ∪ χ '' Q) = _
      congr 2
      · simp
      · ext y
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
        · rintro ⟨m, hm, rfl⟩; exact ⟨⟨m, AddSubgroup.subset_closure hm⟩, hm, rfl⟩
    rw [hAeq]
    exact mem_spec_adjoin_of_localization
      (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k)
      hcen _ T.mem_spec
  · intro x; rw [hθ]; exact hlm x
  · intro x; rw [hθ]; exact hψ x
  · intro a; exact ⟨ψ.symm (a, 0), by rw [hθ, AddEquiv.apply_symm_apply]⟩

end Desingularization.WeakFactorization.ToricPointMonoids

import Foliation.AllRanks.Global.Assembly.KummerChartLayerStatements
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodLocusStatements
import Foliation.AllRanks.Global.KummerCharts.KummerChartBasic

open Foliation.Statement.RationalCharts Foliation.Statement.CompleteModels

universe u

namespace Foliation.AllRanks.Global.Assembly

section Bridges

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def toFractionFieldIn (C : Subalgebra k E) : C →+* InvariantIdeals.fractionFieldIn C where
  toFun c := ⟨c, IntermediateField.subset_adjoin k (C : Set E) c.2⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

theorem derivationSpan_mono {O : Set E} {S S' : Set (Derivation k E E)} (h : S ⊆ S') :
    InvariantIdeals.derivationSpan O S ⊆ InvariantIdeals.derivationSpan O S' := by
  rintro θ ⟨n, c, δ, hc, hδ, rfl⟩
  exact ⟨n, c, δ, hc, fun i => h (hδ i), rfl⟩

theorem kummerRoots_empty_frame (K : IntermediateField k E) {t : ℕ} (m : ℕ) (h : Fin t → K) (e : Fin t → ℕ) :
    KummerCharts.kummerRoots (Fin.elim0 : Fin 0 → E) m (fun a => ((h a : K) : E)) e =
      {z : E | ∃ a, z ^ e a = ((h a : K) : E)} := by
  ext z
  simp [KummerCharts.kummerRoots]

theorem isKummerRadicalExtension_iff_kummerField (K L : IntermediateField k E) (m : ℕ) :
    IsKummerRadicalExtension K L ↔ ∃ (t : ℕ) (h : Fin t → K) (e : Fin t → ℕ), (∀ a, 0 < e a) ∧ (∀ a, h a ≠ 0) ∧
      L = KummerCharts.kummerField K (Fin.elim0 : Fin 0 → E) m (fun a => ((h a : K) : E)) e := by
  unfold IsKummerRadicalExtension KummerCharts.kummerField KummerCharts.kummerExtension
  simp only [kummerRoots_empty_frame]

end Bridges

def DivisorialSpanCriterionIff : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [Field E] [Algebra k E] (K : IntermediateField k E),
    Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)), F.FG →
  ∀ (C : Subalgebra k E), K ≤ InvariantIdeals.fractionFieldIn C →
  ∀ (T : Submodule C (Derivation k C C)), T ≤ foliationOn K F C → Module.Free C T → Module.Finite C T →
    Module.finrank C T = Module.finrank K F →
  letI : Algebra C (InvariantIdeals.fractionFieldIn C) := (toFractionFieldIn C).toAlgebra
  ∀ μ : AddValuation (InvariantIdeals.fractionFieldIn C) (WithTop ℤ), IsDivisorial k μ →
    (InvariantIdeals.foliationValuationLattice K F (InvariantIdeals.fractionFieldIn C) μ ⊆
        InvariantIdeals.derivationSpan (InvariantIdeals.valuationRingIn (InvariantIdeals.fractionFieldIn C) μ) (InvariantIdeals.derivationExtensions K F C T) ↔
      Local.GoodLocus.PreservingDerivationsInValuationSpan μ T)

def IsFreeSGTangentAtIffIsFreeStronglyGoodAt : Prop :=
  ∀ (k E : Type u) [Field k] [CharZero k] [Field E] [Algebra k E] (K : IntermediateField k E),
    Algebra.IsAlgebraic K E →
  ∀ (F : Submodule K (Derivation k K K)) (R : Subalgebra k K),
    IsFreeStronglyGoodAtSubring F R ↔ IsFreeStronglyGoodAt K F (Statement.mapToExtension K R) (Fin.elim0 : Fin 0 → Statement.mapToExtension K R)

end Foliation.AllRanks.Global.Assembly

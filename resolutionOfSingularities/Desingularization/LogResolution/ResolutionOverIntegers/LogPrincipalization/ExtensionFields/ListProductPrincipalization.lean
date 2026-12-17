import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TowerBaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelSpace
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.PrincipalPullback
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalSubalgebras
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness Set
open scoped Pointwise
universe u

namespace IdealListProducts
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]

def listProd : List (IdealSheaf k K) → IdealSheaf k K
  | [] => unitIdeal
  | x :: l => idealMul x (listProd l)

theorem isAdmissibleIdeal_listProd [FaithfulSMul k K] (hM : ModelProperties k) {F : EquivariantBoundaryVariety k K 0} :
    ∀ L : List (IdealSheaf k K), (∀ x ∈ L, F.IsAdmissibleIdeal F.X x) → F.IsAdmissibleIdeal F.X (listProd L)
  | [], _ => LevelModels.isAdmissibleIdeal_unitIdeal hM
  | x :: l, hL => (LevelModels.isAdmissibleIdeal_mul_add_pow hM (hL x List.mem_cons_self)
      (isAdmissibleIdeal_listProd hM l (fun y hy => hL y (List.mem_cons_of_mem _ hy)))).1

theorem idealMul_pullback_eq_span_mul (X : PointSpace k K) (x y : IdealSheaf k K) (R : Subalgebra k K) :
    idealMul (pullback X x) (pullback X y) R =
      ((Submodule.span R {f | ∃ R0 ∈ X, Dominates R R0 ∧ f ∈ x R0} *
        Submodule.span R {f | ∃ R0 ∈ X, Dominates R R0 ∧ f ∈ y R0} : Submodule R K) : Set K) := by
  set P : Submodule R K := Submodule.span R {f | ∃ R0 ∈ X, Dominates R R0 ∧ f ∈ x R0}
  set Q : Submodule R K := Submodule.span R {f | ∃ R0 ∈ X, Dominates R R0 ∧ f ∈ y R0}
  have hP : pullback X x R = (P : Set K) := rfl
  have hQ : pullback X y R = (Q : Set K) := rfl
  unfold idealMul
  rw [hP, hQ]
  have e : {f | ∃ a ∈ (P : Set K), ∃ b ∈ (Q : Set K), f = a * b} = (P : Set K) * (Q : Set K) := by
    ext f; simp only [Set.mem_ofPred_eq, Set.mem_mul]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  unfold spanIn
  rw [e, ← Submodule.span_mul_span, Submodule.span_eq, Submodule.span_eq]

theorem pullback_principal_of_idealMul_eq_spanIn [FaithfulSMul k K] {X : PointSpace k K} {R : Subalgebra k K} (hR : IsLocalSubalgebra R) {x y : IdealSheaf k K} {g : K}
    (hg0 : g ≠ 0) (hg : idealMul (pullback X x) (pullback X y) R = spanIn R {g}) :
    (∃ a, a ≠ 0 ∧ pullback X x R = spanIn R {a}) ∧ (∃ b, b ≠ 0 ∧ pullback X y R = spanIn R {b}) := by
  rw [idealMul_pullback_eq_span_mul] at hg
  set P : Submodule R K := Submodule.span R {f | ∃ R0 ∈ X, Dominates R R0 ∧ f ∈ x R0}
  set Q : Submodule R K := Submodule.span R {f | ∃ R0 ∈ X, Dominates R R0 ∧ f ∈ y R0}
  have hPQ : P * Q = Submodule.span R {g} := SetLike.coe_injective hg
  obtain ⟨a, ha, hPa⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.exists_eq_span_singleton_of_mul_eq_span_singleton hR hg0 hPQ
  obtain ⟨b, hb, hQb⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.exists_eq_span_singleton_of_mul_eq_span_singleton hR hg0 (by rw [mul_comm]; exact hPQ)
  exact ⟨⟨a, ha, by show (P : Set K) = _; rw [hPa]; rfl⟩, ⟨b, hb, by show (Q : Set K) = _; rw [hQb]; rfl⟩⟩

theorem isPrincipalAt_pullback_of_listProd [FaithfulSMul k K] {X : PointSpace k K} {R : Subalgebra k K} (hR : IsLocalSubalgebra R)
    (hops : ∀ x y : IdealSheaf k K, pullback X (idealMul x y) R = idealMul (pullback X x) (pullback X y) R) :
    ∀ L : List (IdealSheaf k K), (∃ g, g ≠ 0 ∧ pullback X (listProd L) R = spanIn R {g}) → ∀ x ∈ L, IsPrincipalAt (pullback X x) R
  | [], _, x, hx => absurd hx List.not_mem_nil
  | y :: l, ⟨g, hg0, hg⟩, x, hx => by
    have hg' : idealMul (pullback X y) (pullback X (listProd l)) R = spanIn R {g} := by rw [← hops]; exact hg
    obtain ⟨⟨a, -, ha⟩, hl⟩ := pullback_principal_of_idealMul_eq_spanIn hR hg0 hg'
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨a, ha⟩
    · exact isPrincipalAt_pullback_of_listProd hR hops l hl x hx
end IdealListProducts

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase

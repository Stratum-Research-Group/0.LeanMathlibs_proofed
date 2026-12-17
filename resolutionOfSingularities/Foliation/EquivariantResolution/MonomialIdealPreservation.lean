import Mathlib
import Foliation.EquivariantResolution.MaxOrderReductionStatements
import Foliation.EquivariantResolution.DerivationSheaf
import Foliation.EquivariantResolution.PreservedIdealSheaf

universe u

open AlgebraicGeometry CategoryTheory Opposite

namespace Foliation.EquivariantResolution

open Statement Hironaka

theorem preserves_prod_pow {k : Type u} [Field k] {Y : Scheme.{u}} {q : Y ⟶ Spec (CommRingCat.of k)}
    (θ : SchemeDerivation k Y q) {n : ℕ} (F : Fin n → Y.IdealSheafData) (a : Fin n → ℕ)
    (hF : ∀ i, θ.Preserves (F i)) : θ.Preserves (∏ i : Fin n, F i ^ a i) := by
  have hL := preservedIdealSheafLattice k Y q θ
  refine Finset.prod_induction _ (fun J => θ.Preserves J) (fun A B hA hB => (hL.2.2 A B hA hB).2.2.1)
    ?_ (fun i _ => (hL.2.2 (F i) (F i) (hF i) (hF i)).2.2.2 (a i))
  have h1 := (hL.2.2 ⊤ ⊤ hL.1 hL.1).2.2.2 0
  rwa [pow_zero] at h1

theorem monomialIdealPreserved : MonomialIdealPreserved.{u} := by
  intro k _ X p θ E M hM hE
  choose U hxU a ha using hM
  have hU : ⨆ x, U x = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxU x⟩
  let θU : ∀ x, SchemeDerivation k (U x).toScheme ((U x).ι ≫ p) := fun x =>
    Classical.choose (existsUniqueLiftOpenImmersion k X (U x).toScheme p (U x).ι θ)
  have hθU : ∀ x, (θU x).IsLift (U x).ι θ := fun x =>
    (Classical.choose_spec (existsUniqueLiftOpenImmersion k X (U x).toScheme p (U x).ι θ)).1
  refine (preservesIffOpenCover k X p θ M X U hU θU hθU).2 fun x => ?_
  rw [ha x]
  exact preserves_prod_pow (θU x) _ _ fun i =>
    preservesComapOfLift k X (U x).toScheme p _ (U x).ι θ (θU x) _ (hθU x) (hE _ (List.get_mem E i))

end Foliation.EquivariantResolution

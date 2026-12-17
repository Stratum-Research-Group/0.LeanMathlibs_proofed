import Mathlib
import Foliation.Compat.Algebra.LogChartProperties
import Foliation.Curves.GlobalStep.ZariskiModelSpaces

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification

universe u

theorem comap_height_eq_one_of_integralClosure {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L]
    [Algebra k L] (A : Subalgebra k K) (hA : IsAffineChart A) (A' : Subalgebra k L)
    (hmem : ∀ x, x ∈ A' ↔ IsIntegral A x) (hA'n : IsNoetherianRing A') (P : Ideal A') [hP : P.IsPrime]
    (hP1 : P.height = 1) (φ : A →+* A') (hφ : ∀ a : A, (φ a : L) = algebraMap K L (a : K)) :
    (P.comap φ).height = 1 ∧ P.comap φ ≠ ⊥ := by
  obtain ⟨hAn, hAfr, hAic, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isNoetherian_isNormal_finiteType_of_isChart hA
  letI : Algebra A A' := φ.toAlgebra
  have hinj : Function.Injective φ := by
    intro a b h
    have := congrArg (fun x : A' => (x : L)) h
    simp only [hφ] at this
    exact Subtype.ext ((algebraMap K L).injective this)
  have : FaithfulSMul A A' := (faithfulSMul_iff_algebraMap_injective A A').2 hinj
  let f : A' →ₐ[A] L :=
    { (A'.val : A' →+* L) with commutes' := fun a => hφ a }
  have : Algebra.IsIntegral A A' := ⟨fun b => by
    have hb : IsIntegral A (b : L) := (hmem _).1 b.2
    exact (isIntegral_algHom_iff f Subtype.val_injective).1 hb⟩
  have : P.LiesOver (P.comap (algebraMap A A')) := ⟨rfl⟩
  have hP0 : P ≠ ⊥ := by
    intro h; rw [h, Ideal.height_bot] at hP1; exact zero_ne_one hP1
  have hq0 : P.comap φ ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
    exact Ideal.comap_ne_bot_of_integral_mem hx0 hx (Algebra.IsIntegral.isIntegral x)
  refine ⟨?_, hq0⟩
  have he := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (P.comap (algebraMap A A')) P
  have hle : (P.comap φ).height ≤ 1 := by
    rw [← hP1, he]; exact le_self_add
  have hne : (P.comap φ).height ≠ 0 := fun h => hq0 (Ideal.height_eq_zero_iff_eq_bot.1 h)
  have hne_top : (P.comap φ).height ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hne_top
  rw [← hn] at hle hne ⊢
  have : n ≤ 1 := by exact_mod_cast hle
  have : n ≠ 0 := fun h => hne (by simp [h])
  have : n = 1 := by omega
  simp [this]

end Foliation.Curves.GlobalStep

import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ConeFaces.DenominatorOutsidePrime
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality
namespace MonomialSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SaturatedMonomialChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.NonnegOrthant
universe u

theorem sub_add_nonneg_of_withTop_add_le (W : WithTop ℤ) (x y u : ℤ) (h1 : W + (x : WithTop ℤ) ≤ (y : WithTop ℤ))
    (h2 : 0 ≤ W + (u : WithTop ℤ)) : 0 ≤ y - x + u := by
  induction W using WithTop.recTopCoe with
  | top => simp at h1
  | coe t =>
    have h1' : t + x ≤ y := by exact_mod_cast h1
    have h2' : 0 ≤ t + u := by exact_mod_cast h2
    omega

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem addMonoidHom_sub_nsmul_nonneg_of_valuation_nonneg (R : Subalgebra k K) {r l : ℕ} (e : Fin r → Kˣ) (v : Fin l → K') (α : Fin r → ℤ)
    (lam : ((Fin r → ℤ) × (Fin l → ℤ)) →+ ℤ) (w : AddValuation K (WithTop ℤ))
    (hwe : ∀ a, w (unitMonomial e a) = ((lam (a, 0) : ℤ) : WithTop ℤ))
    (hwexp : ∀ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e (nonnegOrthant r) s h →
        w (∑ q ∈ s, unitMonomial e q * h q) = s.inf (fun q => ((lam (q, 0) : ℤ) : WithTop ℤ)))
    (ν : AddValuation K' (WithTop ℤ))
    (hν : ∀ (D : Finset (Fin l → ℤ)) (c : (Fin l → ℤ) → K),
      ν (∑ b ∈ D, algebraMap K K' (c b) * laurentMonomial v b) =
        D.inf (fun b => w (c b) + (((∑ j, lam (0, Pi.single j 1) * b j : ℤ)) : WithTop ℤ)))
    (D : Finset (Fin l → ℤ)) (c : (Fin l → ℤ) → K) (hνf : 0 ≤ ν (∑ b ∈ D, algebraMap K K' (c b) * laurentMonomial v b))
    {b : Fin l → ℤ} (hb : b ∈ D) (N : ℕ) (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K) (hE : IsReducedMonomialExpansion R e (nonnegOrthant r) s h)
    (hexp : unitMonomial e (N • α) * c b = ∑ q ∈ s, unitMonomial e q * h q) : ∀ q ∈ s, 0 ≤ lam (q - N • α, b) := by
  intro q hq
  rw [hν] at hνf
  have h2 := le_trans hνf (Finset.inf_le (f := fun b => w (c b) + (((∑ j, lam (0, Pi.single j 1) * b j : ℤ)) : WithTop ℤ)) hb)
  have h3 := congrArg w hexp
  rw [hwexp s h hE, AddValuation.map_mul, hwe] at h3
  have h4 : w (c b) + ((lam (N • α, 0) : ℤ) : WithTop ℤ) ≤ ((lam (q, 0) : ℤ) : WithTop ℤ) := by
    rw [add_comm, h3]; exact Finset.inf_le (f := fun q => ((lam (q, 0) : ℤ) : WithTop ℤ)) hq
  have h5 := sub_add_nonneg_of_withTop_add_le _ _ _ _ h4 h2
  have h6 : ((q - N • α, (0 : Fin l → ℤ)) : (Fin r → ℤ) × (Fin l → ℤ)) = (q, 0) - (N • α, 0) := by simp
  rw [addMonoidHom_apply_eq_add_sum_single, h6, map_sub]; exact h5
end

end MonomialSubalgebra
end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality
